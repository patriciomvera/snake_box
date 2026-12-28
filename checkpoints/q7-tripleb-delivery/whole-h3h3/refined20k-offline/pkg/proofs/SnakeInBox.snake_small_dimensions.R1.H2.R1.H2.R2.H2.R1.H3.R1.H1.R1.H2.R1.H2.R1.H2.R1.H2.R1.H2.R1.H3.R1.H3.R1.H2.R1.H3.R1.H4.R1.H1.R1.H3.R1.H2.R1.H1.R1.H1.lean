import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb8569236)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec578ab)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc8589310)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5602c)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc157b2f4)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x122894)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1a233c668cb)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121812)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c658c7)) (.fork (leaf 0xde1ac3182b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c4e89b)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb4561234)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f879) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x123896)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235464859)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3a472865)) (.fork (leaf 0x115195) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xba56d236)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xca58d240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0xde1b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1161b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d432835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x72064)) (.fork (leaf 0x1622b45288d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c336)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109153) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd219431825) (leaf 0xce595242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ea3945a8a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x20220430841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4246)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ce19c31827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646a859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb956b236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba354668c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4d893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x120890)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x10f1b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x16625449883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x110197) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10315d) (leaf 0x11d80a)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6584f)) (.fork (leaf 0xd618c2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb5563234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043f841) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e22c456891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d459835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd2d9e33a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc05792f0)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43a839) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xcf597242)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b806)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda19426845)) (.fork (leaf 0x1622bc54831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd65a5348)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1f63cc5d8b3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba35462895)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120810)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x10d1b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5d03a)) (.fork (leaf 0x1da2f4568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11e80c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x131832))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd0d9a244)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346588d)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf1742d84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba36c668cb)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121892)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de344678cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f636c5d89b)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0x12a824))) (.fork (.fork (leaf 0x109147) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb4d62234)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043f861) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd45a1246)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d239462865)) (.fork (leaf 0x13e2644b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcad8e240)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d459895) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xf21d42a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x79072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd259d338)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x87)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee15c1b817)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xced96242)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758723e)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba15426845)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4346)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181fb)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb9d6c236)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc9d8c240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f636c6589b)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1141b3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6a054)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc2d7e23c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x13625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd1d9c244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x85)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1da394568a5)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1762744d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043c871) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56831) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd55a3246)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d459895) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1131a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11a804)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x123816)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc32855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x4f01e)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc0d7a2f2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x122814)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235462855)) (.fork (leaf 0xf21dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb7d68236)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c457891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x124818)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d4442d41f983f22a8a175c2eb154d0c8e250849083eb07d455142d98d461aac11d42d5954a0b6458082d485b30b645524133826619ac554428d891a2aaa144c28d051205ba165c29105950c8623084630dc10c7e382870b05d10c76551820703f50c6e33b86e08633217c5a68862862f21bc4348176861b2a8c0b181f4861317c454e4305899a1222178ca7d05dd0ba647782e885df24cc4958ab685d7055c46882e991e605da169c5f515390b2e147816e85831bac59d86e4857f2bdc39d42bb94c61242154c4cf09110a96448889502e10a8e24482a186260c440b7429d836e2bbc0d94157954e23340ab88d085370c3c186816e85330b7c1728174850f3c7c79741e383c635f2142c1e31af50a0e0f18d788503078c6bb427f83c635d20e4c1c9193509f60e48c9884f7072464b42798392325213bc1c91925073e0e78c8c84eb073c6454273839e3222138c1cf190d09be0e78c8483a7074c638426983a631ba132c1d318d909860e98c6a84bf074c634425d8016318212dc1e9181109660f48c0684af07a4602425383d2300a128c1d517cd077e0ef8bd6849b077c5ea41e183c22f22105c1e1178d07465dc820b03a22eaa125c20b174d091e54d87dc8483095c3e28aa8847f2a7c04a839f01e108f6145844084771bac59486e8847311ac11bc6750dd108d6552845f04da0b42119c6ef0cc61aea117c6310c662ada10ecaa90f7e277c4cd4215830a15ec44e856e8427363c6c881ff8fb609bc55241e39ae200046b94027953e03c401380f683b72a8435d8b1f0d71075e5ef8be100ff161403f8aa683a731940c48c66839f320433c8c82839b327464f81cb8d2a2a820e4cc8f0322324205dc5c101762a8a070cc51189e308c5738c24810b30e40708c3a8017002c6258c391876038c00581e703d2312c0428bf91812306c00581e903aa312c0428c4d186230cc6118c25182e301c1098bf681c730345728c0e810b30ec61c8bef15b22fc2005c215010a07a460581e717fa078c5f681df17ba038c0e581cd039e074c0e4800b1e5a3cac5b6400b80162dea0e4c1c91711074e0eb8b92839f074c5d041cd839e2ec20e5c1cb1781038e0ed8bce810b07a40f381d503be078460f8c21181a303c6048bf917f62fbc5f88be917ae2f2407181d1039a2ea45d58ba5173202145cb40e397722ecc5da80e303fd08560f481e703aa30d461b8c23184a083460d8c0917f6084e5f38bdf15a22f82106cc25184630345708c0e8417082c5ca817d172d082e0e68b9883ff182454f41e997fe063460041e783aa078c5f541d583ce07a40ea81d1039a2eec5de8bb517522eac5d28b9901062e5a0f4c1e11795079e0ef8bd883c7078c0f081db1799078e0ef8bda83c32f0c0018bc483bf2f440c28bd283b7072c0ea8bbe8397073c0e58bae839f074c0e78b9e83a7075c0e98b9083af075c0ed8f2b1e522daa0edc00b16f1075e0e48b8683ab072c0e88bac8397073c0e58b9c839f074c0e78b8e83a7074c0ea8f291e4e2da20eac00b16ed074e0e48b8483a3072c0e68b9a8397073c0e58b8c839f073c0e88f271e4a2d9a0e8c00b16e9073e0e48b82839b072c5c581cd039e3c8c7908b62839f002c5b841cd83922dfa0e5c1cb039a3c947918b64839b002c5b941cb9702072654c8b7c80172a545b7400980122c7400541c780122c6c00541ad80122c6400541a780122c5c005419380122c44005400780122be40054005800a2b1c0034191800a2b14003418d800a2b0c0034003800a2b04003400180022afc001418980022af4001418580022aec001417d80022ae4001417795362a5c559417595322a545584171952e2a6c557416f952a2a64556416d951e002a0b5ca8d001505a6510800a82cf25ac005415d92ca002a0acc7ef000d055e3f5800682ab1fa400341538fce001a0a8c7e5000d053e3f18006829b1f84003414b8f4e000a0a4c7990015051e3458006828b1a2400341438d0e001a094c683000d049e33f8006824b19f400341238caa000a090c64f000504663268002822b192c001410d8c92000a084c5a9000d03f62d3800681f3169400340f58b46001a077c5a1000d03b62cf800681d7167400340e78b36001a06ec599000d036e2cb800681af15b400140d18ad6000a067c569000503362b380028197159400140c98ac2000a061c55d000d03062ad8006817f156400340a78aae001a052c555000d028e2a980068143153c003409f8a9a001a04ec54b000d026e28e80028133146c00140878a32000a042c5150005020e28980028103001c288800480f3001c287800480ef001c286800480db001c285800480d3001c284800480cf001c283800480cb000c280800080c7000c27f800080bf000c27e800080bb000c27d800080b7002427c800a80b3002427a800a80af0024279800a80ab0024278800a80a70024277800a80a3138c004404b89c20022022c4dd0011010623a8008807f09fc002403d84f2001201dc235001100ce0a98004805f0534002402d824e0002015c0a5000900a60338000804f014c0024025805e0002011c02b000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2892278c999155106b60d68a7289df00143fa44e590b62a920e3c1c709c9036606c8a9c89db17b454e44eb8bd62a72274c5ef1539139e4698aa689c7233c55344e191a22a9a26fc0030abd064e0c9896c86330c6455244dd90c62a9226dc85d1549134e42f8aa4898b0624095432986522a9a195c32b154d0ec60c983b08987064434640d581aa2a72018c17d00610fce1f98aa880c3000c03044bf8312195a25dc99d155112e635c8aa0896f1acc55044b58d762a82259c6b5154112c64cf8aa885b70b6c55242d185a22a92257c995155103ce0798a9e81e303c454f448b89162aaa256c1fb154507f60fe8aa28957186454f44a9830a15ba253c61d153d128e3098a9e8907186c54f42658ebe2a8a0f0c617153d002600484ec81c709940718c5918b6314462780e10906038c62c80e1189e314462d8629153e30ec61f8c2903c2303405d8c0e89072a740838a9f187230fc61481e104af30342e88c0e81c7120c12b8c3b1872038c12b8c39094e120c25181e118563044129846303ae0934105847b04962e8c5658ba4894f095c61c8483153a309461484a303c1038e6118c2901c60782251cc0d015e303a14ac22304010a4e149829502dd127e66786f719a103de07b8a9e892f05f43fd85430a3d123e3778236891b0b0420e86f302ed121e481890b156d11ee23d8bb684af095c621447188e23bda242c4711de9120e12b8c4483af075c5f1446388c62fca15cc1bf037a05d412783f10571120604a822d035d11b60cf8aeb0345116e236845b156911fe6f182e71bc911f671a88f51c6d11ae0138174887f00140ba43ef9aae07546aa42f39a52341c68742d79bc621c46f2425d920a2ada069ca9d01aa2b74069425988d6285c552425185722b2415a422788c2083621f8b03086d07a647888ed156d079e44b8305155507563c682271545074e2448aaa839f0b5c55241c99552112c1f7413382fa147a06fc133154102f644e889902e102166f182f31bc9002e23e847f0392073c0ef8c7f03a60964128800b03aa079c0f48c61189e318c606820d010a303c6068c51189e2f7c5f080bd0bae2a72042cbe717f602146078c0d18a2313c5f78bf101be17e454f408598122fdc6038c1d18620214623425184a2305c12e80e11859096612e80e104b230c4624800b18c511fe0e68ca888fb32ac65d4269839a329a0efc26908fa095c62481df04b230ca23ecc5f04ae310c61c8c3b18ba31445748c4e84af077c6178c2d041a07860e88c1283bf07441288c1883a3095c23e847f03be078423d81d088ff075c5f2447d88c62fd223dc47b153e2ed42a38bb288f72ecc0278bb4800f358c0038d6488f336740028d9e88ef36ac14b8dac88eb11d454f8e67074a399223ace6506d2399a239caa108e62aa47638a0b1d9111ce763844d1d9111c677984011de111be78781c71e21096e78b80091e3109661288c1d04b6118c0f38bf884a3096423781d704a111be2318bf683af2f7c0eb8a9d00fa2f82231cbef012e2fc2229cc4f18a2190c31e8176889337746f88df31bc637946eb8b071b9910f629285ec886b05dc0c681748487099c149824288631f0446a442f8a561af2216c6750dcd054e5548153029a2652215c87310f205da214c5af0a4a147a213c5fd0611109633c8097035d108e54f83ff0b5a16bc0b840c38dca1074061817688432aa44cd8b491339107e4658aa6883b1b8409286e488370c0c17c817488330f640468174882f38d471b836b121a2a9a11ec45f047910562478aaa88272a7c2e684118f12184a1adcaa5053205d402182d4807b0d5401e835a881b1adc5504405954a0e7c201c04905a110062538aaa87ff2a7c30b80dd07fb188c0bb43f1837606f40e0817505ea0fc455a43fb888e113c55a43f9956a087c0dd81b287ef17cc54e43f5827e06ba1f8c44705ee0ae21f6c0b1016605ba1f1c887111a05da14bc805052e2a921f0caa711a22d2446940dd953e185c06e861287bf233455343dd932e2aa21edc1bd03690f660d781b3005e0f5e0df817487ab18fc3208ab687a727844ee89db13be05dc31c83d18c762ada1e7ceab13c63ab21e6c2e906ae0f2e484890f02ed0f26599892883431bfc55b419d833a2b3c0d043c7887e2c1421c4361860e0d82027c04f0a922a921e2c4cf09250f0e2bc85ec87831c343858ab6877f1ff40b843bd9df2136477d42dd88be0b721ddc3150b660e3a1dcccd519cd0ede68d81c31a390ed6347831a85bb09b416e43b395461a443af43af88be10da1d6c8d5154d0c963ec8a1506490eae230843687532a84377868f0cb21ae20fbc1f715450e8632f8656847311a411c43959db6069c76e439381b603b430f438f8ff224a21b5ce3506d638da1c4ceab1d5a27c44f9817681f703ec54f433b8ed20cea1c2c30709190e0e183848e8703381c70e437f9ce2064c73943779dfa0dda1becb0b09210cf619e8f0686ef0cf4782436f93ba276c55b436992c20e8455243678c322c9430d436595421adc09486b486c716b42b74361893e12321afc66502ed0d66252848e86a71c4432b434f894a123a1a6caab099a0c8a1a3c6910f061bc437443438de21bd455b433f9d56106c756433d9e0206b4781433b95461df40fb43318dc22cf4371432f95421ad459e86b2865b1f4c42d432386462aaa192caa510ba)) (q (ReplayFast.packedGroup 6 0x1a3c34981708c7b33ec687463b88c2184a31bc5450649148e29181328c67129c59781e08c630ba40bb87bd09cd12ae54f86210b1e12aa30ecaab0c3712942454619954e1f0c53083de8c2f16442544615953a160c3ba84ec8c27057c21b460f82be11a421b444588ae1114220460989ae05042404607954e16042d346058182029c274460390fe21ec55b45ff95522a843348a0b097517f63b283b28bf3133c27b42558482095455345f584b211a427245078f76141a2f9c1b115da06ca2f8c1710bce04ca2f7c25908be13922f6c7c1095d109e55584cf03a5047608f811d15690d8e54e8579084e0d8a2f5c401082904e60de81390b35179e34e869b02e1179654e83d30b3a14ac16945e194221bd437245df84420802061c4e509a6053c06145d78d321a5c0b845c18a5204ca2d7c2b315fa0ada2d6c1bf011a06c22d5caa70af629842d345a981ce03e425543a18d2e0e822d3caa70f8616122d2ca9d0afe188418445a38b9a2a7449a857f0c421da418445a192e225cc0b8459f82be2a843b281cb04c916664b885988b3b277c4f0817680ff01fc54e459b836a2b6c0db45998f72141a2cbc43915e611021acc3591555165655584cf09ed0f6e049806f07b5164e01a8161006116262e284a8871b24dc1c68aa68b0f3904721836b1c52382c70a4585954e24c41ef4575889608f22b9ce8d1d410a067408e5d050115c671c8e4a8adf384471545219c22389228fcde91bfd14760038dd28a3736f46e943ef9b7a376213fc27f07dd14666908d348a2f348469d4435886a342a28accf71a15144e67b8d1084ef09dc67345119962331a0e6c1cd198111e66588cc088ef11dc2908e3a88ef09c428f8e2684e309c428e8e1284e3093428d8e00849b084c23c8dea8427001c23b8dd4800f084c1268271000e361a109c2131b7d0936287824d0a323532287c4730a2e34da239c4710a2a348a238c4350a26343221ac4350a2233e221ac2770a1e33a2181c49d09320fe213bc26f04ee335a137c1cd04de330a0e6c25f039a32ca17cc30310ee220417c843486a71a6c4b981890cee19841a9446f8f2e1e52134ca850fbd07460e882688417074461f820b08e6315a12fc1d104be11bc6204395872a11c2299c3950a65149e29385328adb3aa475c456b9d4e3ae22b4cea91d6d159e7538eb68acb3a1c74c45639d0e3a5a2b0ce550509157e7198e468abb38c4723455b9c6639122acce311c89155e7038e1e8aab382470e45539bbe37d22a8cde11be9153e6f08df68a9b09ec6e441e39a82078a2a5cd4303c5152668b8d2a84fb3464696427599e2340a005c00b19c109a661f825e83a309a40e88c1484d33044615425b9e12096a125cf091e19038e0718cca8017038c0058ccc83bf092c65a40e38a9209a413e827501c6077c63e4549849632e229ac24b196d096e785825a867b3bfc19e44719dde11c2299ceed08e1121677584848a5b3ba424243959d8a0e52293cec3072911ee760847a88eb3afc23d44639d7a118a142ce6305090a0e730828286ff397c1bf84751cd50dfe1bf8e768a43388c28fce0f0a3b37f428dcde708f3374423bc2131b7509ee6c6827a84f3362c13c42739b1209ca1f7cd8504e1084e00383ef08ee360c1098d9288ef11e46d043ef88ee36ba0f1cd5303c509866a8826084a7353c129427f9a960932003c51904fe001c6a483ef1ab1001e0038d668a3334cc28bcd1f0a2b3424289ccf50a233394287ccd304ef32fc137c1cd195d097e62a820a839b11cc0e6827704de31dc629825e839b07346504473987a11be6088c2683af2e940eb42879746075a12dc28704b611bc78a425b84b63c72143c28708e611bc789447384b63c6a1cac3951db211cc7674395872a3b8a23dc47b1dae11cc766447b872a3b82231c4631daa11cc7654463872a3b7a142c28508ea39ba142c37f1cf50a0e14184751cd90a0e1bf8e7885030a0423a8e6885030dfc73a427b84f60a041098d9a850311e46d4427b88ee36da13cc27904f6084c6cc427b88f2369a13cc4771b6909ce13982790426365a13cc4791b4909ce23b8db284e309c413982131b2909ce23c8da284e311dc6d841e383c609c41f78d6084e3001c6b74261850a09841f78d5e84c3001c6b642538506094c1f78d5c84a7001c6b5424d850209341f78d5a849b001c6b4424b849609ec0718c7b04e5092e0e68ca48417082c13c827104c231e2105c1cd1945075e129846303ae0934105824b08f5143629980391539142e76882591da50e9672d8e59074a39641c68e5a874b24dc553436986d20e9454f43f1837e0fc20d0c8f111da068417442a39556132c15145099556133c151406b830a023c035412b8312056c09e812a84bb38d471b841704b9141e00088010faa1eb2282c1850aea15ba216c6ef0859140e0c2806f00d5090e0008242885f2a84379842e8a030614054808f00d50d861b08aaa885305f421443a183120e821edc18500d50f5609c83da87a7276c4ee83d507a50f0e54e85b707850c961928aa486c706141b1423384662a8227fc407081606ba27ec1d50f250c56555831505510c161828aaa89f7174c389821485a72a742f78b2d05a507ee55181f715e207ea27cc581031a1d1c48585aa8923124455544f789122aaa27ac6bd15410c9e1938aa689e700043d641a7834e) (q (ReplayFast.packedGroup 6 0x2bc2da8a9e8ba302bc2e88a9e84232a84108877d1539173e05785cf153d171e447857b0b8d172e34985ca8dbf01a436f450792e2141a2ffc44b0bfd17f62fe8aa28bf317e455545898e2615ec2c445938522164a398c53f0e611a8e45485c68d4321dc20d88810a15125e29484968b871ce4551415582aa2a9c0ac86a30d411666388865d0d2e12fa288c8990b3107e629a8510836f19e411181b6816b24a41e481f90b8602d454e4793889610e23c8ce5105051e3e2a286e0841308241018ab48f1b150c06147878cc212fa3c0c6f30dcd0a76111829c817702dc05c816e815f02bc05d8a9c8ac315842b1477f9b723702180c2fd06022ad23bcc935154d03ee54f80f7159a03ea384ce3d06ff1c24726837e8eef27dc7564771869638823b7c01f0032088c1ec4687953a0c2458f83f6828b1bcc343410b828a05da00ec01f003a3144627811702162a743148a9e8cd719ac14143019bc60c046f242fd9bca0bf46f1476d9bc62c1c6f245718ae20a023afc89f060e2a9a1dfc7ff077d1d56555848b161a12423a5caa512b2134e2a284d28e932a7c4ac84a28c8b19142e18c0f01c230ec61c8629015a308c12f4645953a30940578c0f0c891d1e55085310efa12ca3a2cd0f1a491d0e54e8c250c891d0623a86498b761922224c4490d751a963528aa687af06f41eb410385c2040a39bc8a5115205c201ac165001a0a4401a87368e7f2a9414582348e7307f456f81f486cf0d9c54f473782de0fb401847358a861a4c399c5250265125e34984968e631a4c214472f89ae0fd215cc44b05711cae7208eb31ca23a8c141839b8b763a4a081c44707f6040c1c3839b07610cae57d832a8e5315fc0bb45d38baa174c0b840f381e22b74079472781be12ba392c67909891c8e2bc87b902e113c62788aa88e43275c59d89d08b5f025454f4109954e0424282407f8ece160c276407d80fa01fa15cc5af006e0ae2278c4f1166e12c238fc00306ea05d238ec1270dcd13ce3eb84f28e3706d456a81b08e3308440cd471783aa02540d7408b8d2212d201ec09501e5009e0458027007a05d2057c0af0ba22a7a30bcdcd154a37b46f782d71b72146a2e3c5c70c2d022e54f80ff011603da19fc787067d0aa61548aaa8e2b0e7c04a835487fb18841fe46c38a8a0782081c103020a2ad2359caa108962aa43348a0b09651a16505828b0875192e55584a509211916070825f0d5e30e22b6c1d503690abe1578b03056d0c9e25283268a1706440bb4277954e1a8c27141d184ee142c0e842779552142c752856d0d8619120e6c287197a2a743428c25039a0ee43598276874b142c1d28e7d1be638146f6864a8e1f142c3224561874a1582140ce7d074a0a02231c50b08c50dfe1d2837e8a6b0a1c29a427f8cae09fa003c2870cae075c0038dd884e7195c1394473850e075c2398d3a84f3195c13c454d8cae15320efc28703bd038e14380e284e3075c32b828704e23892109c2870cae075c109451d83ae0a1c32b851c886b0a1c0eb843488e30a1c0eb8470849b075c1438657049a37fa386c1d7050e0732287c28703ae143a385c28703ae09da137c28703ae09ba12fc28703ae097a070c28703ae038213ac00b04e9149e2858526872b142c1ca45338a1614ca23dc50b08f511d628584748acb39f42b245639cfa158a141c3a505050a161d28e5705091c2673e8e828b7739f474245b78b6e16ec0b84707827e1312135c26b06a91c160b1816502dd1bae1db8d268dbf2a7c036853907fd1b4e550842f0a561bcc36946db8e921d140bb46d986d225644ab8aa504da0d5236bc1770b3a1f3c4e946d5954213d4369cb3708190be66f182f91bc91b462348161086d1a9649a86a48d9f2a942a28a1509c91b360ea829c8d970b9401b82b683f72a8c10381fa8c5331443148c4e8347037c33481a28d8f2a8c0af822103f91b0e1e78eb28d633aac3588eac895b2a8c11180ad09591b060eb828704de127c1dc438d871a24a2170c2e105c62ad235ec07b00fa0f7a35dcaa508fe37c235cc47f1bd91ade3dc83dc80170a1c65586b700150a1e63980df18e9075e55081d70a1a0a1a35bc1df01c518c63188aa68d6b117c22145cb8b9614fc2e042d5862e0f8c16a46b3893e32b2358ca0113fe05da357cc51020e313a355c5c70b9605c2120caa704821a962c183de8d472cb41d646a182b2055427146958fb22762346caa302be08a40fa468b95422824334832e889b113455440a78182029c275462d8dde19d4371462b8c5a18ac55b468984522a7a325ce031c3638b432542ed85da05d2331caa10dde198c1198b2309e9194e55182210ca51a1e3778176867f1bc4372420b812e06ba0e8cea50ada19147598eb5067e3a6c74f40e183a203841054685850e00e40eb46839b82375a340ceab14023ab21bdce3506f638da0d0c1a103262ada33fce8f1d3d19f63e88176879738d41e58e36821303ac06d84e081df042407784e08cf70eb407a83de8cb3196425f464b8abe161c2b08e510ac60a0c32546718a8a2a7a08dc6691541045e6288c4f022e046c0ba466f9c3219b67168e408cd7390472846579afe09546c04655954608a4329c15f03e9194622f84408c9f088c0fa464d8966029425a464b8ace3a1432286499d26191e7518eb28c8b149c23a833d0a5a092c1bb825a8c83) (ReplayFast.packedGroup 6 0x4bc26247258e4a1ba2443c109110d180e6f186031bc92226295862305a5221e0ab8176910b14ec30284da90fb0e0443e4883891e05dc29c848c8433086410181fc9103299c55b41259542278433287f1024a076a43fcaa10de614ac206487d8ab2158243dc5bf0b66193c54f487992b224a2051c0a3061121de55584cb09ed21ce49a84ec90e30ba42bf83e08197032c0b8486f842e080230cc5830c310dd671a83751c6d1ae66e78aa51b86375c35c471f9c6a38dc1bd871f079512c655487c1096121ae3ca83f28e0714e40bb46fd8dfa1c0c0bb471d82861c720eccd1b03b23472253c3fd0dbe14e459784a690d30ff41844865813e02fc372486382ae03bc0bb48618a3a147a1ddc95907751ebe71a83711c6d13ae04f84ea8caf1ee435245bb90ee05da296c88f12a624a2057c571015e0dac70542438542090a24ac52d06ed11de49a888f050d11265558495098212421dec49509362ad2143c5b30503255c49441d78f5e0ef422440af8f5e02bc67185bb0502195c0eb828708ee392a0e8c3bd03a10e963d783bd074907360578ce303991b0667180af0d811c3e1de870e8a3f1ebc28f400799c602bc2dd800688e702bc67184728aaf1ebc2ab43818f5e0e02138c7af015e338c2dd8270842702bc67182128a3b02bc671851c886b02bc671843488e302bc67184708e1b02bc386450f815e338c287470b815e338c385426f815e09ba070c0af01c10ee667183b884eb338c13a400b99c6002c6788d04867b0ef419e4377877a0dda42fc7af1c0521766718cee90b7338c67548598f5e381230cc9430c31214e05384da90a31504272484f8b620ff42fb484b91be12a20a3c67513c21fc2093c127028e274a126cce30f5e02bc109851f05e6093208ccaa715521f0c08c8171017a032c2d341198232048c1ee48438ffe17f241fc13f0e2d20ee0f9883b08be083241ec4c501be1f4a41dc1f1015a02cc54f8aa512b20a8c2a28413012e1cba28bc51704a520e633c86e0906f2a7c4ac86c290630e7400440c381ba030a3fbc7c30fed0bce6e6876d1b9d077668a82f283b307740ec8174904f2a9c447893509c11bae6838d130dd520966f182e71bc9208649189190759207e1cd8ea2903b2004401817086c32aac267836089632aa44ef84b09037146413f450d8a1a2a8240cc5bd10061cd2278caa913be13c240accf3076e33ec3a2481388a210ea168caa5073e01341684811899e1202168caa508d20a2c168480f825e04aa3a1c7f9052e183c552425f815e2a7c61c862904dd095e057825f0e8502be6068c0f04ae02bc54f47e199fa343c3f04383899e0e0a3dfc0950f7d203639c8dda883f2a9c4a18583083d2016267830706b11ffe388871302e11fee553841f16b2138a12fc25f01c218a461d47f7954e24c41d645cb8ffe172a3fac44b08811fce0af85de8e472a9c13b872307c11fc64e98b4f13a91fbe2ce86650841142e1ba89090a151c5613684d70e29106e6f1841b1bc91fb61298d251a711a866f186a11bc90b1e1aa8b0906ad0b1616382c50569094e2dd825284ff16ec13f42618b7609822a5c5bb0a95078e2dd81e2842716ec109451d8b761472126c5bb0499142e285817481872a944ac80c28fd72a8c10386a8851b0a84146430b8616227c5534649953a250c29884ec8aab11a421b44499b823774224854f1c0a155470c85591c5a158472085670f22192438744499bba1122281c3130122140a3f4c47d1c411e0629e878089a3134426689ce8fcf114422584208fb72a8c3638adf0ca51f4e3ed8b5d0fa51e36401878c8fcb15143c4841c8fc7378c4408de48fc30edc69247df8d222a822edc451089612ba085c64d021612d22ecc5db0bb21b520e3c49d038d1f760a281da8fb7230445e84ae8faf200c2a184e48fa7230445e83dc8f9b27345ae89ce85db24c43fc83c8810b378c6f2808505d913d627a8b23096918c603680790c611f2e49887ba8f931d843b58ab68f8b14f437986e487e71f1455341c9844606cc01781ae80672aa40e4844b00660fca3e3c59109451f1639482ea8f2b2a9c47787948f7f088c0d7476f81121dba3ddc953071d07060e081bb15691ed604480fa8c7f19e40da42db837a04ec38d41cf954a0b6c56681ce87c7378c1f18de48b4b02b454e43f7953a0fdc58f85a48c7318e431f83888b77351c1088d4481c716ec07187b31989038e0718cdc8f67333c6688af519791ebe6fd8df90616227c55347ad8b7208523d5caa90cd21f0c3d4c4af0f4f2d741ee45ed8b3a17b40bb47a593c22a9c2ce857f05d518d605f81768c5f18bc31a81768f47096421b45238ffe148a30dcaab0536186a2e2c5c50b9205c2254c57909511e867168ea31c821e441cd479f954e24dc270464f8c9e2a8a3cec37f0f3738f471f847d1c4214821f6caa3040e0fb40fb479995421bbc2a3c6650969013e2a3804f153d1e5e03d819a8f2b1f0413b43f7953a15fc31083f68d532a8c0fb8ae303f9159655584a10ea909f613e8d071a2513a627480ed09d9158e1038200876b28541da42ef95521bd437886a90dde0bbc0bb89f90bd90a16142856484e70a142b1425384a609ca2ddc0e319bd15962dd856484f716ec74a427984f2195c13d8dca8efb09e46e3473984f23712141ce5305051bfe1b58aa707961c0437f825c8b6b)))) (q (q (ReplayFast.packedGroup 6 0xe042ac49ab8386130a171c44705c609421eecaa90cbe25cc1ee49a58eca19a425a49a3955219944f084208fdf1fbc277499f8b021cea368caab084e0c4414586d0933b223c52b88f10fed0e9e26483a700111a060a286ec855b1a0443886b081a70aac15680d28f571bcc25c43c191e20f0225dc451088112c653087aa86bf2aa42ce84bb09620d7a3d5caa914121eaa418c4d510610f0647682e90a5e0f023d3c7a70bb50e966f8885d1b9e3a2447c8dd71c2a38bc2af85610749266e599859e915f0a94457478782c21e1a38cc7650e312636116898c933332ac3da4997953e01341168988932b04141d849939d7611d205fc52b05a602fc36a43d38bca0f4c2bf868687830f0420647778eee3aaa4c8c4c107f5131e2638830931f1d54284813d0256060c2cd498d899a05040d746d1884e0c4c368480f92620efc494474599f61d1445e41c7889e071a3dac1f9093e235a146c4a1101e133c1464229815a08a207fca9f01fe1ed24c5ca0b088104c60de81308cb319cc32c4989953e0e7c07946d188d21b4421b878782b605ba098c131033908a60af82290ac5198653086610f0e160c3b38679036b0afc0da497f9a4a0982493c25712fd21de7148dc310ed0e9655483cf1d123a6c1d289271c421e4423e8e40883f2d5c20f42719be2155a057c271015d261e16b8db892ff07e446b497d8f8620ba4bcc067079525364a68e4087e725e41f948f9954a373c23f88f892f70ba438081e892f31ef413b47499c2a0c0446a46718ce21d22461cdc1118521de6eb88c08e570a8443b470f8ace38543878e2f0e5525de49a88050a5925d649a887892df3b9c24584a1124d22de45b8c508c6f2a944ae863692db2a943ec895d0d9d094e683825292d7098413c49698a8a03724b3c7890d36179c2e287c6894f01a425342839c7a0a0a4b2c3070c391d8e3b1830881872a9454f878912b2030a48dc7891235258e3be8dda8cdf37c433743e39c7e0a0a042c08507c50e1e1c381c092c302a40b7495f89d205da1e2c4a5060e0f1243cc5b310f1255620087548cb7133c240425b8cb612fa125c24b04b525464f084c2929f19d44e7494d921638b2486c0bb12190d3e183834e8df721940bb462f98a218bc62746f98df21bec55b4949880e13da4a3c0e108f125162c7861e921737c442e48a398a2047462744bd897a228a3cec56f0f3921661a9885891ef254c17640618086018245accf319f6144c47b48598a22174a238ce2f1c810bee6798471076e206a17ac1c105f60bd237ec07700ce0fca356ceab13c63ab22a5cccf0dfa3342177c6670985029635680a505dd00d6008800f006909e62a5827883c7078c13c454d8a96153219ec1e30a99092e19e824a8aaf21642ab48a790b2386a42ec8591c31038e071885c84c334fc130485b99b6216a41ec83d1551040e22781028f1b1e3455243bb92760eea1c2c385155522264448a9c90f722d45504807914e2aaa402c5d110f51f5e4028aaa8c63020431847d38fa62aa230cc7d71549146614b88068a07186455340a98152140a123c1ff048d09fe28c827e83370dfc2b78e3c80df01bc0cd411798a2313c4858116821b1fc408684208327278433987f080e70f4c0c9836e80d701cc035466b830206d22ddc5bb09dd18e6692851687a338bc33543899d563ab44f78ead071218e44f483d09283341c3f0493f8cf21c5a17ac2f507ad13be174859d09de05da3d8c7ff01061b82253ca9f00da129a239c7b109cd094e239825280ff01fc54e493d83d223aa49cc4cf08310006000892f8b7216f40b8492d813205c2493ce9b15523a241e7864687730ee4289492192a61f5a48ec93707160f8228cc435076e146248dc53f0dc1237646e88e10f9913be3e887c109dd19be42c866f0f21217e6f7885e922f0c5c3a5410f98a2043c627491385320942048c39f0121244629e86e6921b08a410048b7989e044445b4191895205c2042c191010923f647e827e9217001431740f381e62a7a36fc6df02ed240e040806d00f21b5a480c27b1d4523f628585188fc736e45528dcf08fe22823b6cde31bca1f8c2dd44ed8faa1b3a051c0a309d9185e42f876d0c2d23e66eb88d4823f314408f8c4e8437086c10048f7876e349247ace351c6e0de61b883791569239e0c8817491cb34f4130426b899605bc150826a91af336442d4091862602421c2c4a5070923566f6885e85eb0bd40e048d383be038c42e8d010dd5234623c83b8812302441aa4481827a1202467ce2105f21c7c45fcdf10ab221642b08e190ace38b445f48cd877233f2465c0970be523263c4878e8a170ee428a44859c6a38dc1bd850a86ef12141bb451f8a361a8428f48c79b86375a285c90f0a1523162bf890f07c120e641c81b09187375c71488c19bda217c70a46b98d72217a45fc72b0e1d22f669c825291730ee467e8d0e839302540e448b782262ad2287c50f04fd191e2b3839b0c8e1c3a45ac6ef0cca12e22c9c53d0dc9011e02380ab0b250e462e2817104871504099420f848605ba079c09501e5071e1078391038d22ce05682070529148e29b85229163297c52d8ab6915f05c42c4c5910b1122b628e847f0a3d229e26088a389321242450c51b0a3d226e0a8814d0759225e04e86e69127299c1a1489181e62a7a20cc139083122362a283b4825f) (q (ReplayFast.packedGroup 6 0x133c0b9405181720194555402f805e014405c8aab00cb287c284405195560144267837c80a3173c03281f3041a0964017846903e21d5c02889190ea2159455485770166263a2bbcaa50fb22a7c4ab8a9d0d6a15da1d2caa5153e01b429d83958182136a028caab005e2a7c0f884cf06fa13dc5538477153a02cc1ca8508805f01942b281f303e2173c555859b153a30940568e49153e1e24106802f153e1e2455587df15421c0402884cf06f901465548aa7111e1872017cdb9005e133422f8aa50ce215142c8842500a100be65e89f10016095c4f68d0104fa1bac2a6820d04b22a7c3c48c391dce2aac75d8d070d7611fc3ef8aa119561fd415484cf0696127c3f0830713aa06bc0d98261154e382c3c7802f0e72373c08b85511bb610d41c083a48d772a7c4ab8789154a25b43388545100620042c8896702f205c230ecaa712621f0c17489550759166e55580650aca166c267837c8b372aa4553888f126a27ac4aa886a856f095415b4577954e2a7c4ab888f095605dc4aa879488c7223c30e8aa6826f142409b859a872b04f41a581ae86ef373c3be8ddb0a9e1aec1c0885d1c5a157c2b085671c821e441cd8ea31d6611d41ca824b06ee118c7578e9f1d1e0dfc71e85771c511876455861c8f770a2c1d745e392761eea208c41102e1177654e8aa113d61da4298895e8417178c2ee83e080cb07cc106820b154a019454e80ad153e2c14425c2590c1e1f7c5508789091d082e0328a9d015a02cc0f981f1041a09644c7884a82e72a7c2a281730416104a425ca9f0eb61f92032c06508021d52032c065145a2a9c5158565155207cc4bb8483110901960328a2b0fb2159455489e103e62aac50a8675028e13444b9837d103a25dc553406594561f642b28aa900ca19d43c540659152017403285651552173c26c837d154e24d43918759109528b655584cd06f928ae5528565155207cc514c3c708a2221212dc67304b5280622889e8910b280455042cd82e20efc16646bf8cca1afa1d2cdc1074915de6e085768d0b11a434246b5910a2a9221ac435076e145a319c633153d15de47c8e14873b07040d940c3954a151406142bd88961ad2046c5770d4500ae14c808d0366071401582e110620e7415e83568d172a843b2868a8df71f9437d4a27812e0254512ca9f0f1217343384a23903a254c27241438252050c39d41e1839610da060c0dd03c203040bb4a218cd2285a50fc13d102115561458554943b2cfc25b416989ca05a426e4321846a187a028c45f04b20c842f3880100a1241e33d83ad120e05da50dc78903aa08fa244c4cb0911286654f85cd12b203724ffc44b08811e9e22687a691172a84298868a8a6f1bcc29b86e68e0314e437982c088b7222c38089fe85ff0a4c30742cf89b2124202cc293086d015e02c805708b6131a028c2ff154900ee01d804500a22ad2079c22301e50b3639b84f28567138c13b807d01a904ce272886702660b9c15940f1859e0b34078497d86d638f24a1c9430a6228244be47bd8596140218dca9d154214c418d436589b2132c3e6431b8ff22a742df8aa10ed227242eb8a9d128613a41b2840d062e0c6c3de882e942f2a842eb84b28c6b1364191431b85a613a431a41798a8a285418d404d845a01340bc4a1184ae1fd2360c6c11541135e13684d69243248455242b18f3e09541584a0d82e214fc2f849f181c632ac0ef46618e2219821e0c3c1154125be4b78aaa87e72a9c4a183f2817f02fc550428d851a2aaa10dc203043527464f88aa28e171c2c4e8432d8e160cb2156c2ad154d259e4b38a9e8c4b189454e499993322a82279c97109e5270e4e18aa485c70a2c17144bd897a2aaa1a7c34f155526761a78aaa8dfb01e437e47f78fee2a9a1becaab06fa13da038c30f00e122564ce8aa68b1322542c447b58f6a2a82269c4d31549135e26b83568ec707540d746258c4a1d8a505c44b088128063b489e893ff283c0d349fb953a1da405149f98c421a1a4fbc7870755076e33281da93eb295c52e8ab693e7151419843d387a62a72496c705086d120e14b891681b72a7c31080db0905048e14b844b0b2d032e09180ca824304844964411953e14fc2e484108567143415949f1844607d24f7c4a3020e187a4f6c999154127ae55087690d221b4a4f4caa10d221e624f3c5bb15492796368851115492646264899093c72a8c05d865493bf056c10645018896165a038c0710a0105660a8815909b5277614b828b10f22a921aac01700220a842678354889b282c226491788a210e2468c1cb087122f655287f9122d1fd665e8aa11956127c46847b785260eba3cbc207094a1e5a279c7b709e5041612c87f481ef2a7c082839901ed1e2e50a87cc865b274445e42ff92a60cb217bce3f06fd0bd60de81bf05ea0bdc17f817486571e0c3c581e886532a9c195832893ab19e40d749d3953a160c49a8308846b013c2a2823493a3095c29a8cc511ae2502331caa10d22198a35fc53114121afa22cc097012a104a21dc4590875273e47288b31a5d27364ae858f11d5272654e8943078516ae553889d0b5506ae24f8aa0834b06ac0d280f0895b2a8c10384ac85f7309454e8a9f18761abc17d49c78e0a22ca4e2c52f0da912c62588aa893870e7c11a49bf8fc6148247bc88f11ed26d655487c109e126be1fe8686935b) (ReplayFast.packedGroup 6 0x385211ec3d7048d07ce26683f4801308c400441f18a72137a0ebc54509a5073665e849f0565055637588e4826f113411e40c791e62732062c88f11562a9c252841480970da44ac8890805705542b28aa90b362a9c3e187c1039a24d412a802f0eaa2aac0f981f10b9e0c5426783c7041a28a41458aa1009627ac23281770ed215fc1f080fd0612126405980c5018e1b2c15783f1026e00aa0aac1551b721d5420086450a32159455481f31d760f1c10684510da2012c223846515421fd44cc81530cd222d467981d682ab1d5420081cd0aca2aa40f980450b9e24ec1e38a2908a21f7c55089eb0ed214c41ee840d0b361bc437a8aa714ee05540568a9f12b6252c2e58ab7017a241a0aacaa7154214c43b4893b0eaa10042ee83c3077e250c0aa830b05510736550859b03e60f1c228875508022aac54e8045015a2a7c4a5895b016202cc2b28aa9154e1b443c486910e0229dc48a891f039a1f0c0a980df0cca241c10682a706860964392820e839b011454e891f122a29dc3a88aa70da21a440568a9f0f121c0424f8cbd1c1607cc1e384510eaa10044ad8565155207345008669096a054c37886f50f8205dc2c0848707c10736555802f0eaa12646798c2504ae27b40f983c70096011454e80ad153e256461c8e490aca2aa428c83cf1d363a24710820d0516111c2328253153a11a4232845711460732129c8a3116a094c42583ca84a7095c29a80e3001627b4680827d0dd6098413c8ebb1b720ddc65582528a9f284428a453f802e0044151451983e60a2c22f843682372aa425d811b02a513c655085250da913b655287d9142a1862274c4a10921139e2a7855105e6376a1aac6c3153d099e1cf809504ce0d5223cc25708f1134e4ae861e8913095427344138e72154c6ed8381117d0ffe39b85e286cf007408788e708a50af62768aa48567331446b426b817a0bb2134caa7075a24dc15942478be620e206cca9d13de03620ffc873153907ae10b82251569054e3d48aa882a32aa44b886b6829b2a8c3c483b282970a2c15e4129926a14b208ec6f309bd045e1cb8095027e09aa05acd131a4d019614f8db880a3174444787ca808b00bc3aa8401155601442b281f30b9e019455283c708a2011414b860f0f4602d405980ad153e1e2408b8789052e1e8c3aa840115522d4c18a85770a121fdc2d3889b154e20f43ad87d301ea19e437486e102521c0a08bc7df1542045c54f814b00f20374123853f04d2202428c41178e022aa4441859d02a205340a987270cd21e5c41040b580ca2a94022829703e61e8c028856515522a7405a8a9d052e183c3aa840115521e243ef8aa106ce220c0a8814d09e226e448d859b0b422a9c2bc87fa816b2a9454f839f0eaa100455581ff145227ac26783150aee02545538935079a226c39484e0808b07cc0f881eb07fe00bc3aa81f300ca2a941e3804b1d76191429a80e3001639242b28aa9023a0f3c74d8e211d1207c40f580b3015a2a7c61c87891a0e15dc2d280b5154e382c6dc8c250eb61b44145820d088e212c4cc8cbd0fea2a8465584651a021bac3f0849f0e0209f42a6826107960ddc21a81171146011409b43ff816a2a721b3c5a307fe2a9a032c05103e607c42e781eb142a1f3c032885506ce02b454f87890eb6037441b86fb0516183a1b3c847016a2a72032c1f303e207ac0328367153a02d618a85770ef202d21b3c0510f9e28542e780ad153e1e242a284d301ba030433a8aa104171a44340406580a21f3c50a8aab03e607c42e78483100621143ef8aa108262a8402887cf0faa159455485cf13d622140bb83ff041602cc056806506cd104e54e80ad153e104c3c4809701ba051437684cf13a90d9e1b3817087ff1d542528aaa84171da455389350afe1a1c27480fd062a082a08ec75508022aac0288565155207cc0f885cf03d620ec244861d153a0c44553889f126a1eec05a889b154a120c3ab8845023a22141ff4367953e05dc1fe836686532a9c18384a50651143e67983b70a1d16963aa8401062a15dc05a85a70fee22ec5534517926a10462c185f687630a5c14586ce873b24cc4958342872f133c3df43678b160d9a069c489155501463aa84011556034c552805103e607c450a82a9060e2c341888aa706160e5c24187df023a2a7c3c485450f1e11644ea439783e607c40f586cf016a2a7c49a85a4823b2a9c2b28aa90b9e02b405d8a9d031227ac49a8885103a1d642bc888681a707cc1e384510aca2aa40f885cf03d60834223844f08ca2a841ce8db905560a7c3aa8577062a100455385a70fee1f0c498875100fa1f4c1ee80b50346203c4038817037607042bc80c913920de41cb83b101a604741b3439d83e60144106845f1542341c65e849f1956077c66288d708ca0f1c22784471d760e7455081f3078e15940f88aa906a619a455587550b36133c200818b154e1e9c0d987b9012e025427d8410873b33cc40a81d79542127c65e8cab03be331446b89f11a021bac1308739076e002c13e854d1a0e159455483cf1d3600bc7108e8903e22aac773859b084e133c7058e490c8a1fd428a851703ae38d43d78337073901460f9805108d2083230ecaab09960df22cdc965155515de55582a9161a0df20b9c37d09ee2a9c44f82ec80cb2aac0c482a1099e13da028c1f3041a01440f88aa51556))) (q (ReplayFast.packedGroup 6 0x146445085611c2a38bc0c7405b8a7e035c1068aab01a60c4c550849f137a12bc4d9869f119230ec65e8cab128e1df4466861d154e17bc2d084fb19e60ee425e81df0d0e0774005827d0e0a34bc47282790c2e392426584911c16134c4b889731d763b9c220898b13fe113c2238095076e00243f688b709ce0e0465589471542127c2008aa70996341c285881b1b861c2c181805b05fa0e641d18db900ca0c6c3fb82ab06f226521d1ccab128e2a8424f850b10363a247058aa707de14643bc8e151c5e157c2b0818f049a22846128dcd126a1c8c442826d079900261d18008831f3a242b78e430f36063a2f7caab099605f42a182a30b7320fc37044af955614fc069820d06261e1a1c7c5290e4d063e3c8818e85e32824334852f01420e3a0c7c39b06fe0dda06bc0d708c2117c55284090816101c22e8455137a26dc4b989b312e22d744a4837d154e227c4ac8a9f031e1f7c2e987170dc208ec550853d0a861bbc37882f10b4110ce0e184c2831f2a8c5558949080e124406b845f154a102c4ac8a9f0a7e0c4c38286a9031e131405d864e81af117c552840b080e26ec06b829708660ec42f78a9f0a8616840c282cb092213140c1871a81af11844de80d70fbe117c55289b30f2e101c20489b7137628944b889730ba618642d0840b08ba11545ae87170dc21ba429e8aa1068e123c178caab03a60c1c55386f50622289438b849112aa13a424e81d101961c6c04a81c303820e641e683e1035a0bc20e8c1850232141454e8177138e1f041d986a705b212ba06bc461136626ec22f89bd080e2a943cb86190b4206146e68cbd0816117422a8ebb1dce2aac4b88aa3154232ac0ef81cd03a20c1c1888aa71c921c1448b8793092212f406b8119153a170c3f581d513e62a7a0e8c40703a504662dc84a881af25547448e0b0016077c343827d093e34c4551811901ae36e419e87a302fe082410381951a360bf43d78c2319e6154c23c8cfb0dd60e041dc88e50fda258c6e0890b1bae156c46a85611c2a38bc720879107360744747837f1c7a38a43b881b08f471aa40fe81d50ce11e5e20384d303a51e3e04b8591153e088c0d744b39a0e0edc687897e81872a7c2e680c2862f0c5c2598cbd1a5e2a84655849f03be0acc38140e181c2235c42d87b3128d12ce25986d08efb1b2c662885b039a32b44a3441f883e2a9a281caa11956127c493441f8f86298420f850282ab09d40aa47038cc61a1c13e86eb0e051de66f9885c8e7337cc45345579be6155a394cdf1114d084e109885e8a3b147442f44e78efa139a385c77d1bb91bb639c84e68d831ce46ee469b93e233fa345c9f11a01002e4f8800a81c7038c67f468781c63402331c0e30015144e36085128a2b1b0428a42578d8233f20fcc25703f114d612b853481c303840fc464588a2096422045cf94121ca221ac70b08690e963d38aa8818b0314555405780d20e92029c05300ad17164218aa28afb171450640bf817e2a72096c15b025915562e78aa2853b025414e44e989d22aaa079c0f3153d096e4b9825a896727c425983171a5e1bb2259c6811b722ccc55289ed0ef20c5218bcaa11956077c2aa81cd0eb61d443408db9062e2a942be8c391876038c32284b305161e4c0b281630a1112ce554888b184a095c3fa869b04f22a845558aa90cd21a2c25988171052273c0b281630f1e1a1c26985dc8afb32ac0ef80e31542073432280e10fea1a6c4a0896a862f32ac0ef80e3154215540e686450afa32ac0ef80e3154215540e686450ea21d6c3ab86811b7230ec18b8c2504ae1fd434d896b1a0e1f822bec0e10fea1a6c4a0896a862f25642a287f90cc62a8449d85310afa0c5c50a88670f9e114a2bec0790af9155655586811b72057c1148a9f0aaa2a944ac84cf02e51e3e5548a090cd2054c200848a8ef3038412b8c3b184a24ec1ad46fb81ba1bea061c0c3153d12ce416882b09651d7e4ac80448e5319a42ce87c314c226822bec57d109d13ce3fe88a509e51bb632286ec8e4f2a843b28a208e4b33140d588d682ab09f40aa46ed83c61bb4472470391ca078a0aac15503c51bb668086ea804f0e7c01346cb81c214d2361c15f040e08a435bc5df153e2564022469b9a0233f40ee46818d3634bc19e89f10d011ad668383b701691a6e65581df01c61a6c65581df01c6341c34083b70a9a349c6898d01154208a40e6469b987203843da86451a021bac2a6468784ce2582340cd0700160edc2a446458016340413e438f871e2a8230fc69b0f1205e227ac4f51541185e50a878089d7027427545f78daa02741604453942a1f142478176887f0074087843f08a5178e2b7879a807f098c01f8356804f2a7c04a82230392009a03ac01f0032081c1eb807508d903fe54f80ad044603fa09ac297125104b60968135098917764ab83c88b9f17340a645a5807212ca0a8caa914c205422d1cb3304c915467068aa70ade25f228dc1e90e7a0ba228cc8f90c2e2352269c75f1555103e2e885bf03e91036252849287eb235442f82f30a350fc60b283ae871f287425c43779d123a3c0e8435b92b20e3a03fca9d0b7e01fa1a1caa100c601745048529142d01ae05b806a861713641be413b954a103c205813b0532073a157ce35120a38da153cebb060a25ba130cdcf154a11fc2a9425586f60dd41ad42538d72) (q (ReplayFast.packedGroup 6 0x13c3068955013622440ea89210b42033c2c6813f01e6124438d811701d5008e555828f0626008c382820d08161efc12940239366016c1298007004626f414880591c42021c2d08dcd154a392455582910542026c551883f1a5e124465e80cf1c163aec7738d07027e1c6c075869f03a22a8465582650f8a08ec61d85fd0dde127c0ef894707961df4679856505b60edc17c88d3119a0ee43818e890fda154c472887d0389045e551869f1542099411d82d9028a1a9c2b281b481d7060c3834087800e2a942a18aab05220a8418989b31376001c14b84e506d2001c5528253137a26cc4b880871546026c04840cb8bce16e204dc46113bd024602e85e70bdd021e08b8aaa80b32aac4b989710ba2174c06685a1010e026c32a86e103aa0c341504023870a2aaa003caa1000e094c02d8097155626f44d9898d00460754111833115461a44374848f01420164027805b04a60e7c14589c305ba150c2dd858d0b4101661e28aa68047094c1cf8aab099a0d1c02d809703e6034c15181af03660c4c02481a500461eda003caab00b6025c12982c71c160d1c61d86cb00b22a744cb8cbd0efa1a1c61286af0122099c38a84d307ca32ac12b81dd0cc609f422f80eb1a5e239413c8aa1093e0cb4273838112e225cc55185d3154e13347248ebb1dce26f44d98d0704fe370c38580cb069a0edc744849112aa0bf42d38cf31b72093400382131c2e15bc3bc8e2f1c86157c139818e87cb016c04b8253137a26cc06480cb0b410ece3b483b281d71c1410640599556016c04b8253058e2a9c49a871509a60244133845f137a26cc06585a101920f840758059073e135c1638aa70e2a134c49a83e112122a9c49a895507be260c4c287df0fba2a8202ccaa304461c14397805881970e7c5558091099a05f40658117131a2a8c34e883f0bde1b84027873e8123132c1368090874723c437c897a868f0a2c02d82530c1a184422f89bd1366078437086d0858f132c1cf826d058d094e1d1828b07461b4454f82530b420e8c22f8aab0996016c2c589bd068e033c4b889730d5626cc5ae8aa30f122aac22081e115420994374888303a61a9c1838aa70f8225542ed43ad9556132c4fb831103a50e8e4de8a9f068e2a8c4d98aa50746118425743a38fbe23221c7c69d12350e1618384cb0819094e4d989bb153e094c0be83471546016c04b8aab137a0e144ac8aa509961b64150828b07450e164d989bb153e094c1a38aa3137a25cc1c7838505160e8e00b801313ee078448d438f80ba2a9440e8850870b05f41514347955626ec4d983471556016c04b89bd1366061415483110e0a0834230845f09fe2a940ea854506622a821a3c5a104a6132c0e98aab06260c44382820c86072a84504838e85fb062c36685c484a7117c55289590c3107167448c3b0eca1da46798a9d184a0bec3578dc3000e1c2c3bc8e2d1c821e441cd837706fe38f47148e1511aa0bcc28e418d8b6e1da421e413b9556132c1c2411b84da0e7c0e240d7934a2a82065c2a10e29016e02d8aa501ae032c14584028197016c552828b1556133417e849108020df47058315154629dc53e897112e6174c6978d0700b6373c55280d71d763b9c4de89b303c2110425d86d1154232ac1f2849f03be0734381829311ca09841c0811b19e60edc67d8d0f0fda258c065805b1b9e34bc5558aa51956077c5508aa305fa035c36881cd0526239408d83b71a0e33cc67d8d0f0fda258c266837d1c161c0c1308381093e32f4248844107ca12ec0f08401062a26f44d9891b0a6e2a7c61d89470a16206c35c8dc31c2a375c3bc8e2f0abe04ec3a686e1009e270a09dce891c162a9475d8ee70f320f2c720827304a6261409d83ad0cf60ba40bb8909073e0632129cebb1dce0d0c3f18e49031d032e2d083030f320d1c1e583a30a16206c6e18dd70ef2156c1298d2f093e2a8c53e8a770746142c40d8e2f1d12127c65e8e0b154629dc53e8d2f1b9e2a941e58e4104e604ec06587530f1212a454f8c3b153a3094357882510c239240c74403954a10dc1f8816305450e8e65e8aa3128e11e461d8c250f1224d4065434795421bcc44b86d481972a8c1a386e904ca1bd4065815707c20de6243814486071d343a7848f0dd2141435386f30bd906d63e08152831b025426b413b92621f8c724818e8237016c5528aa305fa035c55586d1099a124422083e5154212ec0f08401137a26cc4b884fb0eca19a408d85a10e4e12d43e0891b0106051454f8331031a16040ea8753027606d217ecaab154e0c1c17e42938d0e1baa0e2caa50526100c0b74089843e071404481b285fb2a9c1558aaa835b06b447f88fb02ed0aae266840c80b7016c54f80d7155626f44d984cb055626ec02d8a9f12b20ec2155c1e1086e074c0e8c31106261c143c388c91545016e06b805b154607442d081850a7e1c1410641d180b6035c0be8aa30546058c106406588f2142a02dcaab099625c44b985d301ae3aec77389bd13662d7429f80d30c3a083424884af09a60c4c5538e0b0d3e1c142008e49197a2324697800b154232ac61d849f0c2e077c4a3877d119a1a1c0ee827d11ca09e42f785a109f633cc1dc805b09d20a2c1658e891b9a00b441f8d0705b616b411d848f076e142c20d81d107961fb440d85530196258c6e183810b4e242c6eb8db90ab6) (ReplayFast.packedGroup 6 0x2a840908565155219a43eb8aa7126a160c5308511031a1ffc15f84cf07de17cc1d98a9f012e175c0b885a112b2128c0ea8660895305c42eb8732882f0c1c2678358882738842c381c51c591046710855d0ab238b41b58e0b03a1071639481c50e710abe20b82af0df21bfa201cdcd154a258c16f43e59b86375c28c435d930e2182181cd1d0386346a010c021003e106a178c06700d2093a00dc0190036106a16fc90b130e0742018c031155502867558ead0eee1ac44fe862a813b0e040e8855b0ac21c3a04cc7911dce191a018c031013214ec1818aa4813300c4050809d05e22a7c55087650cd2100c36a845101321a5c4f28171030a165c50f82ca8063309454e82df05e20d7465580d1154219a43b286d1154a14442a087ff079e29846dc804f099e0f1470583b30b4205c42eb81890b3219e401881610a1100c6018850909ee1dc401a87630b4500c632c83cb03121d943688aa51b9a3aec6128535153a013c1138e9b1dce142408a8e49006a3a244da8d2f0b4600c40bb8a7714fa1e14300860b09f2180a1d9c57b09f60afc465435d953a2a7c0238a1f0542109a181c09d014211a41458aa10eca19a420186d50396204a178caa70fad0b7e16f82f114c20d7428883b30b562a8418185a10b9e0c5430343b3899e26721aecaa50da10bc65538307099e0d6216fc2f11541049e44785dc8243008c23084ae820f0fd470a40839a0e0d72018c2930e0623942094023955612a43688aa50062256454f83690b061d9c027865b0046041c0418115155214443ff8120822b1ef41898594806312a4368803101322a942df89350b061d9c26784b51552298428887ff076604543d68097155217cc15f8669154104865308a9f154219a415f83ee822b211442480990a221ffc53084cf0b7e24d416f85830dba1d9c40e81210b42045448181270e750ece49a85bf125222742eb8aa080632a942df8935096a2aa428880310ffe10440be813d0a1100c62df8935096a2aa436e87670b4601141f285bf0b061d9c36e85a313360884100820703fe143404189d3099e013c14b803107661eb427b85fb0542196c54f43b3876620721f2c3e5055112d609183e50b29049e36d81270be605dc04a85a889532a9c3eb441188221ffa21ec221005e0802208c54110222a7a045caa10d92022a206c8cd096505b60b688808813235439c440792c60df20e8cdc103a10d76466835c877323341dc44038142027425b41d18e1607421f7c095099e17ca1f2c4d312510ece2d08660820f24d42df8767020e01fa16fc09f013a0b7a1d6c2cb08850e864b983a0873334c40158d2e81df2a9c077899e8307060c0dc43859b7206ac12643558f120d520c6c05f00c606321bfcd07076e23f2083c1070a2d0df623f890a86ef0edc3a24371893e23346978d0706bb343c1abc3b70fd90ad615a837e868f2a845048799028a27140bb432d88fa3884714432780f60c9a17ec1d50365046e552845f02350bd66e086c085bf1d9c20842dd953a2a7c3578c25187634bc550849f1956341c13f42d986ae2c341ae42c79b860fba15cc89f09ed0ad62f1855085572a7c2a286fb06a90a3e1d98aa284a73aac4fe8eac849f1db423f8aa4847f09c40e28556842703440e68cac8413127c4a3850a83f332f43be41eb8356142a0e8c90b0ef207161798dd6834b112c0d241b5953e012411f41a585be093c15a40a7953a05dc0a2852b014e190c26f41998f121a44441418f88be0a2c505411783d606ca079c2f5057103ae55380bd07c103460fc88d710b61ecc23c40cd832a066406a40cb89b213344eb4091903606ac285408787720edc3f6405b953e30e4314870c80b332ac070403d99561452011ca9f045a00f2003c0cb0046001c5528253137a26cc4b880590b4205f41518013002e27dc04840598046021c0658007154a016455584cd0fbe1244200805b145a2a9c2c680d10192238c2718983130a1f04550814508a61d3425a405980b233cc13a8cbd0d3609f402d80d10192033469780cb000e373455282531c923aec7738aab137a26cc71084cb0aca18743aa8e89154e382c20085a71b721f7c19e8aa11956232424f81df187607344a38cfb0dd60ee4472880d0dda0e0468382db076e142c3f6881b1b82375c3bc83f51c5a38542c3855f1c521e44139839b031e0ddc450837f08360dec71e40cd92e2032c011800704a62aac4de89b30c7603340488aa4819b16840c2853f125a102c1cb40cb800e2a941298aa10196008c5518185019a016c06880c9030a2a8c25e8253012e115422e8407081610241be878f154e14fc38287eb0d522a74104893507320f841b88356819b14fc49640cb8b4220642568a9c810f06141d64059810e2a8c02d8059019203340678097154217f4334876501962aac266830703a5032e5538a61057e1b32043caab00b601640c2802304a6025c266822309fe13dc188892c80b32aac2ca83110b2a16840be8973000e2a9440e802304a6016c55589bd136625c402c80870c76088c18980910e0a170c55087351539021e4d989bd00b6094c00385a102fa165455584cd154a025c4b88aa3131a150c06582a080472aac0118aa7060e0aaa011caab0046132c0e940239556132c4d989bd1376016c12980070522016414b8aa5012e2aac150802312a60d1409484e5153a))))) (q (q (q (ReplayFast.packedGroup 6 0x266550848f0f8a21ac4aa400380061a44550400389ea07d455280030132001c50a8a9d1556132c0e9830709a624d42df856512aa03f654e8aa113d61da424789b502ee15fc18480fd09c1026654e8aab154a132c0e983070626134c0fa89350b7e13d43c48753153e1c5c2b2813f12aa1424165817d154227ac33c80070a22102c1d084bb02e204241af400389ea0f3c74d8e21155607d45528cf31846084c67d853501c61bac1298d0709660edc2b287d7099e343c13c83271d12382c1c08ebb1c92289c2138a7714fa000c53e8a77154a289c55584cf076e0f3c50a8e9b1c4237343c182fd0eae06fc0de8d2f08361fb420182d7047a02646dc89db140621b415781a68007097450a8e351c6e0dd415783350666000c11d86750799097604c84030a9e18e211ec3cf1d363884201809914ee0972001c0030a7a08f227cc5bf02510b7e6e68aa511ca203416f83030fd913d6554856489cb0edc4bf44dd8f2a05da26ace211c2a38a417b852103560d72032caa11956127c03244bf87ca3852203c5790d4502be7108dcd154a15c420380ae896f285431644b58cee185a254c163086d12567478573079e3aba1f9c2e907e50e1665e838482f72a8c111817a83eb1f5c55341b98b621e242c7862103ad05ee35481f501761c1c09f817b03710d766e68aa506ba093223dc3cf05fd036e54e8a9f0a8a16cc4ac8a9f153a036c4fc44478e120bdc1bd851f0a41084e29a821288771a2c37544298e62309220bc44708750e2e1f5838a882306ac159440786f61a82117c22f02ed0f9e65580d087671c9414943a588f606341d1428d903e0f3c146438b87ce09421aac15f044d0b5e4b18dc10822375c2b088d50ace104c1aa41c58e520b5c0e2423f84e208fc16bc2d70efd0a362b3838a8047008c554850105220a321d1c16d04950bc671482f111810e6e65580e081331564336856101310e2e0cb8eb30716092a1aac1970f220d54125438b88ea05b21aac74102d90d0e7478286864f37345528553130e1bb213dc27b0ad10c9613d8ea485ff0e6c2b4428787363a9213ece2f1c8509d6716855c84cb38b4721425b8cc6152212bc2750a91094e331827c8017002c13e41dd84ea09f20cbcee70a4d0636773853282db3b9c24a416991da0e8a0aec44b07490536232883080ab0d5454f405380aa014a093c5a31545046644e8118801313540044121818e144a08ac1cb0419042e2038402818f034412b409d8b6e12a2045c3810ab501365118aa48047008c55087650cd20d0c504803116661a4404584f50dee1b1404e835309e605c43ff85c5030a167c0468469009a04f417f409d954a254c192408d953e255c3e340238da22a840118461095d008e552802300621f644a9808d0e221c4c40e8a1509c9023604680c71876048461280231d362a9401887d912a6042c0188aab052e14047448cab03be023461280d10d0e048435780c71876095c0ee8e9b1d763b9c1e78db90d023924116809d082e2aaa04ecaa71c1611f46838d0f013a08a4697410b8bea32ac0858aa71c1600c423e8aab13be3b9c1e78e49024e0454744412781a21abc12b8d071a1e08b40ef868703ba3aec6dc8681013a34bc0af820c813b37346dc88e50dda0d5c6e084b50139031e0908023154a00c43ec8953018e1a6440185f509ba05a40b6803114fa17343b287d912a6223c0938a7702ba0534114826482db042c55340c780622a9453e85cd0242008c33487d912a61f5c553888f0a22171c45785a10bae12fc06385f509ca05a4093820d138224cc2cf87850c2224f20a6c7850c2205b449e40c78062171c2d08511052e048c06385968217011c55589df0536129424540c7889a19a43b287d914c2223c2e388af0fce26d42eb84bf1352031c0854121824200c45528a9f12a61f643898711103a1b3a090c031154a008c54f87d912a61f5c55385110b8e04840be88030bea277c55582a1084d04862eb80310cd222bc2d08677097d023601186690eca2a940188121153e094c12d808d0b420a1c55286c315560c1c011803115562a942df814d0e221c4c40e8197031a1ffa0a6c121153e16fc3b2814c850f2a9c530888f0b0624d428888af02ae1cec2eb84bf0ce6213c295886284b72a7c2df87110e26207439b82870ea617a431942538d32200c214418d87162a9428888a50a0e0c9a090c5bf154a19a43b28031155604845538a610b06144409488030ffe0afc1f7412195560c1c55584a5091501fe54e893500fd00c6018812102be08342348aa5040e22cc2ef875f153d00c654e859b154e160c5508935031a1b44552803114c22aac33487650242057c4f287ff057e1d540ca83ef0d6d065e34c8732806315945544023804600c2050c77704a608bc050412182422aac2138311062604ae3c38226824304843eb8aa6824312dc5548aab13ca04843ff817d0bf20a8409581970ea9048627c8c390d962a843688aa5096e2aa475d89e5096236e46e68a611556133c1e786691d12048418b8e9b0eca3b9c697805905262394376880d09fe05f421383071c92382c1c083b30bae05c42d1825b03aa04e446744ff9556109c150812b032e1d5227ccaab0242196c55580470542109a25bcaab099e0c8a25acdd711aa006c010893883d707ac40d420b8cea082a090caab0da22a9454e85bf0ece) (ReplayFast.packedGroup 6 0x1a1c375825b076e341c679863d12fe09e4199863909ce2aa41e78e891c4214742018381022e28542a2895915421a4451380450f12091c3f9817f0ea9045e1db8e211a62206c25f8e2904fa392423a40c7954a1472048c7d7153e024c0018aa11c16127c6118535153a18a461c839b0d0e1bac12d83b71a0e33cc31e897f04f2024431c84e7051611fc65e84cf15520f3c7448e211956143c13a890b0702109c3aa880705760c4c188849d0cda24b471a87af08ca115c19b81c1022d024e6118535153a2a7c3148c3907361a1c37584cf1a0e2a841778031003204e41108d310d8e106c335870311ca0604655813d028217cc063809306ae0b2c27387d71d362aa41e78e891c422a9c70584b11b72183c0e88dcd07021a0c4608e2904fa392423a42ef95422a7c3eb8215954e2a742d9893507ee2aa43ba88890b3a29842c1831509c62774377867505de1cb410a81cb09c219143cc42158cea2a7449a89dd0b660de43ba89d31552083448b82591346168410a83630bf60cc228ec28b0c1d146e3368474870b2a7449a8899070a02f228cc81f083d0aee26784f706260c44724870508ea0ebc74d424185760902039c26500e621da1d1c5610f220e8a28bc3cf1d15002e34d800a8a2b1a2c00543e787ce1a2a289c0590d150e8e40f82ff0745141e1dc835683b3008400d81d8821314ac08444479c16111a275cdcf1c4236e41db8d070fda230c71082f700e626fa053c06909d6029a239caa711de11ca12dcd07076e096a282c4eb10a513fe30f88ae89f32a9c530814705d513b6552895309d905ee111817a89eb16f41bc44e5858e041a20cca9d0b6626ba209c4130fd21062223c4e500ee111a25fcdcd097d13967058aa70e1225e4223cdcd088e2a92271ca9d02ae21a2270c42d164a123a1d1c41f031a0e8a26ac0bd12e912ce2058987081d076e550814503b605da13bc277154d11d63c882850ace065c23a824a83ff07fc54e44ab8772139224ac8c5154d09de3e0890904ed11d640f841f02d90476295811c889b3ad44c9418d9d66063220fceb3132509d66e1870a832f3aec0cb427184e209d220cc55704e90e061c082748827155c2ad43f587ea1ce2207c3f51c2d102e46a8e1686bb22b41ae401f88be007a187c279064d08ae4728155064d014e115805280d70c3c035437986f22a721f9caa7153a24d444785bf014621aa1f2caa10ed21b4c4f4886a81fb03f455343a5954e298444c8656854b1dd449a83a483230a942db8190846f2a9c55089eb0ed21a4411b83f287a30bf4123409d903a0272158c41f154e160c3b380d70daa1134502850d0a360ac211dc2fd04750e965538583046621fc1754385925e0de2158c2b109c5047629c811c86f3149430a43758de21bd41bc417b82f62a7a19ace2106d619b2199cc23153a2a7c61c86290a2900f654e8a9f0c5200f2192c4650011047631182e7023907fe2c181fe818f031c687431f8b661a2420742d7954e07a416b43098fb219d4185878a85af22c4270428d86d611c2143ccbd08f1097602287f2847f2564135423d9b9e285404342378dde1afa10cca9f12ae12aa0fac3af1549007e12c81468033006400f41f184221da4354401f803e16b4576841883cf159455441c582522a9a01ecc23187200f20dac219154504e6110813881772a8c05d868c83270c7c0f4412199e632ac09083b70fd905f6714801b118105ee05c81b4827f341c1db80650c71042631186f303e102be2a5837e8133373c0854065997a0192048cc230a9d016e611805b1539021e1e582af046d01ce67983030121000e611853519e6038c10980031a62055437588e5064e07d46e68aa519f62a7403980af08fa021c54f8c390c52341c1db8d0f0a9e1fb440d8963047e370c6eb8519038a0264516834d1c163a246e6853519e6038c10986eb11ca33ec68787ed12c605541938aa5047e153c40d8dc31bae14640e2855b1c2a11c413983cf0c6e3aec65583850ade0a0c17f8197049605b423a8eb3050e3a3c7248708813311f42ad8ebb1c9215943eb8e891c16158470a83d1013103f64388176810f3734611853519e6038c10986eb000634c44728cfb197a32ac23c8aa1093e021c4b18155064e2a9411f81f500e602bc23e837f07ca07142ad8ebb08fa2aac55185650fae133c7448e0b1c2a11c4139810901a614fc18980fc82130264724879081fb1c1408440af953a07d400180730aca3a247108c230a6a33cc07182131a62055437588e5064e2a8c5558dcd154a33ec65e8d07076e133c68787ed069e258c11f8e0b080609d472489350ac22a84655849f08f20dfc1f28dc308261e4475d82a701320c44189870501fa1fe46dc8109153e30e406d8629049a13542908e8f015e0c9424a857308f63ad41d24109812a05ea07ecaab099e2a8c3aa8315084e21e41888313153e1c1404a82230d5205fc0d940999d360a32039c5651551000e0fa800309ea2aac5528a9d00e61334516832303ce12442008795154227ac3b4869109f216fc49a829714ee29f437e886b028a27a433286451316001c2f280fd0cea102c4d5856c80e701cc3488aa080e713d45528003142a2aac0fa8a9d099e16fc4ce893512a6223c2768a270a2229dc53e8099142a2a740ea87830e9a275446e83e10afe15e40b885a103261fc436b860500e5)) (q (ReplayFast.packedGroup 6 0x2a8409c8aab05520c4418987050b86088c5528a9f0a8a0754020834b0eaa133c1068259066219e40c581b08083166c5508aab008205940b182a10551010609c8cbd00ae0a2c65581df039a127c7058e2104ee36e43408d311c920ebc1e3820d0f263a6c227804108ca2aa474483cf076606ac47285c30106085c13ec8f5011d015e2cd805684e33a240f54057954204e465e8aab05520c4c18887050b86088c61c86cb044a085c0ea8565155219a45538a611d12382c6e682771b721a046988e4907662394193880d154a2a7c2a2820d04b20cc44ac8e210a22223431686ab0402093c485827104fa10e4227804102ba23d43e0866d02ee07ac4e5805684fb2a9454f854512b20a5c1d8874b0f9e030213bc277154e15da13bcaa10aca12c2133c72b1555097e1b7845a804f2a7c0568027153d096e70581d10d06382c553866d04ca0bc41e54255928e141a0f4c1e9154107d614b87f903e9089e47b8dce842b10d40474201953e25644b441eb9d360f3c23a41e98a5e1eaa0e7c45f04da073a0e0c2af12220f2a0ddc1f90c79023e376808e8357251c61c80ad13a1065654f80ad13a106060fc8cbd154232ac24f8947117104e601187da823312b461c411588e20cb413e40fb815a17441408a9e818f32ac0ef84030fda104431e40918d560d6a000caab01f6024400080c70aca2aa2063ca9d15421dd40188aa7111e24d42c18a610f2a0f8433486fd0f4a0bac0a2867509861cf406382591426283c0f48a0704660452063ca9d154e24d4018888f14c21bf41458aa10f2a05142c182eb0cd21e9433a84c30e5a1a941f083a50eea031c1458a9d154e160c01884511306194427c40c78466031c32088db0231000607d809100022a9a048c031154a2a745538091052e0a444bb81630a11024601880fb154a2a8454e8aa7126a28543ec89530b061dd428280c7006213b45528aa1153a2a9c49a8a150fb2254c2c187750a0a045c04885651551031e0188aa7111e2a7449a86910396031c3548aa9032a298443589e10cea13442484091954228540188aa7111e2a7449a8a6110d6278437e867501221a5208bc031154e223c54e89350b0618d455483a514c21e541f0886b0cd2278437e814511be19d4261872d023216840b886410cb103ee54f8aa10aca0852053c1d5094d023e4d681d10a3501fe37681ab081900061118a9d126a2a843ba858300d2019c036852b014e028c20c807f0ba2201418680fb03960594047842f02de197400040ef86ea13c2039ce0b00e500c60188aaa819f1c2408b40c78896234205fc1d903d502ee54e893509e9027e20f844d0a2e19fa018c0310ac90276085890b0a0e203467984b11b71024e54e87690b7e24d429583c305a6027c04e4091953a24d440c85a10af2055c1ef898303b500f654e87690a5602fc1e185d6806300c455387d68063024436884cf007a024424080c706260b2c1f78093154a2aa41888787082e392428887d71c16308c29a803119e6038c35a81bb0c123a6c68383cf1d1238842cb8755122e0834655844f02fe0c6c23380d1017636e447a863d1a5e0b7c336822b07020e8a063c4cf09ed02ee0af890c8127133c36380bb02fe0c44249409181222a9c3eb40918272392461183e704261bac01e8aa11552024c0778d2f11ca14d43818267018e0e7c145847f0fae382c04a83b71a0e0f3c7448e2112aa1d540488dcf04c2033c0de818b19e618f43f6810b07021584032881b118e2304714827d0f220bfc0cb824b02da107c40f834303023a6a067cc2307ce084c375803d15422aa404980ef1a5e239429a8703012a0e7c13380c70272255404882611b9e392454e85bf051611fc3eb8e0b099e0edc68383cf1d12388417e80cf19e618f403287ed1036042c463838111821584714827d0f220bfc0cb824b02da107c40f83431d361c2416d82548303095438440919c92227c3488a9d0b7e0a2c3eb8e0b126a308c1098cbd15520f3c7448e210a22285465589eb08f20dc42738141085a0f2c04889ad09ae0b642b08e9b0592159c4c581970636092c6dc816d03a21e8420f414190ae21344944139899e13da077c267018e02542678223005606cc15483130e0a08040bf8754818f02542678aa3044606cc15483130e0a1aa40bf875481271f5c54e8935012a133c55280030a2220642c18a610eea19a4063869106a61ffc1c282bf02ae03bc04940c7812a133c55182230366062c3aa409385fa114a048c49504ee05da01ecc23153a2a7c61c839b0a6a024469787030d0e1bac47283b71a0e2a8c049803119e618f43f684e715520f3c7448e210da206ac55287d71c16100c1c080c718720e6c31e87ed04ca38a425f803d1035031e1398cab04be0dfc25f8e291c921e4417f82a7032e0eec1258db902da111c08b4093984614d454e8a9f0c5230e41cd86870dd6024469788e50e062a8c2d983b71a0e2aa41e78e891c4232f43c4805b1542127c14783710fae139c5538e0b012611fc0638dcf02160e040678cf306fe231c4608e2904fa09cc655835d0a420f8c17f81971c92092c17b816d022f0d0c20f40cf953a2a9c49a8379074a1712063ca9f153a144430f8545144a033c04e4093953a2a94001851110321712048c0911c161f5a048c091018e02440af84cf153e024c65582271d36308c29a8c390736) (q (ReplayFast.packedGroup 6 0xc5c6978cbd1956077c24f82b30876239437686910316025438080411d3604640f2837108f230942c18935074a0f840ab80ef00ad040661c81010e0204cc530866915461e2414580070ca204dc2ff8151134e26c41c785c482673a6c08c81e4824f15945544119879e3a245538a61154219a40138aa30eca008c2aa87130e2217342ca84d31c1636e418b8d2f197a32ac0ef849f056610ec47286ed0d220a2c23f847d02f6035c4ab8c2508f2020c0e8808b0ac2159c0cb824b02da107c40f879108e223043418dcf0a220464099881d07220b9c0ae838d00720ada01dc12703162a7c192828b0076112c4ff875508920fa424d825105c20b0c10f8988807716540c583cf004e2a8c0118aa106260c441838aa7153e382c6978cbd1956077c24f82b3087623946dc8c3b0202074404a8e49161a0c5c376847f1d12010474d803b1d363a241e78aa306a6382c6978cbd1956077c550849f056610ec4728c3b020207445538e490d2211f40a3808b12e215842e98567032e092c0b6841f103e1e4423888c109ca1a0c16e8a77047a373a01dce21070215842b38197049605b420f881f0f2201241328dcf1c52216401d82dd09c9049e2b28aa880832984334802715461d9401186910516001c3288137008217fc3598151024e269c4d887b083732a843488cab197a251c23c8c3b184a1f944f581b909b907ce34d8d071b7210ec31e822b05be07ca0c5c18b0aca2aa20c5c02715462a841178aa5142a1a442ca83530a2221645138b0d00ae150c1e8818b092107ce045866d03e5070e2b38283038500ee3348a6115461d942c183a5103217143ff803a847b29845518aa10d22160c15283a51032209c502832b0b8908be2ca8307154d082619a8048840b001c4ec41f38ac21e442b381c3903e065c0e141ef92a6223c1e441e595520f3c7448e211c1607441c085610ace065c125816d083e207c3c8866d047a01220e1c41f02da092a099c0271546162428885e7004e2a8c2c489570b9a008c1a9888f142a1f64288881d0a8a13fc1c68132836f1bb421d88e4828f3a6c55483cf1d12382c65e8d2f187604040e8808b0ac2159c0cb824b02da107c40f879108e22304272868305ba373c06b8a15028d02ae34e878c80af19a4551876514c205c43ff85c50af60afc17e40498d06388402b404183aa02540208027154601240558a1a8357231c23f88c0832b0f2c37f859283030814437417b95522a843b2869113d2138432240d7954e223c5308aa10cd21dd406b4159953e173435d41398c5608ba02bc25b00d2015a08cc9570a8a28543ec881d10cd030655289590a8a0af436787cf0d56030207bc93106b503c64708e2081832a9418c84b70181035e5538935085e21aa066c7eb01521c12013caab004e12941c14071955601c44e380170c3500d6024803481872a846558208808307cc0b7403b857e0bf2013caa1155600ec08c8041004e2a9c447802b051619a43b2869114c2133c154875506220c4c1a4834b068a1c141e3891702ba035c15282330c9a16943e083cd028a160448e80cc804f00ec23f804102321d943488aa71c160c5c71085651d1212c46dc8027142a373c2a980c2804f010401d8565154e12c46dc81191d12388423f87650d22382c18b80f702722aac02081190076289c26786690d222a9c53083530a22174c01381d503de088c10087c508a616743e085db078d009e01589d51192009c0788163041903de6e78553018503260bb81450bed030e14583cf08fe19a409c849f155632f41548311062632ac38281df122e0734119864d0d161bac1e589ad057619b4485880d081a251c4e38c3880ff0c4c496403b955601fc2668491154e0c541828aa5023219a4020876502721a44530883b0a7e289c1898705041a096422a845d00762a7c512817b0b9a1e242a289591192114415584250b4a1f040ac81e504d100ee41d8223053a0e5c14a86790076232407b407f954a046433480410eca2a9c530813906a614442e9807f09da1f6435d81710ffe088c27d80c9012e0afc0db8195036501fe08c8aa7154a144409c8a1500820d4c33487650d22298455584cf144e030c55281390082289c55584cf0aca2a9c2588db9142a04647448dcd0d22127c18b8e49197a088c0e481b313aa32ac46481df1876073428989470dd6103403f880d03021bbc0e1866712a106067108e0b154e1c7c17c817c81872a7c51280c30a8a200c40e83d10ffe06020cac4d90f15060606482be82fb26b44a681ea82f72a9454f80c3144a232414b842503de10e208cc56515510406683818106ad009e54f84cf02f60a84013406186260f6a01bc101006d015e7108e0b154e19b4132817d090900de01b82e500c101062bb8aa10272015c0208aa71c1609dc6dc8d311c9204640ca805705161e4c0b281630a110656554866914c20a9c7448aa90516065422f83f10952099a0cac47d0d0234c465581df039a1a2c37588e50dda0744045847f03d611c446086831b9e254c28886811a6232f45558cab03be073434586eb11ca1bb4683849f05520c441898705078e170c0ca81ab02ba0754111854501061f041da84b71872108c0e8862f184a022c13f829103d50a96553888f05490a9e18187ec8523139423841199a0e0462147c47103d50a060b683cf083d046608c818080af) (ReplayFast.packedGroup 6 0x2ae10c86de814317442e681f680ab17443ae81f6808b03040598045005a00c43aa849d0aca3a240138cf3116630e436580e3153e256402486eb0fae382c4ba8c251c42392402a875f073217442e188e502aa03dc10b82251b720a2c55083af041a32ac74d8457079e03bc13e4055900e1594744803111662a7c4ac80490156151465e8c39040e009c710802d1c92158c0fb8181044a0bb43dd85cd0516015453b8a7d0eb636e41e38e9b02f6028420e8aa107f61a046558097032a341c24f811f042903060b181650a1102ce55387d6808b00b4267810d008a133c1a74045954e011410380b3153e070c0ff8a9f0a8a1594267895312aa13dc188870503ee03041e48a2514fa173450a861f0a2216443ad86e5014a17c2086ca9d021a133c23b812912ee2a7c2e8816302ca1c141cf8223012a07243b7820f048a11aa086caa7069d02960528aa08167081c14a816302ca1422022c02719e6081c0ff869b0d6a0edc6838257005a02b4059839918720f1447281f9154e382c13c863d08fa01443f68db909ce0744145808b00ae206c27281151c9215942848e8902c60ebc0f5402d808a00b4001803103fe0fbc0bf8754805b011410380ad072e0a5401681650a11030654f8959143203742e881f6815707543c485c28093081c12e87da808b1f5c5538049008a02ac7058d3102be06d46dc87db18721b2c0118cf301c6057c54f8dcd1c922a7461180310c5224d4231847d08ee0d5410689dd02461bac11584670b2e3a2409088e5089e100c341808b03d61d5408a84990e9102ae5538a9f154a1d0c055805108ee07ec54e40ab8fb600c2022caa5153e1f5c553804906aa17340af820d04b202ac0248aa5153e256402282070fe502ae54e803108ee24d453e88030246120c3a8875914ee2a841e98407103a1684086404980060124266849108021f5c553834d040e2a7c552854512b2001c2888aa1136a0164055853f0e0a170c0fb81d50ba20372055caa500062a8402c8a9f028a02ac0ea81c30b8602cc0b182a281572a9450a8a9f0a8a25641da86e3096e1aac4e5839480b3285454f85450f1228640cc40498006009c1db8c3903f2144c67986eb0a2a2a7c55285450fae382c55389591b9a392450a80490c3e1e2450c81591a0e02ac710863d04d615944bf8db91d120c3c4068aa1142a12dc34887c5049e0f2c0be40498092058c0b28508809330e42898003004e33cc3758d3111ca08ac3eb8aa7154a144450a83b7040e2a7c2a28e0b12b2373472485c303ee075405985d101ba128c2848189154212dc06083311a0e22f412782970cf201640a18db912c61a0c0978e0b0c8223442c8844b1c420e040248270825f1f1409788c108260f2c744828e8007000400141ff82be10f436341e589de0b9c4f341c383aa1e2418e41bb8b3a05140bb86750865069620083e481770ee405d4191899a0b6a0c5c3fb021d05ee12c843682bb0a5c12c883310261fba0abcaa103e21b4a049c067012504960f3859d00622a744eb81250cf9051e02b863880b30edc6798d31095a239461c80590215050e69887db03761fb208bc45f086d0446375822a821f058c22140238046000202cc0590e8903f66dc847f0d02154a077c0e1197a127c12a40d782e21aac12140bb876e25fa04bccf30d96038c0fc86eb197a2a84655849f128e12aa011c02700462a8a049caa70062223c54e893503ce01e603b807901f9020e0f385110d2212d4049401d83ce00c454e84ef10d605dc215887513e9000654e87d7003a16fc041800115450076555801d1552159200ec7d7012e2a8c00083550fae025c551800100622a9c54e8583111e24d41f088f3003a2a9450a84ed0fb21b1c10880a3154216741748117129d025e01887d7154e2a742c18a61074a00745528a1509da1f643b383f30ffe0d4c333867513c2050c15f819109a2025c3ef85f30475020e54e85bf0b662a7c2da868c80671fc4065863e803b308c29a8cab01a21a1c54e8aa10eea2aac1458031028e2a8c6978b3314ee29f43eb8aa71c1611f42c18649126a223c0ff89d30da236e468386eb0e0627ec2868389197a239424f869108f21bb404181d10116007454e8aa10eea00c4228844b0466035c554401d803a2a843488031154e223c05d8a9d126a160c3ba8669074a29841f087ff0e76055c1ba82b0803b2aa474589ff034a115c23280ef003a18840ae401d95522a9c0188c23153a2a7c61d827f189e007408783670222044c0ba88ef077a122401940ef95560a2c4ff86511d3636e40188aa708fa382c54e84e5022a03bc2b787e3099e0904162415d953a1dd455389d30062223c05d89350b062a8c2aa86250c4e1ffc16b8473141e06620a8c07900ee00c454e83fd1289051e3eb80010da104ce7448aa91b9a100c33687910d0623047148709068611ec0cb82810495002622e80088233159401d811909622a82093c1150f22207c2b58197049605b4356841e8233133c553830706b10406447880e81df09cc0e140c388ca0e9a02bccbd018501062ea849680772aac0938565004e2a8c55080230b2a00ec53e8a770b9a1e241838aa71c9236e418b8d2f197a32ac0ef849f056610ec47286ed0d22062c0808595060e2a9c530802715462a843b28023007615543888a7d14ee17343c484d31c922c3418883131b72)))) (q (q (ReplayFast.packedGroup 6 0x1e2430f803902e2116434885e1067e1234198824700b2121c1c9858b13aa05fc0c3879f01d603a449a80d8822f2a8c01687050516045a0b6c07519e6132c0e98311062604ac65e869b0282001c1e784e91d120c1c55389550eaa382c2698e211c922a946e7847f08be0a2c0f084bb125a2a846558aa31a5e127c4d181df0f120acc38086eb045e0d7c1e588e501ea26b46dc8561101a242c336879105fe035420f83430e1238a446080a70d0505ae07a8db882c310040d1815282bb01d4679869b0dd611fc0058dcf0aa6025c13c415b901a33cc283837d0411054615084f6829307e43684145839e2a920a0c565155104fe13086ed11ee36e208ac115051a2a9a09ece490f3a0d8470540bf99e6102405f83f48103020433281ba826b2a9c4988a7d111e2a8455487c3141222543fb816f0cf6054c47683470cca1dac3b087c904be0ba2093c22b1541048e09d8e0a823f074404541198812104a00cc4cf003104361c087e9011500ae015812e82130c8c0664107808e041a068cdcd154a228425981150f220bfc06a841f01a20d0a083c65b0a1103c623084ae81a303443ce40db822a034408340d79d120d0c20f80d681a31f5c70540cd9d362aa474483cf02a1032e2a28789058100566dc8e21019633cc6e68aa5039a07cc0538e351c6e0dec20186830412243c1c082730d420052043c08700d20652065c075155503067068aa706d6022a053cd0706ed028e68381570a160edc31c409b80c200b2041c3b912fd00f64a3837e806718e40ab850a80532a8465581df039a127c65e8479077204fa011c001006100760d28490802b23040934013899e1d5421382a102b604f40c184c480032a84000801303ce144454e8023125e1a3c50a86770f02000c49a888f0fb2005442083b50dce05ac0a4801d06ca192a00ec093003a2a9a011c013000628540008023153a24d444781e70a5a050441a80290396005429586f30da61f1426f877b0ee605ac54080c108de2a1a014c01300062a7449a852d106a00040f38511111e00a454e893503ce042454f81f1014e047c051402989de01e4267864a802b2a7449a888f03ce13bc03c84cf0c95004e50a800100462a8c54e893503ce14440af8029063e00b42968013002a06140a2835513c6207432080db0cee029c36b402992a62a740118aa302be0c7c49a888f026a183a000c1e713c219940118aa3153a24d4014800102be0c7c296812309060514210400180060a2c0f386ef00d22a7449a8511111e0004497868f0bb20432000ce0b004634c40008cf3041e308c10986eb11ca0554001828b197a079c4f086750cca1bbc2618a1502ae2a7449a8511111e39243ec820b08fa1f2c0a08db90e3a32ac0e5864108f21e4c1d7857907720d5c7448e9b0f160f84078808e805319d450a81e713c21f64184830b0409008e54e8935111e079c0f785bf0046000c50a8141106a1f5c0498aa101061a4421684ee80472a7449a81ef052e008c1d5809b02c20a8a011c7d711ee36e410a800118462a7449a86d1004615341db8d0719e632ac068863d12fe1bb455085bf14ee29f43b4811903ce144401e816d1d3607bc14b85011d121f6423e809302ba34bc0af87f3028a00b411080cd0fe2032c0198679035e05fc014841482db23dc6dc8a9d126a1b440178d2f0002308c01188e5042a0cf43768d071d3607bc14b85011d1233cc23e8cab01a218f43eb815d9b9a0edc3f686831846008c724820b1c16024c16f808b0ac2159c06a841f103e1e4408a88c1099e006435041518ace146406a40cf85fe38a406780d482330f4c0f3403d954200f40f340d782da063206ac16d032d03360ae8aa8807700ec08c40a793d6029a064c0c91541030e0668aa280f3019c03c406383122aa202fc231018501760d584be807328541c7867900be018c02e869d0f121724052854112b2286440180d702a200e451384cf0362275424882b9030e03a40bf8975071a0352052c23b014a200c0cc8233155508ee55485648467200c18a80459546018402240a58aca017c031805d0a821a743c482c112b2200c53e857d062a255405283c8817733cc05d422f82aa0982115ccab01dd05b60b6824a807700ec0004215841e308c29a8252841f00046798c230a6a038a105c3cf03cd07ae553893513d60ab20dcccbd154e32ac0dc84790c8a309449a83e481130c04044841a804714d414986b50426038c0118cf283931e242d782fc838b01dc040820a83370dfc2724119954a11fc6e78db9076e1fb434188c119e60dfc27587e308fa066a012c025080903ce55082cd0fee148c5048529016321ec174403f838e0e7c04a84cf007e098c17182d906da0dcc1fc40278896009a030c0b100c101d608c800080df0e1c07940278942009c03780750262244a0ccca9d08ee00c20c4c007134505f65508547078105be55388ef086101be10383e907d60924037816e82f732f40ef82b30a0e03bc23c8429187503d620084a50b4e03d43fb4157893e2a820a2c15f12e225cc1068aab08d22a94016800d00260614497861b103a07120a1c185103904be058802c8253072c34881f6823f15e4320410d80f22a9c55083e111de0ba40ed898b003e260c4c083de802f2aac008801705420aa2060ca9d0c4613f443240a78da608440ab80a703f902ce3e686771039) (q (ReplayFast.packedGroup 6 0x50401584cf0302012e0b1816502a1010600a8465098e0894705807519e6012c34d86eb1c9201642b28e8900ce15840668791002a388469788e500e6021403a8cf300961a6c3758d2f11ca021c03a8cf300961a6c65581df039a1bac69788e500aa30ec0538040810b19b471a8e3706f6243c042807519e6049c02f8c38810b08246dc80850079021e093810a80e70bcc01e406d838e00c2034c06909321d52034c30100d234bc01ec07519e6012c65e869b1956077c0e686eb11ca382c02a869114fa29dc72480590aca3a240338561019a1e4424f8e21014e01b46e78a15010e19b4485804104ea30ec01e406d80ea33cc0258cab03be07340538d07197a1a6c37588e51c1601543488e4900b2159474480670ac203343c88e210282042c03982090cda251c23c8db91c6a38dc61d8c251412243c484870103b501a6034816302ca1422034c05900aa00c47058e490aca3a240338561019a1e4400a8e21078e032433688b3009632ac0ef81cd00ea32f424f8cf3153e30e404b894700820ee4051405580ea33cc025869b0dd6392402c85651d12019c2b080cd0f2200540a083cf1d3600c47108aa31a62081c0aa88e50fae382c034869303961a3c3f580550b8602f454f8c39024e1d541e38499044a023c10b80c880d3382c036875500960054018847f00d21c042568a9e80d3050402c80750aca1f0c504840102a619941ee8e0b19e6012c34d8cab0dd634c44728e491d12019c2b080cd0f22127c71083cb0cda01a44928923017a05ec24b809880d3050450487c300ea159420083dd1262382c679804b197a1a6c65581df039a1bac69888e5093e03d42c2835f12e201a408b8091153d01a66e7810b013a049c23c8c3b184a15e4034406d9b7201d4679804b0d361bac69888e51c9201642b28e8900ce15840668791093e01b408b8c38811f3924336808f021636e407b8dce81931ebc1fd406d995632f46798127128e07440cd811480d310040a08a090b96168405e80f506bd0106348810b03a2373c6dc8179008208fa033c0cf00da34bc3eb8e0b154e1d443488015051601d4679804b197a1a6c0058e21028232ac0ef81cd0dd6019c68383b70c7a01dc0348279079626b413086ed09ce36e401980290ff201044a38c25187605e426a406d819e005403a8cf300961a6c710806d019e012c06481cd1956077a064cc3b0d2229f453b807519e6012c34d8e210dd6055447280c9142a032c24780a70dfe1f5c27380e8819301d4679869b0dd623940aa80151c42373c13080ea80db07e4375815511ca03646e7826101d501a63a88691002a05043778239131627a2033c06900ce01b406440d980ea33cc025869b0dd623940aa869114fa29dc7108a150fae036405384e681b32a9c70580871359033e00a807519e6012c34d8e211a62036437588e50222046c02580311c42050408b8a9f111a033c3eb8db9154e1fe42e580bd0089046e6e780eb80ea33cc05387d712c6382c0754117895a00c2088cd3100ea33cc34d86eb11ca055405384e681d70df41c040e99c1626b206cc1cd1956077a067c07519e6002c698833d0d36341c35a87d7095a01dc7058c390dda07e41c080a703a101de03a83b719e625fc31e81cd1956077a025c6d1002b01640188e21028201d46798e49154a373450a85651d122a841db87d7099e026c5538e0b154634bc5138d0704ae005400c85f3037a106c0618a9f187201dc2a287890d9636e40e280e3067a1c7c35a8553135a23942b0880d0cde033200ac0cf00ea0edc6798d0704ae1a6c35a81410062026c69788e5061e2a945518a2715421a4453e8a77166601643eb8e0b154e133c2b28e89142a0f3c74d8e211c9207543c4875313aa30ec1d086cb03f200540538497080609ac086804b0ac2013c066842d0f22070433640cf80ea00c41db8cf31a0e095c34d86b50282026c69788e5061e2a945518aa10d2229f453b80590fae382c55385651d1228546e68e211c92021c4d68561019a1e44336810b014e073465581de8187011c116801280ef2a942678a9f12b205ca02ccaa10062016454f80a91876132c24f81d30622030c3488077073e052436880cf099601d40e98307154e00c402c8a9f0622030c03b86d1197a050409b845f1c16134c00383cf093e33cc61d86cb01c6094c0548e211c92285407584e90eaa255474489a306be0f2c14580f5125a32ac04b8db91a5e251c07781e309ce07444d6866d0ac21e4417f80d70e1238a41bf84e4819f373c08d815d107e15944aa8755019e1bcc160804f0e7d033e0a08007026e132c03a81d3060e2a9c4d18e89197a117c705831109a60f3c7108cf31c920d7c1e580f5135a36e42b0847f051624b465580971a5e251c077815b0d061e4446080ce80ef132c02c8a9f0062074c18880c3154a28540548141000e134c183812b01d62a9c274875512aa26d406c816b00ea132c27481d3060e2a9c0a0800712aa26d4744803100b22a7c054802d1a5e33cc61d86cb01c60c44061812b03f21bac4728111154a382c7108e4901b201dc1e589ad0ac203a2075c6910f8a24fc3c040e9954a01d46798e49014e064417c813281b31a440bb84530102072202cc141000e132c0e98307154e25543aa84e906220c4c269812b02da2a844da81170a8a256455381410a2228545998a7714fa) (ReplayFast.packedGroup 6 0x29a029c1cd014d013e611804f0a062a941b886d1050d0146705801512ae01d467980511846013c0148aa50da1014603a802b1872019a024c01508fa0dac553404380ea33cc0288075076e341c021801512ae33cc024869b016a01dc55040519a5e239434d86b4803b2a9c49a8aa10d2200540a084cd026e0072021c20f184601d46798d070d6a0edc4bf85030c7901061078aa11846140c03a86eb11ca34bc655849f017611e465e84690516184a00fc01512ae01d4028805d003e30e4033403f8452010c01a80a90eaa1264145801501a614fc029845f05460ce4382810f0436040a00fc05100ba08a4034801f001a36e401f808b0082010a01fc1c3116605940b184ad195608a400a888f001a050403a8cf30052309449a847713ba1d64203806d154a009c01f801a80db2a84446881c80d3003c028402b80d600aa033ccab01c233cc68383b7009218f40a3405d9a5e014403a8cf3154232ac0ef80a701c2073461c810680b3038461c8106801f2a9c03d8307001d014603a804f154a1b446118cf30051013e611801512ae01d467987d907620edc683804f0a0618f431c8029028200540008aa700ea341c6798cab066601ac016860e809f01d46798d2f0a06029a00fc01f002a01d46798011014e013c61c80e5154232ac0ef80c30399013e65580e0803f005403a8cf30022029c6118502802334c40178d2e801f00545538329094a0d0420a400d80b22a8c00f800d02ca004400783ec801b007c007814100b22a8c006802d05122a740b2805112e61e4c027405180ba0052027caa10a6205045048059002a197c1d4832f00d2174419d401f80b22a8c0288067003e01b40af80030516013c0288059154601b40af80030516058c0e5801f00ce05045508a090cee197c0f4806f0126186a037c015028205dc2ce87d1043a041431a89d8809f2a7400a814109e624bc02c8aa302c6072c550853112762824231861b154e024c3e180170e0a061416683bf01e6040429185c1105e10041b481770b3a013c0a782cf05aa1c82036c01f00ce01640288aa1153a14c40a08a09002a01b4347865f03d20cbc3a381f1067607f454f85d103aa18dc0348219051604140a58635024901b6028801500bb118c54e814109e624bc2cd805c80d32a84298832f043a08440f881fd153e07544ab80aa803f019c0288015028213cc5508a9d0a62282443d83a90d26072c49783ff154a007c106406780a2166c0a0801508c62a742798973125e0176553814112aa1fdc2d388d90af2203a028c1410fae2a9c3e18931002a223c02886bd12a901463eb80671956016455180ad18722a9c4988015111e03ec3a18cbd128e038455081111c1601d404b8d3119e603bc0288dcf021604340a0812f05160f3c01e815700ea33cc72481ed03ea1e4c1bf8e9b1d12017408a847480cf01645518aa10282282410387d7154e1f0c0338931002a223c0fd81f7063a04a40ea84ad03522a7c38080690fee19ec04082e880d3058c15085ea80cf050403a819f08da058202cc0590fae2a9a02cc7d715421a440a08a09126200544478b3300ce24a440b887b101629f453b889500b21bd437986f10326068427780ed07c101664988015111e2ccc03389291542159434881350802205c0a08a090daa12e43b480df153a016438c40678aca01d46798cab03be038c00a88f7154a1b4465e86eb04a6382c4ab8a9f1876025c4a38279027e019c00a88f7154a255c54f828b0ca20a7c0a2406780ce32f4550849f1956077c159807519e60ee4051406780620196086801a80bf32ac4a38aa1093e01d4679811506fe017200dce491d12006a02cc14115422824348801514fa22543e18931111e01f435e863107c22974476837502fa1d843e4836f141e069c22d88230161015625686d100be392402a8e8900b2127c03a8cf307720054051803080b3043400dc561019a006c3c84055851601d40e38141094204c4222829900de0e2c0ce404b9a5e32ac61d80e100ea33cc053403f815214fc4e3402b938e00440384021920215ac04f80d48037005400d81df197a005401880211b7200fa010c02100ea33cc6e680411a5e029c0e68aa080432034485847f0096010c697401b822a01540158aa51b9a000c47b81c71b72133c04a86831182008400d83d9043e08c418088068057015408a801500ea33cc23f88c100b234bc0158055022a11fc46080591a5e11fc4608065126a0054447814100ea1f5c03c828b19e623dc6dc89550fbe13940dc8795015d01966e786831b721f5c00a888f0282255411b402b984a341c1db802b00ca206a015c2c70056231a02cc01500b202a41548311138d01660008dcf0d0636e401f405583be32f403a8cf302ae0acc02c8055002a223c0a089350fae133c04a822300f206cc55089eb010221ac4aa4059984a11e41dc80a280ab077c697807519e6029c0e68aa0809701d4679847f03b2341c06340438282000c054802c808311fc485880d1b9e008c01a88b3099e058c0a8403f802a166c3ef8955026900c60e8810b0057089c6dc4015954200ac0ea8015006205043eb84cf029a2a9c01e86910f121d340e48a9f131206fc0de804302ea1d5415c8005007e03d41a3403d899e2a8c02585c2805700ac3eb8aa680571f5c00a802b1a5e11fc01e402b80da010403480550062))) (q (ReplayFast.packedGroup 6 0x1b2c07182531b7200040fc86eb0a9a32f4011805b1b9e0edc3eb855300ea33cc0028c390d96038c37581570106003a004c00d00060a2c23f807519e6001461c86cb01c6094c6dc86eb0a9a2a8c69888e50dda00245518003051601840058aa3040e001454f80a102c60594284400b8016117c29f892c801700f40ea8015111e001454f8141001615143388a150fb2011404688e90165002e00a847d001a36e403a8cf3000a30e436580e30dd634c447282530a9a1bb43eb8e0b000611fc6e780108013005c004845f00fe034a004c7d7001d000e000814100060024002800102b20052004c09b15450006368801508fa01d4679800518721b2c0718a9f003e00346dc81411c922a946e680010a8a1a0c34084cf00321ad404d87db0fae34bc3c48a191c16239435088c10dda047c01881150f220a140788108800b0054002800900160004023822d012a004a005c005002a0b441a8834909ed00263eb8aa6800b007400d8009187601d4679800b001a36e434d80050dd61534001828b08fe007c00a8e4900421bb43eb8aa71c1611f401181d1023e373c34188c1022a1e4414287930199008603a8096803b006c002800305160eba00dc0050006006c22f8a9d04da1f5c5538023004a005426580c50fae142400e81631545006e010800d1b720054002807519e632f4005869b1846084c375854d1a5e06dc4728e9b001230ec00f8e49154232ac24f847907721f5c5538e0b08fa008c0e8811f1b9e006a010c009187601d4679800b001a36e434d80050dd61534001847f02c6059404b86ed001e129414d848a801f00545538e0b08fa008c6e78010801300243eb8aa680131f5c00280931c1601d4679800b001a36e434d86eb0a9a000c23f80231b9e154c00a8a9d08fa0a2c00f81411542010408f8009031e04dc031800f0289004600f800d1b72047c004400f823a0792004ce49003e00346dc86831182074408a8791050a15940664005895a003c5508a77000a00243c48691004204dc380828b0aea0e7c008823505821bc437a8141000e268c145801514fa17343c4895712560e744fa836f14ce06b41af839f01ce03e41904011802a0504003813713460ba4145888f0b9a1e244ab813b073e25541f0823507260d7a002c00d00122a84010847f1b72007c0088d2f00ea33cc34d8cab0dd6239417a86810dda00142a28dcf0d0610240134005801a0024550802108fe36e400f80111a5e01d4679869b19561bac47282f50d021bb4348878905821bdc01b8029002a29f453b87890d220b0437881690dea1bbc44785cd12ae05044468a150fb2144401c809502e2133c2c8824703ae23ac1eb8a67000a04e2014cdcf0d061024013c7d70aca382c03240218f121a44380801514fa223c2e68957154a151444684b7142a1f64065804d05d2136c2c88a7703ae23ac0b3889280232a840048789002a05040108cab001a36e4340801f02820a2c01a802b1166382c0b1802700220744376806480432a94016896d111a050a008c07519e61a6c3758d0700ed00266558009002a34bc008803f00120084705801f001a36e403a8cf3197a1a6c61d81f90dd6055c4a380bb03a21a043768aa71a6215940324021805634ba004c00f197a30ec0048c25005e2a84655849f00ea0bec0068db9003e0b1c679869b0dd6239417a83f50d021bb401480210d5e39241db80db0f220a14683803300ea0edc0a083cf093e30ec357800d1b7233cc7248d07049a0d3474482ff01ae048c3ce4033849a103a010c00d1b72007c163849f0d5e01d46798e491d36341c1db80db049a1e4414284b30042033409e402f801a32f40048db9003e01d4679869b0dd6239417a8aa508fe373c34184090d021bb4014801f001a36e46e78683154a11fc03a8e49154232ac24f82fb0fc6102c08a8791050a00bc3eb8e0a805f007c0068db91b9e1a0c552847f0816050472482b500423a6c1e7827b01aa107c1a185751d1100a620980c08037017c3c8828500760082004c0a9187632f403a8cf30d3607e437588e51956251c550802902820024056802d007e00346dc86810dda00ac07f8aa71c160152004ccab001a36e400f82f50d021bb403a8cf31546002423f801b02762a8c00a8aa7111e007200dc37f058e1f5c5538e0b0232159400d4009954601d40a08cab001a36e400f86810dda071c00a8cf31c923734341802f02762a9c705847d111e074408f81eb097a0dfc0c884cd069a036c7448791050a03440048088805f007c0068db91b9a1a0c03a82f51a0e02fc3eb8aa71c1615940324029893e2a8200fcaa1003e012c0218049184601d455384a5003e30ec54f8015028233cc6558029002200bc05c80b701de0484325848b005a057c0da8c51189e1324260829b051611a4089818a8053010c0248c230a0632ac54e8aa7003e30ec54f8015028201d46798d0700520edc111806b03fe194c31e803302be00b4101826f08d21a146288c4f110a044c21f83d5025a26441d64049954e007c0158a9e8087007c61d807519e6341c1db8043003e30ec00a807512a6019c0004043954a32ac070863d0c721b4402b401f801a36e40218049009e0144376801e80a300346dc807519e61a0410781dd0dd61532027caa1195601440278aa100a234bc65581df00ea33cc02980511a5e32ac03a8cf300b2) (q (ReplayFast.packedGroup 2 0x400a8957069a034c3ef895508820d145508451046a1c0406e835e80170014004800d000611fc03a8cf318721b2c071800103f21bac00a847d00160edc3eb8e0b001e373c07e801112fe341c31e400f800a2a7c2e68789002a05042a282010a22187c052808d02e1002e002800d000611fc03a8cf31872) (ReplayFast.packedGroup 0 0x2aac00087d7154d00060a0800b000e001454f800308be00242e687890516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040480080000000040800000000000040008040480200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040480080000000040800000000000040008040480200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040480080000000040800000000000040008040480200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 87, 90, 98, 107, 122, 175, 182, 219, 231, 234, 242, 251] 0x8040480080000000040800000000000040008040480200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
