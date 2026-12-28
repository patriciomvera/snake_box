import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14c69128a)) (leaf 0x1622b45282d)) (.fork (leaf 0x1a61cc2a853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18ff1862e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee19c31827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1181df)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x165ec4586)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x159eac556)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635469893)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15269d28e)) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14f86e)) (leaf 0x1ea2d452895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a859)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba296)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea15429815) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e879) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x63e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1696cb29a)) (leaf 0x1722d452895)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x15deb4294)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x153876)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda1a432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(finish h)⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1566a5290)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1726dd2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa25449815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c868)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be3646b897)) (.fork (leaf 0x19e27c4780f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x15687c)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 55 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d69328a)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba15429845) (leaf 0x85))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1686c929a)) (leaf 0x17a2d459835)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14a8e4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1111e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1546a128e)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234466891)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x161ebc296)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x184f022aa)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x15069928c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7506a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1422744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16b6cf29c)) (leaf 0x1722d44a835)) (.fork (leaf 0xc217c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23646a899)) (.fork (leaf 0x12e25449883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1121a1) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb6294)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e6f52a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e85d)) (.fork (leaf 0x110197) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(filled h 52 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x149862)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x151872)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2582)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021f43d83d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14ce9228a)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0x116201))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b5)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d8ea)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15aeae292)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xee15c29817) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(bitC h 63 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15369f28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234466891)) (.fork (leaf 0x112a23) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c63867)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16eed629e)) (leaf 0x1ea2d452835)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1616bb296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15587a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 54 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea1642a815) (leaf 0x6704e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043c861) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14e86c)) (leaf 0x1722d452835)) (.fork (leaf 0xc217c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1121ed)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17d6f32a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1576a7290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1646c1580)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4b857)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1887092ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1a433827) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x110a1f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14685c)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xaa14c22815) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bd)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x168eca29a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15d6b3294)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1488e0)) (leaf 0x1de2bc5582f)) (.fork (leaf 0xbe1642b853) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf61b435863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x150870)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da334658c5)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd296)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x109147) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14785e)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104131) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744d81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16c6d129c)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14b866)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x15e2444788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xea1b434865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1596ab292)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635469853)) (.fork (leaf 0x19623c45883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d81f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1766e55c8)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac32863) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3584)) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x11218f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1141df)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43685d) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 56 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14c691520)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615c29843) (leaf 0x4004047f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3d877) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b3)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14d86a)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15a6ad292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d432835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(low h 128 [127, 126, 124, 120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152e9e28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14f8ee)) (leaf 0x16a2944a835)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x160eba572)) (leaf 0x1e22c456831)) (.fork (leaf 0xc21642b855) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x1111b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 50 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f69728c)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c66851)) (.fork (leaf 0x2022043c871) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1696cb594)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10815d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15deb4566)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae15c23817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e636c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1538f6)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x156ea6290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb215c23817) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x172ede2a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a452825) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c8e8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14d693524)) (leaf 0x1da2f45682d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1686c9590)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15ceb2294)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e635c698c3)) (.fork (leaf 0x13a2344580d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x179eec2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 57 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148860)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234466851)) (.fork (leaf 0x15224444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1706d929e)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x161ebc576)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10e1c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x184f02602)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6785f)) (.fork (leaf 0x1722844c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 60 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150e9a28c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xea1742a815) (leaf 0x79072))) (.fork (.fork (leaf 0x102131) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e89b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x16bed029c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23646a859)) (.fork (leaf 0x13625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1151a1) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15eeb656a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235462895)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x117197) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469893)) (.fork (leaf 0x15623c45883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1171bf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1656c3298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10d18f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10116f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1101df)) (.fork (leaf 0x1762744d893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021f43a85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45582d) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ce92522)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023846f8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x167ec829a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d232463889)) (.fork (leaf 0x1021c428831) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15b6af292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c29817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2844f88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 52 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c234466851)) (.fork (leaf 0x116a2b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16f6d729e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842e859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1111d9)) (.fork (leaf 0x13a2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1616bb574)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1558fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 10 (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14fe9828c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xba15422815) (leaf 0x6a054))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c32829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc217c2b81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b235c4c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1111d3)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17def42a6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd219431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x10d197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x157ea8290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x164ec2298)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c698c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f89d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x188f0a2ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45582d) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1468dc)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f879) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x168eca592)) (leaf 0x17a2e45a835)) (.fork (leaf 0xfa1742681d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15d6b3564)) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17aeee2a4)) (leaf 0x1722dc54839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x155ea4290)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee17c2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1508f0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1626bd578)) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e27c4780f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x185703604)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1478de)) (leaf 0x17e2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x107131) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21c434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x16ced229c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1606b9296)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x180efa2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xda1a432825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e434839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x159eac292)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431843) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10f195) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3446688d)) (.fork (leaf 0xea1942a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x165ec4298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x11318f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x116a2b)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f42e83d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x48e37986a4823f048c08f880c832315f40c8431d862e306218dc425190e109a18bcc130ade0a0a188d0710a3241ca187d0c70b824322089d0db032a4372088c11102262032186c887110a058a184c27d173d0bee52682fa860f220443f816285ff1bf439742fd84720b6217dca4b02c507ae0f58c1285f322e466e88b085d3220413e42df8e5e331439642cd92220a2a165c4e9190e13aa160c90105290a4e5a78292857b294444086fd0d490aee43d8bc5115d0ae65278162855f0f4460a429f90f6306a14ec30b05c50a662ce8c1a852b2b2c381872e852712bc29e429187120e140b0426d871a09b2147c17f10e61ebc3d5428d976a2e82145c22105c50a16234846502cd0a0e0f28c1285032f845d98b4d17f109fe60d8ba719ea2e8a13ecb0f1622058a136c38b02c109a609f814102cd09861eb83dd02cd097e880911083ab0754791425b83aa3c8212cc1d51e3d095e0ea8f1c8333066471b4255833238d2127c1991c6509360cc8e3084970664717419d833a38a2124c19d1c4d091e0ce8e24848b06747114243833a38820cfc19f1c11089e0cf8e06843f067c702421b833e380a10cc19f1c0108560058df88427073c6d14211839e3682107c1cf1b3d08360e78d9c841706946be41bb837635b2104c1bb1ad506f60de8d5e83a306f46ae41a19a9e07440d08d40840f074469e420198121af20f0cc0d0ced013e603804e83bf02f40eec49d0261076e60a856506ce0f220eccf3b1e7a075e1b48c1483ab3c5c0008f18839722f445f88c1118605a45128a29184d06a60f18c12831b302c3e4818c834f019c60a409d82fa28e45298c17013a02520d1cd751aee02ae35d80ab182d067e6fe817f1bfd067670e87c91c3d066e7058c671c19066671581891c59046e6f48de718be36f2073c11b1ba5002e0058de31ba6049400581cd039e378c0738d931b4636d400581cf034a378c0738de51b92372c6de8db11b4207546c741259b4e31746d440e79ba636146288d868017075c07381cf1b4a07346cb81cb1b0606ec6b98125033606740cf81a30332002c887910d1a05002e0058d108333066468f41a3834e34a20cfc1a31a6d06760cf8d468337066c6ab412583523592073c1cf039a06940dd81bd1b7236ec6d38da91b46364c6ca8d851afe35b46af81250342067469f8d411a7634bc0738d2c824b353c6a4812483af073c0e681a51b9a373c6de81d31b6a368c6ca81d59afa35d46248d7683a736f46d38c591b5107460e88d2b02d634b20e8c19d1a5d073e6cc81831b3507360d281cb1b0106960e681cf034a06840ce8d511aa6352c69f8d411a7634bc06b8d2c839f06f46b041cd837635ba0e5c1cb037a06a46b141cb837635c20decd590006356a0ddcd6702fa35a20d4c19b034a35520cdc19f033635120cfc1a3033e34d20d1c1a70346349a0d3c1a7035244348858d008353002c68741a7833234720d2c19b0342350a0cdc19f033634ca0cfc1a3033e34920d1c1a3034a442c8848cfe834b002c68641a38332346a0d0c19b033a34c20cdc19f0336348a0cfc19f034244248838cfc8343002c685419f833234620cec19b1a4206740cf9105220633e20cfc00b1a0d06760cc8d148337066c0ce9107220a33ea0cec00b1a11066e68b81999816344a005cc071a0900260048cab0015065e0048ca9001506560048ca70015064e0048ca50015062e0048c9b0015001e0048c81001500160028c37000d06260028c35000d060e0028c33000d000e0028c31000d00060008c2f000505fe0008c2d000505f60008c2b000505ae0008c29000505a66068c091845059e6058c071841058e6048c0d183d05866038c0b1839057e5fe800a82bb2fec005415b96e6002a0accb710015055e583800a829b2c14005412f9312001a096c953000504ae4a580028253251c0014127927e002a091c7db000d04863ec8006823f1f5c003411d8faa001a08bc7d3000d044e3e6800682231f2c003410d8f4e000a084c7a300050416375800682071b9c00340ff8dca001a07ec6df000d03ee349800681f31a4400340f58d1e001a079c689000d03c6342800681d718ec00140e78c6e000a06bc63500050356003862b0009034e003862900090346001861f0001033e001861d00010336001861b0001032e00186190001032600486170015031e2ff8008818b17f400440c38bf60022060c5f9001102de2fb8008816312ac00440ad89520022054c381000902661bf800481270dec002409186ee0012047c371000902361b7800481170cf4000408986720002043c3290011021619080088107069c0024081834a001203fc1a3000901f60d0800480f7067c0024079833a001203bc19b000901d60cc800480e7065c0024071832a0012037c163000101b60b0800080d30574000405d81ae001202ac0d5000901460698004809b0344002404b819e0012022c0cd000900fe06480048077031c0024039818a001201bc085000100d60408004806301fc002402f80fa0012016c07b000900ae03c8004805300b4000402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x84c1d490f68427084c87f425b84be096c1d490f484b7084c87e4193832642ac1d5909e8327064c85b425984b242a41d5909c84b3064c85a425784ae0eb48144257831640da127c24f075a409a127c18b20690766127825703b23d1a12bc3b11ea9093e1d78f62849b093412781d91e89093e1d88f52849b0ebc7b04247848e09340ec8f42849b0ec47a84247875e3d7a122c245048e07647a0424787623d3a122c3af1eb907560ea8245076e3c1a122c3b31e29086e12d821b076e3c1210dc3b31e25083612c820d076e3c0a106c3b31e21082612b8209076e3c02104c3b31e1d081e103824f01c2384c12342079c7238fa0e8c1d1049a091410d8e1083a338e471e41a3841a0e7c0d1820903a2081c1da41cfa142082c85141858b5e170c2df81ce82cb05fc0c28164887b0bac0bb8276887305f435486a4870b05f435886a4800300041c2443782fe12d40b681648667306c2d68332886b05fc0c38164824705f409142cd92020b3215ec17d057910ce189893888631174646845e873703a40be80b907f208ac1cd442f88c2313c22d442d956a332455e41c38122026427441c19822070463181c281b3060c06c442b8b42306a210c421182d10a60008958832b06545ef4427832e180219fc001067d109605f8c0d0da9108e0bf8164883f107c60b441d8846305a20dc425182d10662148c16812b05f404a441782d600ca0f3c1e718250e0e0028382838f071c608441583823042209c1c3182107160e28c10882314fc60c440f8a723062206c53d1831102e29d8c18865b05fc3d54007800e0cb21e5c3cb182910264068c10880f20546084405901e3042201c19717f10f4e1e98c1487930f2460a44019746306a1ffcba718350ff65cf8c1a87872ea460d421f974a306a107cba1183506f62cd8c1a824b05f4352400980121832070c21f01c237c408d8de71bd237cc3bd8dd31bae37040de8da701de36a2070c3c3041e374c09283c301c206f46e18dab041a0e7c0d1820903a20ed41038d39187634ea092cdbd1b8204940de40e19b4e03846d441bf837e30421f7c391072605821f6cc1b178a21ec1bf43e9982606140d441218caa04821efcab319d62ae21e8c4bb02c10f3e00485eb0c190f3660a83c9079a0d6c1e3c03102cd0ed61da8d4c841f083c6ed430f861e433a1e2c30f21990f0e1078ddc8347068c6bc439f873e362213cc27518d209e21e0c175010609da1dfcf8f07be3e421decec1118a3b0a1ddcacb06822ad44cf816287730dbc55a43b79dfa0c4c77d42159d9e3b0463f8ec2842300041fa8384841715c460a406980d206a20f4c1e91825074e1a985bf09c9073e5d28a33182d07362b78542834b090411f8160833f0f3c60a408b82d6190a037c06f011605820cec7bf117e22ca0cdca3b146e058a0ccc135189e04ea08cc46708c63092073cf8f07de3e42005c19b076e06640ce81bb1c36067c108820b001606940e681cf1bf2379c6fd8da703a6039c6d48de90e3235da073cd7d1b2a039c6d38de71b0a0462073cda31b1e36846db8dc901ce377a105c20b1b62085408d8dc48423085408d82111b9237840058dfa876f38e4721419b9cb2395c1db8e450336391a1dbc1bb1c2e092412a82279c7239020ddc227076e083c6f081bb0422372a1dbcdf7041e376c6e98df51bd231846f3420f8376371c6e281d3037b06846d641bb8342082c6d941a1841e0edc1dc81bb037a0ed40d043b9834635ea1dbc39f1b150ed66a4806b1a950ece78480071e150ec67a480051e950ebe7ab836f1eb10eb680e8321203d0eae84a8365212d0c3e18790c90b62431a187c30f18350ea6878819721e5084e87c800921f508461058db704260e7c0e68d92841708441d481a304150ea61cf8d8e8747304c0f9805b05050e7e6c280bf1b0d0e766f38de90f1a1e1c0b4439b813e02521cbc6470e5d0e565658c1b173e2ad44cf8306871f267c5658649138d079660d8ba71752293c18341e39826078c03981e48713060c0b3438586c20e4419f4381a0e2147c839437f98362e7c6788ba686fb00e401f827286f7167c60d4379902230421bbc06307910dd63ba8168844b088c112816081cb153425c84e481c7038c072816086e730541e9832086e3288c516816886df30641ca8c1486db299c60b436b8b5a12dc2d242a5854a059a1b4cabb19962af21b2c54f18310d8e1ca853c86bb306429f8c910a7101ae0358c1486b312f429c435798263054192856f062e0f240f1808f069f01cc0b342b994a20ae21a2c99d02c50d065278340825704ac1a0c99d15690cf637e8a5115690c3e86390c9061e2edc60b433b8b7e1082154cc6b03cd04b61e68c14805b39d474540299d820aa47614025804a00a4016833b18260c9460c412b825604b44e3433b893a305219cc6a70579040e08281030e5907ae60981eb18da0a0a08ec11d182104466088111023a22da19bcc190a6e327c29d43358a6e30620c9d0ad032642ba199c4b70b450cc67f1846b1fc90cbe838907316862d140b4432b9f6a3f2a0c5d02b031640b2191d0d706450ca61858134864f12dc2cd4325982a15bc1e641138226438a191c11321c10c6e18d8c168643127c60a431f8dee1cc216ec2dd18ea0b62090c9010dea1cc208bcc111022045c407411f823e304208ec121023a2032088c1111821) (ReplayFast.packedGroup 6 0x3054609805f0ade04b401a831686e72ae41b9459b90f62f145d5459982de09c2001c00302d110a64bd84288b2b304c0f38c3f03d1164e17a82708b231c0c2c7cacb1569163603383568b17058c13e897b133a10a22abcc15033e0f4c62042c18caa0b0227fc135007604c2238cbc507f90dd63b9837483cb306c5e281e4828b09c403d82748287050c0a28c24864f306c2d68326889f152c0e9444380a20114137441f982205dc02081be8613306c5e28308810f305c053841f0b7e32542104085810e021414143c58aae11c20c5c5570315096e12d83c4841313f4104424789fa091a126c4fd0499092e27e844e840f096c10341bb84b606ea070c25b01c1068e12d81a304950ea612d81a307510eae0d1825b07563b6a121c25b0346090a08dc25b0346046a1d6c00b0885073e0e783ac8327073c0c943b7839e0eda12cc1cf04b111d627f847488e713fc239424f8aae093a12bc5572016095a2c4c4ff2085161e27f90448b0b1bec37f816286ab259c1aa8c168b0706fc01581c48b03305c0b1858112be0db22c0ca3f1482058a2bfc567030e06a2024cc1100920bd4251457d983215bc19a453d958e14f22bdcec1056e3b0a20fcc17014e16fc20f45799bd21dec6f341d1982e3eec19881d08ae717c455c43db9212101210cc1a304b6086472e43d987b20f6c6124571933e15ae5618ab48ad330642a9840c8a1316fc2844561877e3e0c7b28f6c8aab044c1da83230aa915764588cd7115d068648f88790341154646086c51165110619083c88017096c220855d1cb6156c2a8800a8abb081c005455b8a26391227fcc19207212f481d425b9c1605e470641cf839e30620d1c1a30cae096a27ec4fd09fe305a2abd00f15b240322aad0ef042515460dd80e08a9f1c2436581248a8f304401e84a78a9a05dc0df405980b2009420b442f83de129a1afc35f08ca10ba2a0c7090e1a058a26ac7750ca2135429fccb90e6114f635c836c8a7702ac35c831a8a7327344e7865706ca06fa091c6cb024514de18582dc825f272409789c6815f195c20b4097815e025a299c08102cd14ae5e284f889f713ec4e743e587ca059a291c5451849147683d907d062241748324509814e1422102ce6f040a39c228ccec1119e3b0a0e8cfc31fae3fb20d0c6cb115d046e0d0811b03a1145e7b68f828a2b39bc42e8e708a2739bc0fb8e708a2330440b3849f00861052203cc110f622174203450fa0a24192286c0bd0261142e74c8ea08a1305dc13845079d82234c761450582ee13aa281c235046e0582280c2290456058227fcf2506aa3c9a27ecf2512ce3c9a27ac8bd09e913ee65889cc89f322fc26344f7861604c227ac8c3184d13ce7e384f19fb63fc204bc097012913be18582d885fb0c1417e44e18f9222ba26fc8c102d113767508eb481f719444e480f501f632e439a44d98d56049226ac6510eea1cd2269cc190a9a0d720e6c54d039913462668c18899f2b4c32a86b912121cba266c56f066903d607d80f50e61132626088f8898f1efc45b44a98b5a12a220acc11082a31940e344c5982e0d4423284188117192404544c386060b92260c7e90fce058a259c64d011512c638788ff0ee61acc5658732895b1b1446081ff9172334445a41f983f207fc14244398d8210e2255cc1103e6011c0e042a998260aa414144a98b82083a1e8c4b907a1129e0b981c4867f0d2c19f44a583de07cc14244a3982215640bb81be893f07bc0f981668933130424ac5ad0b490a067f88ff306623f5c7dc8fc2832f2b240cb890b0501123e2a58387081912367b48f7e848b3da47c2420984120912242cec71db5092e1258eb089073a7475843b39d3a3ada10cc2191d150ec67258e66875f392c73043ab87520ecc76443a984960ec4759424b84960ebc74f424b84320eac746421984320ea473b42198432092c7314219848608647264033801e00340b58063052200ca149c293183111fe1908af8867305f4361833888fb24f449d443f95fe1a021f9cb6d0cfd0e7e5fa8afa861f2fd436c425f8bea0fca10ec5f50439063e2fa818e8343068421f41d18342375c0e8839f1bdd090e0d0824304be37620c9c193061d0ede0c983b6875b0eb41db447ba0da420223cd06f20fd11de836907e88eb411c82d4473a08e4162238d00904ad11be7ef8ff688d73f847fa445f9fbe3fd222bcfb51f9911567c58fa088a33e347d1444f83b23dd20eacee703a9113677481d488973afc76944499d7a3b4a222cebf1da9110e74a8ea88017002c741444180163a0221fcdd70485068621f81a11b5d10fe6d58dc28427439c1094255a1ca084a124d0e721d9089e87290ec81c30384735420781c239a2005c0e1001639b20ddc2071c9d038621f822704aa092407081bb1c3110fe1038e54878b081c7284213a1d2084a089d0d902250c3e862830e876f430c18743b5a17e0f120c9d09303250eb6848819284b3423412c4257a036095a127d019049d062e80b818b075a40920c5c18b2065076679b81d8849b3ccc12642479e5e091a122cf2b0489075677c81d484373bdc10d420d9dea0832104cef104110ece75783b19d360ebe74483ab9ce60ea672f824b84323922121cded03a108661cf83a90496090c7078deb04310ea671c8e3a873f375412fcdab1b7d068e69d81a284b734e40d1421384b6))) (q (q (ReplayFast.packedGroup 6 0x8cc0b0438387ae0e0a354c69b20e51a9e0168ea28d4b088421e4483805a120a351cf990d263f0a0e3cc1105d6071a350c601000a141a20fcc1105d6107a1cec00507391a7e02081be8d3b3f5c2c4420d9dbe083213dc03f04f505560aa8c248d37149c29481668d3319444e44697817a169a1dfc3bf1ec910a64af84288d2b00141ba461d845a1872211c16f08450bf638182fc82471ab409146019d820acc76145818c021cd432b81be80af21cc43a8580804b009402b467396762d0461346638e02192439743b590d2048a191c3b50645167637b8ae51575115e2e184e4843319cc331821887f70fec22b432b87f60caa0d1c6630ce6068a1d4c6630ce60ea21d5c6630ce60eaa08dc663023500b6339802c875b19cc1d6400b8ce6002c74a8eaa8227167408943238b3a0c8a349c3fb1f5d1a463398e908d1f19cc747468d87f63ec2345cad30cae1cba02bc057082d137e45f84de8d131c0c55a4033808200ca343c1770b5e13922aac59d076e1552342c0291d591a0e1fb862e8d030a1460b45c78b8e174c06c40a982de18e2041c0a90106059a24dc49b001119ee33d867f983628e4306467d82ee18e233dcc1b1472087c2e1817704e116768688bcf21a5085675d821483f7167460a41f983f207ec08c44a98b5a306c2e184a919ee087a33cc733195e1cda159c2b70566059a33bc22d085519ce742822f1d0d13a62768c6909d119c601781668cdf1704834466d850a1072335c9070ba1121624282088cb70c1430482d88913122432d466986ca102a333c0ed07a105960b781648ccb0dbc2688c148487090c331cda71b5203ba330c3571f0d14162a685048af312dc21542ad84c20ab41ec42438486046c2bc8dd28cbf16fc2a681770c7e0f44275465d8aa6102a16dc2eb045a0b6a32dcc1706a6021a32ccc11007a06fa15ec0bf05790fd61068ecb1dbd0a2e1fa816083a30bac145418b83a2062a1afc28506be117405981668a7b14f460b462982da13921b6cc170d720db2106c629041908263148208843718a410d444d8c5211320eac62903a9193e5e3886b07f90db660b8bb506d916ae2448c168b5316a42d580d885371534206429785360a5c0d444c385d6130a326c3650a9a04bc325c6551821191e15c817f067d191655b8cf51575190e56986550e5d19062b78336851b306c51c828c89ef019c27b463f82ee0bac280809f04e118f660d8bed148a0ff2285cecf042a0ef4285463b80ce066231cc5bf04e112f625e8c188c6f28e460b43e59cde21847384003a0e241cc5a2800281cf3e3c7c880e707c918d6002816885470a8c13b459b84ee09cc17b80ab0e5d01f603e84ec854f2fb42cd42a1854e0a8461246339f1e0dc47c84631982a15d403383c8865b1f14196462f9836080c1fe462d8b8616b41ff462b8f061e2419746299dda0bdc77540e181c2397473243fb9f4e3e941fd8a3d182d000e838800320e5022e37f808a81f303e40b446058f9217ca06cc1f503e23092028c167054a0294026c051009a181406c44c38442130a313c6f511f1189613b804b00fe0982311c0a704e1080e1fd8a39182d07ee0fd8203050918863bd85d088970b6c62d82e08857306c2d7842a888b112c2228ec11d863ae463f8eac8b0f0fec1ef40ff8e6203fc39744fd85da11d611682e488e7306c1078cdd078510d60b7843484af095c23a424784ae11ca106c20d048d081e1038e7c81c3038473f44758b0e11d2126c58720ad076612684fd03b23dda30fc24d1ee50d5e1268f7085ef0bdc4888c10806b00d41ab430d99be0c3230ecc1b045e11c219fc3ef02c20f4419f448f891e3062217c42f1821000e2948002800312e41fa834b0001186e43687af0fce0cb2100c0ab04010ec612d83b08c331ab436782bc8c2f2b1c37b8ab88c2b087c309c5f1183118465e183c2827304e462d81328c1f2fb42c8460d976a087a305cbc7043d12fe60c826d0933152c207424fa00a093a177c065082d0b9e17782e7184909d61768274892b125424c84bf02c1182607480ed02c1181e09b8c3f02710f161e28472827704dc620813a8c0b00e401f82748b133fb40c5c5892002062a301cac307710ca60338328809b013402e827480a3011402882748c031ccc65687348bff37a46f3814a8beb01142fa45fd81e605a22fdca3d07ee305a2fcc591068b267c1a245f780ce304a2fac05104e510ae60d81bd193210aa2f9c5bd1825071e60881c7187a07122efc6fd0d5621a42ef404b84e2012c13b45e59d5a0ef475a8eca87b7304432a83da8b1f1c142c740438086178e0f981c88bc32af46638ab28a7b2ed429e42a585460a922efca470d9e0492291c5490a45085676882151d5a3ad22eecac3147215c41a081628bb70fdc2e7836a8bb3291457283de8baf30540cf8c8902590cfe1b083f5067d175648485d08ad703b420b4519947215aa283c5190a0e05a22e8cacb0caa1cc22e6ca39158e2ad22d1c5a31571036e06d80dd02c1000e29381671686000a2e0c58720a916f62b781a8861b0d0455a899f061916e6641841a891f15bc24745a3956a0c842d145b78e2e1c540b145b1982e0d442d045a78262315409945a5959a2b0c20d445b88ba322422d45a386de00d21a7c1c50b060d3a2d0cc170832311c20e459f86a2059a2cec06706491636609858d006b) (ReplayFast.packedGroup 6 0x10a651884288417082c5b541d786de075a2a7ca510a9d159e2b38c18891f0c4c24741658976059236ec0a50aa918463088c1a8db7007400c81fc8db3294426c45818e660bdc2c0442189d610840e246c782ee15640e946af98360c1c1844347868e305a21cc4391835083e1078c1a8677305c1a9833a897f12e425f467f8b7e0d2c0e541cd8bda12dc0e6410982121b1a299c86106f110862c18532868f0d1c210405f80be0a0a1d1cc1306160e8a339cc110f5e0f6a0f4c655121e1cc20c0c2a903d2017c0c0462988d2106a313c32107bd188e60c854b096e103a30bc49d026507b60b0806503d9075e0eb83c88bbb034c06a83708b730c8455b45b385da16cc11686228a9f22042a744d5959613522d1cc1b10d62f1413f45958156029c160459380ca0cfa1f4ca39182e0d441f440db81b6058403081988b1716441b7829b18290f8651c861685430f841504569948a162a2b3c56f070e15a229ecc17147214f22a3c54d0c510a6e2b7829a88bb247c2ae42b1982615bc15843158ade151a0e5c17701c906f6609856f00ce0c5202ac1bd143e072a01dc05500761172148c16105220bba2aacc170b721072285cea11d76142a2a0c1630a8212ca2a3c04d0536304227ac5ed0c290abe12c82ae876741ec1ab83b320d1139e33990708827104c60843b7897a12dc200409b81361482149c567052508961e88224855f0edc2aa832317e2089a102cc15079632441574095813e02520fece6f1ce2304c10281fc891f02fc3ad813088e3306c43d847088db01c403c859488b3304417b8177037d10e643d83fc826b019c185849d026910ae60d8bc30c790fa610184650b410ea614285a0870b304417a8546856307cc02f82a88513098c128844a837b13d451081ca809b01341b782b10e06146460d84b7009a0e441c982b106de1c0c28c8c1b0c0628f42f681bc809b139c60d804d056228e4111428795a61954396404d89ce306c158804d0616019c51c849d07da2c441d485a7016600d20edc49d03b5013627382b1009a12f41f6427980ca00d2026c5930ade0cdc3f3870f09ce306c51c82b1081a123c1b285450a92066c561830d0bba083c5d685c314722b0c387830d08720f7c5768adf064210ac1f4891f0d96153c36d82ed059e17ac16a838514be05d42d18279009a232c33f86af184d01360ff804d050e0a24150835b08da11622c9c4e718360ac41eb452182ee164a0cdc7e90fce066c1d4408f826a023c134451b822e05a2273c4b70c4d050e28d8521028507ee03b84e700f201c40f6407d80fa1392047c08f03f501de040807703d90cb613e832c825b04b4047c08f07910ea61d482c0856b0c4c15a40dd81ba105a313c5ed09a10f5e48f887b0c4d0f4e1eb83d287bb0cac22f42ab87ae0f7415541818302059a1f3c2a507ce0a82215ca2f0dad100e27f803487d3240c20142b197da306c25b83e885570ac415543e997da306c5f8842b046215f21e9c35b07a50c5618a83e886d30dbc56183688d5f194c36c40f9825e03e20dec6af03790a3660d887117da0a32111cc1b10e22ed4107404d854a01340b3416584460592112c161044a059236dc87b0d960b54163838504e1189e48086268c17306c43d860a83fb07f40b3440395a2100a306cc1b10e21832201cbe31762100a36cca2913891b5e572870f07bd1b561b2840c8da701dc0408594856b1f240d442b1856a0ac40b3468d80ce0c5434646d1a10a0962356c8b119b622ca0cfc0650bad02460468091033d0136050804c8937172c61242338b96126a118c23104660fba34bc17502cd0eae0f183aa89fb17b406f84fc8d27023404883ca8d1b127434b468580be0f742eb44fd861613f210fc0930549083e10f8cf7041d086e765821a8cff233c31a82b2886b0d5c21a43b38b823e1c1d946518ca21dd4398463f85ee1cc22fcc6510e61179660d8bed0cfd082e1058c18890b006c00c801d0a2108267ce83fa834708240d183bd090910c6608854d18220bac21845278bda28e460d44f3896e134a25ac0e905b110c60bb81c48307039c0c1863286db02e4218421395a60db2089c11304250ece7ce84f285b7149c319425585b6316c1d94227844e09520aac60902a912362f2820c889b046c1d744359f0e0f667ce869085cb0b947e143a98d5a17e2156cfdd1fe1091612286931ef61232104ce9907521214342820885570ab415583d8802b0054006863e83b312d4114843483ab07540ec424b889a092a124c1d50495044e0898248844f044c11343fb8d1a0fea354c68d1f911a463468fc6840f081c34840e181c21a4210dcee504351a3e73d868e80af336402b42fd81de0bf233acc150642019c096464d8a9619321dac6ab076915fe2bf8c1283c301ac6068674810701ac0f0405d80ba020a339c67320e506f62d781bc875709a409a420987560822139c6a920e100de01b82728d9b1f1443388b28d8f03ac0b143b385d608b4170402d805a0eca279c68d09e6093a209c1c51872104a349cf9b0d250b967b686c0806703b4019415586160b920a9c15302a914a665f819c8a4f06240734389a0e241cc19785290a4e0e220abc15702be1d2423f46c58a4e13b2361c24d20d11b067c186b48cef19dc60d46bd9dc6086a35dc5ef045a112a35bce790d1d1ad67cc86928d630c540ef46af8462)) (q (ReplayFast.packedGroup 6 0x21c418440ad817617b460d88710bca0e4c0b58001059e0b1c2f385eb01f217ec52882b904fa02b40b58a5104fa0ae4007800d01f2304c2b78065007a06a41628c10815b23fc609856f00ca0bbc0c081a90552195c3e4861b182215340d582950bae02ac29d80ad01b217242da80b5083a0d441a741df80c6077a05dc0f90176305c60984c30a1102ee11080f90002025405d8393044a304a05dcc130ade0cda04ac0bb07f2025210fc5c3087a087c28246458dee2b2c322459d9596167211cc2390bb507de0fb86b0828322d415a86ac80b7050402d4459920230442a684588d1f127c0d583510132138a329c4bd0535090e121868f1cba0eba299c6530a6506060c08c1287fb2f141fe46a99826019c18581e2830311a423281808be730541f786308b0b304c18585f2872f0d142b643778b0a24041cb436786ce12741bb43eb85420fac15243e78d7a0efa150c2a107cd0dde60a83ef06ee05820eec06703b9120e75684828d23195456589c88b8b0c841ef411b82361a3c72e844c875b0eb42e241d587621bcc222843703a9187e7cf869088a33e7c35443fb9f3e0fea1abc61f1f1108361ab8450840f3b34106400b840e002a070c0e11d491bce0708ea687630384005421984323a8a121c2430761096e121825a8237046c1d84145828a305a2bbc577182d04ae0958c1a8de31bc460c4405870e10122dec5bd18251ba63798c1289e713cc60c46418c82306205aca4501690d261a48c188af315e460d4689845e1a22259c0cd0965109e2138c1a865b21fc196402581da0e3401241239482048a0e2c35b0389165e25e85968b8b11142e241d58d7a07522e2c5c503a9197608d825a886f3ab41de865c8797219406887e70f5e0cb20e1cc1506b6070c1e5403b816600ec0994187830e10da1b8c3710dd115b656587030a850d0e1a18c148a4709a40cc43198632305a250c17304d10c6623285b086030c0418c8522801315b425080088e1b15b4004470b81261082358c0670d61024e04984e48e13013460b430d91e20c32383c0df0a6d129e2538c108e0b195407f44ad90ca247c25645db8bda176a31cc0a70c7117ee2fd86ff8406306a36dc0ef0e060b622d5c6db07ca1a821a3c5ab068d13362668c188df7013460946f982c2010414841239102048a379c067062d1bc61e884d28bcb306c1468cf70bc90ff618383fc8a7f14fc39a46ef844e17c408945f39826019c2f9460d983628cc306433d8a9a0cf21dfcf7b182a114422a83bf06ad1bb62a6817704e202ac2c0403d82c20fbc01e82ee8dd70f8c15043c985720c221b0cc1506c20f2236ecc15093a019c1b0856f07930e441e445c58a161af219ec4b70b8909de1b785cc82e32b2c19e407b982205c403d82768aef0a1436e8166846715dc119445188a23dec7c3434380ce15bc1e4401d982e0d0c00e46e986aa2712373cc190ade19b21d7c243075d043e0878198875304fc059813c803b008c00e83a9182d1ade73286b6838b008c00e81c4863f0dd418f465d9d723b3a27ccbed0b99116e26083d687072f3c27c434d869a306205ac0b508b50d362b783870cb90716142834d070501ee03d807f038918463088c1a8bef17dc36f45759826019c60981870aea06a20fbc1bd0c11071e0fb885d1821007e011801f182205c424f81c68dcb30547bd80e708a9150e55b8cf3156910be56586e4882b12f421542d382ee160a151c17505450b163e4861a808f30442ac80471821066e60b82850aa903e607c8c19097212ec3044047885e129414280470829045e2e185af041d03e660a86e705ae0b4c07782c501be03a460c836f070e0fbc565835d09a60d943268c1101f2240432a82c101fe2724055816f01ea18e40b48c17022e23d40cd439d8bfe14541ce81fc830307e40c044058a9615bc2a14379982607cc02f412f98221f9c339412b84fa184207ccacb1822195447e85d1058203fc35580f9133a04ac09780fb11ea146a07ccacb1822195447e840509821ec43d78379068a03e2373c2d71826134460a44c7919e131a34ac69502cd178e02385e28d8b012c210449989323062314c3510d89028e60b80a30c510d261c3864083970d240e5469f9822154c1e881770d3d1b961a28ab68913122460b42558bda0952143c4cf12121ae466282868dc7170c2df85af182e28e410744b381960d14259467198320fbc268458d8b1a3052040c0810ce119b660c83ef0669109e522861085e70bcc2134145828a19b20d2cc1b034a0c9a02dc05b03310d2e2af856d184903961a580e48c63305424e83670c61165e11785968c232f0c3088cd907f91b86176850105c51b7e3e485f28da712f426945978b2e0ff2259c7e909651a2607788f105c519de60d84b70bda19da340c62b09cd101660884c1080911d617584748afb30641c9857c8b8b0d543434509809a304224dc2b91835104e17a8508847b171424d4173982205cc0f78412847708ec11e83ee88b7007c00c820314721a0422d41858b5e061460d454188322b34344446d8da611b4271436b8bda0daa103c2071cde03840dd8e471c8a31bc738449195b21242027c657009d06060c08c128a730d142a044fb89f614e2196c0cd06590c5618a8c1885370a6c60c4459920211621e9c3d31829076e0ed8c148cbb197460c46858d0a3052109c213182d) (ReplayFast.packedGroup 6 0x1742063cc151832305c2b785cf04ee08ec19b40c587060cca061c0f30d3102de60c8acb0ade0d74269833706ca30441b786910c9a17f2058c8711835028e432800881371ad422840559eda0152046c6a7073a0862041c6a7005901a6059814b026501561ab809a80732904111402f84fa0fb2004c91f183200241b7831300d6305424e80f9080500260418c1b00121d7c32240099832020c60d8bed00d60c4c56587030b7200246088039182e03e409880b9079613fc05182b902d60f440cc8055182a00d418b856f067e14bc01781e300d2070c0b340559832020c60d8bed00d60c4c0468acb0e0616e428681310172002460883cb01460ae40b583d1091e2f144908197182a15bc1ae814106ca015434840a398362fb42c8408d923e020c60d8bed011a17ec2c8408d80d60c4c01c8c170106306c60c80a30bce17ac47683530012304405884bd0a620a0c15a81f9051e02342e185a2811b2fb42a08acb0aaa168404682b8816300e460b808318362fb43818c1901f2152c1a98009182202c42df806b0626066460b870311fe01f456583cb0572035c1588465050a09a40a8873081632b2c55a40a386923052041c8ef0105023605580ce810730642f68039182e306425b83f7010623fc0048c110caa041c3818acb0b7201ac07c848f183200e460b823911da12dc2c88b8f182a15bc1ae814106ca22441ed4083864e090411f86711829011635582bd0b4e1cba01cc6b90012304447f8655020d002660c80090bca17b41bb4009982e00241fb8c1b17da17ec3818acb068216441b7899f182a194c1fe4009801200e41b78c151832194c0e6842a807301ac1b78c1903b630542b783130b7a1f244cf8653123e00e2004cc1911de002201dcc19096e0a6a01ccc1518320dbc189806b03c2127421f803503ae2dbc01d8bcf165a2ca40ac815d0415002601c8ad90e060c4c0358ab70ebe002405880f903310026051806b0e0600e456c8ab7064200242a1875f0626011405b8009183613cc60a4045982e306c25281f103ea08f401d8461093e023402285e9194616a414c82530839011660d870d0b5208b41bd4009983200e456c80a30e062fb447f806b06262adc3af80f1008a043c1908591001202c40a38133093e02fc00284df178a0674366816901fe0ae2004c03915b21c0c5f68ab7021e150c2c88009010601ac18980390ebe0c840518c17016e03dc0618351093e03e427f40c3807201ac189875f01e202dc24884930322305c05184a503ea07bc56c8101057230540bf818d0b79020e01c8ad9182e028c252870317da23fc0358313156e1d7c0788045021e057c2a1800903e6031406180c703820d5460a808306ba0fcc26d8afd070a13ea0f9c06b062600e43af80f10642305c05181ef01ee12442498191182a16f4009818c81ff192407f41c1883a0ac432b865504d606fa087c70317da2adc3af8321062601ac07c850c8013305c051803915b21c0c2408487001200e41d2839915b21c0c0358bed156e0c8460c8324801330640f881f5183608f40878bf1001105261fa82e48013306c60b81ef03e60c4c0a480090b5105260cd825306f5043e0f881f5183608f460b81ef03e60c4c55b8321021e17a465185a90336094c14c410f83e207d460d823d182e07bc0f9870d0b52066c129837a8203305c38188ff00d6035c16b8731056217ac0cc85b502a503de0f781f30b8e0d7a051c0a3183103c6080810e81470c4c03583171829011607885f8807300e42df8c1680731c0c47f8039008a131424f4045983203dc32a86570a9a070201ccc1708d2106c055831300d6028c01c80450cf21d1430b8c14828f02cc0a48497026503de47f80f7182e051c252831a828f3064189806b062e3052083cacb0e060c4c03582950e721d140a380df033103de5658703062601ac05582950e7203dc083874503310e160a6847e86ef0c4c07c847486e70a6c60a436b982612940f5436781f23b5a1a7c38502c1033e06680cf06ed0c3651c8baa85a718ac197878b09cd0b161ec85610c3d00a601483f4858312f421542b18832168420e80ab15b223fc39740138026003c3784173982215340b942a9982a15941b342a5886e3a64285404385ea05dc2a68042854712dc20242a1861618ea145c6f70bb109de1fb836a843f1e1c359872c835708e460b41a98a9a1a1a0c0c3f9051505161b78ab681cf30442a6858281b330442a984aa8177039c60a40b5812a0fea04dc61f012b3dec7c1405198220bac169402b80a2305c05a82b1017617b40288c170a4e17c41118c1b15860c3437186a500560b5404d820f059e179c2f580f9054a0d6c37580950a6214d41e883730e1e077a05acc11009a304a04ac1770a9a02d2015c0bb0be217b460d8051182e149c1118ac3061a1b8c10782d5058e179c2f5870304ee00ac055827102ee1bec608402b85820254608843108b215340bb86a500560a941ad86eb0aae14c405ac21f08ad0256321868b094d014602880f90d62304a028c05101760b5407c8001012a089460940ad87a2151a028c70f017617b460d82d5058e179c2f585f101f20e4c02c80ad0b7e0a8c028835b06a202d406c844107c2161c2eb814507c60a842ca86a5182103662b78c12816b019460940ad817617c42f68c1b10e202b40b5870f016a1b2c26c40b59836)))) (q (q (ReplayFast.packedGroup 6 0x12dc27786650b1d041e0708106814b0bec3678308804f30442a680270149051e60d80d1028d048e09186ae822f2f142e1811705d20f0a0a3c61904fa058c1a284288277000437b8305093a02f40ac860900c60b34310813c8197033406587010775029660882eb02ee16fc27283510842051c0528443059209bc01f813a826f138c34d837d0bea012c15f813681a3034443f830882431954090863f05c106661f78336832f1bdc565839b066e19b41b782290c8a112c3a6863e83270dbc322417386aa02ac530841c82b30e6c19f41418e0205020a9c69b0b7e0b2c3148696828f30440bb86c4828701640b341418dfa09f2010c3d9058a008400c860107e904ce127904908d6162412380d680a31dcc33c40278b7e30442a681770cfe0bac00a8051037e009c1e8865f0a0213941e0804b0b3d035e82490510266147412c80ff028e1bba06acc1b148a193a062c435007b3f3c198803c81672ed44358bc50619021e1a88086812b08247b686c1012902c61858574812b3db40518095028500f622f803c80d70c2c05d405f8e8e14e2023c1f900be0a12022c5ed066900ee0a982428073306427e400580120014517803915ca30541b480451832001460a804d1822002401c8ae5145e0da401d4045851a12f418a40398012001401c8c19000a30540268c110a9a01ac5f8817300ce15bc0048a2f096e00ec301836901de0c842d781a900860bd40bb82310d26059c25080a104f6181a01ec3c5028100e660d8bed0189001600480051832035c25b80b0800b00140048c11182a011c60c4005800a05640048a4517da1b5a002cc15000a0c0c033849d017a169a002c00902b2291460b8bed10e212a45e18c1500ce30642b780d7079603e418580450dbe00f43548191000a03542f685eb08562c3c2db849d026a0f7c1d580b30a5e00e206ac06706160c5c004887101ae23f4269835d06ca0352002c0050a450646476849d057602fc27b40d5880e03520aec46b055a050a0accc19182a15bc60d84b7182e17b42be833707220fdc0d241538ab61ada0a0c4f10281051e0c9812588f60494188905c821f414408740d581aa05a20a0c477049e0404337811320f605020a1c3c5049e11dc337810120f6089c0a0c25901fd04ce126906a824b170423c410f8b8241aa084c3b10891041e1d88444820342e40e740ffa1720c8a07bc0ab024903ce5f68c1a81e306d434740eb87fa306a017c563005d023608d808c81af12dc16040d58a663042069c6eb07d501162f3804480b30e4c02c40cf81a20cb2062cc1b178e1832059c321011d025e1b2840c808f15342b784d306c62fc42b6400b8d021e1416940098012306425780c50016305c5da8009097a28e4153400b818a002c1e58009183212dc25e8bed08e20ae40b583d10735002e608800b05e2031443880cf0bca2fb460c8009097a168c5e285c30d0612e418c80f9193e05cc2428511050a168426d865907a2140404b400b9822002c05980cf018a2fb400583530e0621c400484bd178a1a0c2d185c30bca0b1c02382b10cae128a059c34d1829002e60c8c110e06031443880cf0166247c82483bd0bca3eec85c85131c8e0cc47b2800b00563052005c4b11596031443888ff1cba421482e8fcf1d5a14ac31981bb1b7a090c37983af0d4e08547fc8f7b001502ce60c8009097603e405940cf801212dc60c40c59832002425b8c1a81670c2c60c8c1503ba127405980b907de1632061c5450abe1042022c5490b76122c179403986a2050c2764009801230640158c1480131c0c004402f8ba60f3a004c0c5005e0f2c47e8009133e0d1460a82b9093a0ed4022400991fa21c456580c30072002425940bb893a019c1d4402f98323044017854d01761042017cc15183230442a680c5178a00bc05d8363059e19142fb875d08b900be167802f1829031e05c81dc805f03145f68c111832162c2a680c7182e03e42b785f703ba0d8c14d80bf01720e4c15d864711da00ba063c0c510e2179460c80c50bda199438184f8818b19dc60c408b9ba6113472e402f805e022a05dc56f182901161858acb0caa01140d3409d8a2a0f9404e40b795be2b0455b40959f9e0a0404a8fda81473f3c237845f1fb60cc47dc8054812b025422840239bd21e346f340218046008405d401b81a6035431940198032006c05d409d8c6a07f201ec8650d9223040a0403997da0ae455a402f8e0600f405188ff10ca02745f888f901d600bc2f68c18805f306c01c802e80d730640358508813b305401e8c19009a3044035c4f309a612f4146403d807a3052005c00b0892092c22a832b08be0f146de8651075e0cbc35384771d6a0abc10d83b2807b028c05b8c1b11fe21c43818bed11f203ac60c856f01f22b2c1a080c5182e01ac000802b178a00f4565834106de05140b88755018d00f619b82cf05aa1b7c15d88b7034202fc39f827d02c6130418481e502fe304444b8679013a00f2063c109115d0316358849d09ee2f1405f88af0db20422061cacb17da05c41a084c8816f21943818c190bda306460a8c1707ee031c06184ad01460a8c25b80b70a560312061cc151832031c24e8acb014615bc60b83f711fe01ac2d682a3096e0cdc279835d06de30441b285450a92193432a80c3138e137c1aa81ff056202fc2318467060208cc2d3813302a6) (q (ReplayFast.packedGroup 6 0x3054609822904560272005c00b0af23062005c00b183101ee025807b0b061a542c0400b982602e4013800b0dea30540628c13017e3052062c64106de13e205fcc170c82004c1f7809f05d619f205cc0bf1832002c60880270102304c05c8c14817f15e460c40b98dea2b2c1a0856f066e0dbc0b8845a801702e400540b7823205ca005c081004e30546098c19015a15bc19b86f706de0e4c28c8c170b7e002c00a86f0801702040138c13182a1bdc0568c190ade0cdc1b785191f76305c565814515da02dc7fc90851b7a096c74c81071eca3b5c124905d1ef641240708c111c8a090c750850b0d7a0efc330832b0016304c60a8081004e1bdc0568c190ade0cdc1b78519182e304432a84b7032d002e005803d00423ad475681650065002e37b907120e6002c5a18b4506ea07a205cc0ad01020a2c0134081810202b633b8c18814b30642b7833719ea0dbc2ce40818c262fb4040822b04523054609809d983215bc0cc408181020bac5f7844a812b4174824800305b61a8c0ae4081804e304c60a8c110089002e005866b09cd01161858acb0dee2fbc60c856f02420cdc3a68192804f009c33b8c18806f0bac14e403598320e1c60c856f096e0112019cc190ade14dc19b83910c1100b60968166804f00b40198c13182a009c43d849d0616305460c856f17da019c09884ff0dc602e4141858d093e0e4c1f78693015900ce07c8026806330642f684f2804f00b460a8c13004e00cc1758c190ace12ec25c86090a020a72013cc13005a0bac013829d045208ac1858c1500ce30641f7849d09fe00d2013cc1501da03a40778acb18260bac0bb8c190de215bc2a683d10be20b4420683630b9a0fbc1dc8c170152191c2df802701561394331835510160e3a016cc15005a304c0a68c19070e152c2b7840b081a17c42f585e7097a12ec25c80eb093a182460a856f0a960e1c185806709ee13fc1928261055605d403b84e306a60e8460b8a390522187401b402d982a00c40408c191822304c0268c1717da3eec2b79085120236f412d8e9901c2374c722811b0a16041c7b2824b029a3a84033905d1ef641240458acb0e0617443828135061612740f1814b02a21e347fc86e5006a0b6c04e80030d420cac1b7802d043615b4062408181f200c66de825b1d3203846e98e450236142c0838f65049605347508c13182a019c7bd8ed706161af4106866100621274063808115963fe407780ed1826305401880c7093a3dec7b28dbd04b63a640708dd31c8a046c2858ed70d7a1984083824b041a0c2c6088655029a3a84033905d20923064842856f0dbe0d8411283d10c121404756817f02de108c75a817b012a17c416180a5182a12741b7899f068a0ae408b8271009602ac1e682bd0271029655b85cd182e3eec2df80a90656008402580ab007a1cbc39a8003121e1e1408280fd0d02057c17c409581da30540638c1907a215bc8428acb1ff203bc24e8f7b1eca19841858ed700ce4174332841105c20d9432682f70d2203d42e887050a0e0cbc03482db07ea0252040c6b103ba18ec27f8ead017e3ad460a849d06163b5c6088655178a019c82e8f7b20923064842856f0dbe14dc1b08ff90be22b2c05281710102050413e8ab50b9a05ac5cc8c171f761404459832b00420b8c01e82f70205020660a80670616127460c85370be203ac04085350069020660a80670616306429b856f023a14bc1f7816f182a127427584e50d260204141411d982a127403380348207040c00140eb8b8616fc31b8472814b0dbc01a40319826053460880a506162f1460a8067183215bc36f8537148a17c456580cb028e034408b8c1701d6150c0b885e1093a05043578569061213fc194861d02520d543448b2d023e14d42968675023a00c40ba8136823f17ac60a856f0616019c0fd811d0a5e054c274814f0a3e1494173411d8cea04b41e340eb982a29142f880d1159615bc185865500ce0dbc4ce834501d61bf419c84bd0ae6127409a86d50cea13fc096803102ce06241b881fa814b291456580ef01da053460a8c19023a17c416182d10682032c0a386af01a20c1c0528c1701ee02a40ac411d81d203b460c83d118260c2c60a80670dbe15bc5228acb01de304432a8bc50cca1044373854315760d94326816504522f845f38adb0d220b8417b85d10e0a03d40b4811d023e055c5c88b7d1166044453e8a71024e0654613815b1655055e60a8c130616019c60c86df14fe2cb20a6c14d0bda30620a6cc1502ae0532063c30b01d2031a0abcc19070e188a0a6c157172e2e546088655178a304c60a8067029a0c2c5c98b97172a304432a8bc500ce2b2c5f68c190a6e15bc25b86df01d203bc33684110cca1aec0b283650c9a2aec17b89c90e0a03d40b4811d023e22cc53e8b2c829b2b2c5f68be7183214dc24e856f096e03a407680ef06c2104433286bb044a0d943268abb13920bdc0a680f50ba21c1423f81691602044423e81270865055e609830b1822195460a80671596055c381890101f2306424e81350ba21c1409884ff0b1a15bc25b86df0f1a104414b836f03220d94326851a82af3064609819d148a28e460b839b173a2944565830b045a2f1460a8067096e1b7c27785db0cca03b4077844b0c8e2adc17b86630ba21c1410086bf061e0e7c2128157115d06761168c1902c7) (ReplayFast.packedGroup 6 0x182409e4013808e30640188003002600dc017800100a307dc609404780060c1407781d08027184c2698013183212e432d40378dee000c1828031182601140178c19037a00043048036808b184c25a8020805f2b2c60d8c170d7228e45da857100ae083a011c3c91835000e60a8ed71eca3ab46de825b077a04241248c131cba00ec37984370d7a08340188c1b10d63f3c5658023182239141d7830b1832161437480731ff2000c609830b0dd21614039856f00ce12742bf802f008a0a1c06385f2808b305c0008609053a0b640608047008217ca001d05d178a41240428c171f760cc4195845f078a4214001803120923fe44848c1b1eca1bdc26a804500a2020419780990079000e6e9805d011a12347b6805509e2093c06b866f031611ec12281010dde03fc12c907b00060cbc2ff83e5034502667bd81830869021651c8bb5099e13d40424023982600c460d886b159612741858067178a02ac60b80231c8e0c740d681b303720a7422580ef01d203b430985d5183215bc1e8836305962adc04f8069093e0d6c04c8204804700c460d886b178a02ac60b83311f76412460985131dae3d947568dbd04b60ef408482491cba00ec37984370d7a08347e783af0d4e12347b68357016a028c02a84f1048e30642b780a5074641747fc824f0cde11ec84281010dde03fc01b825901de03a483d80210712008c26a8dd28047305c1988fcf09e2093c8248ead1dae3d946de803d01ae0e24011818a8157306c51c8bb50802185436940a59826019c18581eb030e1274000836b0c12010414e83ef067e06bc2b54023848a008c0d1408586161b6a020c3f906d900c6020803118322fb42f785788083010401885ef001630640428c1105fa133c0d54085983201040188085172a002c11c833d042501060188085001630640528c1517122e5c2f782551822242432a87b1096e0d741b2811108120c4c0208c12814b3054052836f006217bc60c84b709a2304a052cc15014a304460c8c13010a00c42f78acb096e002c277804500ba0d7407783650c9a03ec0b440a584aa3062028c6b300a1021660c80310bde15e2018c031182902064358bc50a5214aa03dc0ef0dee1ac2018c07b001600c460884cf010205040594081983217b42bc407b983201ec2f68acb182e304c2b78081096e16b403384ef0896058c07680e905ee02142fd84950c8e172c33180c308220d942a480b7071d027e2c2875d0ec61382040cc13183201ec2f68c17064e17ec0b1407b80163064609856f0012177c2b6839706de05fc2f6840b099a19a4265812f061605540d886e880bf1aac17f405d8caa2424382821f01de0a82020c067038e0c5a019c6090a6d009e04f819a8043184c009809c801702b4020800b182607640108c15004e28e437b8c150c6200cc30986028083304c60a800b03b2031c2f98c18804f28e4307836f183212bc18a40219826002c60b81d9073617cc60c400b9832304c60a800b0042306c027802700820f8419086f70b9a0dbc2b783d31472017c329861d02ee0bac2ac85e300ba007c0b380eb00950106609805f0016305c2df86c7002a0bac2ac8177182a30641a683870ade072c25d83d10df2019402082d10bae18940e4405f9822017632a80211836304c60a800b009e009c37b8acb06822f1460c83870a9615bc2058685081a17ac2f384bd097612e41ca80eb1472080c02f805d0a020b440328417074e175a03bc0650a01017e60b817509ae07142bb405d982e0d4c6098c15070e15bc342854b09c6166c02e82ab0aaa175c04f8592809f184c1a440358dee176430980a48043305400580351825002e0108c1b001617b460c4021801630642f6802115a6020401386f714720d0406581228043009c0108acb009e305c0058c151832017c6098c15004e008460b800b010201da02fc54d0dea05dc2df82d505d600ac21e867d015621ec48f8bc5098e01ea010cc17009e16fc00a8177001630546098c190ade03942f585e700420594352822507de034c0cf4021982a013c01890851832305c013808105160cc47e78ff91b7a096c74c81071eca3b5c12482eb02ee3eec82e8f7b209203847568021182e16fc02781771832039460a8c13004e020400a82eb0016017c1688229059214041f7806505de06dc18e40219c8e039c1218ea10a163ad435e83bf0cc20cac010803d09e20e241398133003615ec0a48fd680bf195437b8acb068216fc33e86ed0156153c16f87f7100e033c02f842e809f30440278027182e002c0408c15182601de60c86f505aa0b1c167802b159616541a080a9178a116c0be81a1067e014e03286de809f009c0408c13182a002c60b828b1ff230642f6856f210a3eec7b28dbd04b63a6408380e11c8a090c285824b1dae1af41df832b1ef619847508c1120ba412405c800105a20884114822b0592140402c8ead07de019475a82ef0bae0084027803d00a641c41c08389031e087412f8077013217740c683f103da032443082168173305c608800b0102009c60a8c13183242142f680011ff20a2c05c8ead02ca04ea05cc0270dee2b2c7dd8f651b7a096c74c810701c23914121850b04963b5c35e83bf06563dec3308ea11822195460b808120ba305460990491d6a008401e907120e62d0c5a28375063e1cd417b80ab0152182414e400b8016))) (q (q (ReplayFast.packedGroup 6 0x306a027cc13009a305201dc17d0d9603dc01d4027804e306201bc91f0d9622d2013cc1309fa002a00ec54d02ee024c282401381be016a003ccf5148a305400e8229183208ac0098a39182e001c17680a7009e011c02e85c3006e009a02ecc15003a08a460c822b07de004c5e28a39182e001c17680a7045e013c2b780470b660ffc25e8335059200042df803703d9009e2b7833f00ca079a00eca39182e011c00382ed0c71004e60a8c190ade011c51c8c17000e029c176820300ba004c60c8a39000e080c00e8a390b7e305a00ec16b182a305c05382ed008e09c402f822b0a020224037804a80270ae40bf80130b7e305a009c271045e088411583ef178a000400983e90c8e038c164806500b2181400e82b3116e22cc65f8026803b305c0538c15050a059c20e801d00ee024202fc16b0ade305c05382ed008e09c4114822b0a020fbc1a38211012e0d541c7405d808e28e460b8007014e0bb42df826e803f007c60d4015814e001460882eb0cfe16fc00b8015069d009e09f802680af291460d4051810e305a025cc15093a0d0a019cc1900a2012c0038005045230441788c1b1dae2fb425d8413182e2f1443d867b0dc60284019404b9822306c76b8bed148a2f0c21c860b097a1b4c00585c305aa0b1c0b68005009600ca028cc131dae011c114800b02de0bb431c8709183100f6609803d1831013e038804700ea16fc1374047800a000a01ec56f0d5100de03c8036807714042cc8160806f01fc137401f8c262fb43834017845202a2005c00b0007305400b8c190bda000c1c3801e802f306c0038a45182630642b78003070e001c027854b002e1842018c02f006e00c201cc2270c26044a00fc01f183100ce2a681770e161412012cfcf06621a72002cc130072306c4358025182e2ed40028a39178a1854383402781be0a82012cc151832001424e830b01be02ec2c6839300021b8200fc4b70931001e60c8c1500060e1c609856f0a96001c00bc4bd081900261988fcf0136011412782570d4600f2003cc130616002c60c80090076306c5e2886b004e0e6c02380330b7e000c1a9854b0b46229c00b86130c5e001c2aa853107a211a4232846d004a059a003cc1900060d4c1cd80170bce17ac005801f121216fc185854b03a601f4131825102de09ac12e829d04da0cec0cd855501de103433c848102a2119c0fc80070695011e1298050802f0c2c0018c190a96002c0238229002d00ce0058bb51472015a013cc190616000c2a5800b1836305c29e8bb514720d5413f84f506b2011c1c6838b0a01007e60b85bf000630642a58c1101b2007c20f82eb0d8e12ec013869e802f005c0194057800630642a584f5076e0a240e940519832000c132826b05c6199c22740278302009a023c2dd05120b8407480ed04ce0f44272403d9fae162402386130d8611ec010803d0225005e60c8003002e12fa023c6c308f60084113803d81fe00c4824850e807730642f68c19096e000c60a83870a96103a014c3f50b56020c0148483040d00de188905d0a1d00d660d80cd01a100c683e86d0805f41ec3684021a10a0402009c1991831000e60a8013045a000a009c0130016306c5da80211822133c60d81410b450086001822d0026002c001822f18362f1405540139832004c11680028027002c01085df183629140098613006d004e01080131826000c2c2806d018e0272010cc17004212740008acb000631e411a82370a0618241f780310069008624e8c1700022b2c60d800b0006304c2b780670b0a0c2c3e4806d03c618245e280471836305c60980030b0a01b45e280010c12019c18583170ade127411780211826002c004806706160c5c60b84a50ade0de460d80030b0a01b48248bc51f763b5c6de825b1cba00ec0ea8f650de60a9435e820d06561f2424e80011ff208bc37b84d50102027c2a88f7b005e0e2431986450cc241741b79085066e0f6401e4021818e13fc1f7833f0042127c329856b06b618b407883d4808f304432a8047018e0ca427f83ef0799011e37b853f0e861d2c2ae40318dee00c201ec613007901167e7833109e100d60ef833e8063000c63c81df001602f4031813d015e1dec29f402f80820aa2001cc190062306c0018bed1596304c00588ff10e200245228415006e162c325805e8007002c60a802f0062306c0018a451596304c023803518260c0c60d8a451596011421383b90ca5011e60889090caa017c60c81bd006e184c27780e9013900d66098c1b148a03bc38086fd09de184c095402f982a00c400180131ba63b5c7b28ead1b7a096c1de81090492177c60d8a451596304c72e830b00ce00ec37984370d7a08340178c111c8a24241d7808d091a3db41ab80b5006a00c40018c131836177c52280ef0e0213bc309812a806b133c2ea8705182e3eec02a8c19210a15bc7fc8f7b1f06011c6098c190ade0c2c05884af006a184c16c80e90cd9011e01b8613066e0dbc55d8321066201a404a40379836032c09540359822177c60d8a45159603541dc83bb05260434339402f98260c2c60d85df148a011406a80cb04f9004e60d80351825000e60a8003002600dc0178613008d00be0188003002600dc609807b005e30640008050808f306460981bd018e027201bc0bd093a304437b82870baa305c3bd8c1900020c1460981bd00ce) (ReplayFast.packedGroup 5 0x44007800d0616036a000cc19000e305c60a80011825001e0058c19182e0e6c23285bf0b620bb405380170302014460a83ef00c6045406e4005982600140ba8006800b002c03e805b182e16fc18c8c19182a000600582ed014e005c00080e302b201ac0a140039826002c0138f65008e3a6460c80152092000c6e9865d01c2008c7e78c151ef601343468c171f763ab4198803d005600247fc80051832010c00e40059c8a046c285803909ba1af41ee8029078a015428b8045049e004c00c86a3004a0012009c00b182a013460b803d014e12741428041005e17ca004cc190006005460a804d182e00f40158013003a002c0238015183230540268c1700263fe482e833100061a347568fbb1ef6008c7e78e991ba619740709049004e3d94722811b0a1600e426e86bd07ba00a433083c500aa145c022824f0cde11ec004801b004100ae0058c15093a019c2b7803306ce0c2c1cd83ef011d00760058c15002a30640268c17007a011c2df80a70006019c03882f502ee148400e826f04d2059c01f830b0c2d004e00180128053374c722811b1d3200a404540138026002a011c00b0006015c018807100ee01fc02e80350b6e17141858023182e029c0c28c19182a019c2d384530876111c02585a50075008e00a8c19009a3052001cc15002a00c40328003002a1fa43f380790101000e005801500ee00c438782ed1832013460b80a70b7e0004015856f00e20dbc4cf899d066e0b54167807500461f9c2608079006e000c31382b704f1008e60c80150056013460b80010016011c03b80310e1e0bb400a8c19009a305c2b7836f066e0b5431c8179059e267c2df807100da01e401181a100a6000a00ac703182201dc0388031002a01ec02f84bd06de0dca00acc17002a306200ec00b0062306400e806900dd009e0058049009e12240054007804e001a019c027006501c60138070803f009c00f4009804e0022011c027004500d601380348103009c3078c1a80df009c037406d804e01b2034c02700d10196013806480ff009c31e405f804e017a03ec0270dfd01ee013837e80f3009c24d405d804e017202bc02700ad01de013829e80b7009c02d4031804e03ca002d049021e0494018800480d7037c03540438086002a027c04f183100861c4802080270c2c009402f85da005a010c02f000b0014013802080770dbc55a4003800600ea00ac015001500ce0198c14802f000c00b4075800609d201cc50b075a0f9a002c0750071000e002800280eb03fc0134007800e306a038cbc5183501be2cb8c1a80db033c60d406987d2306a032c3d71835017e28c8c1a80bb2c3c60d405b9472)) (q (ReplayFast.packedGroup 1 0xc2c36e86e08003002c0008c150726018c08580dc8003002c00080df000a2b0c609830b00c2007c003842d182a0dbc02c849d0ade02ec01640078016) (ReplayFast.packedGroup 0 0x460c8c1518261614185806700e60c5a000cc191826002c000800301be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008006000008040002000000000000020048000000820040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008006000008040002000000000000020048000000820040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008006000008040002000000000000020048000000820040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 59, 87, 90, 101, 157, 174, 183, 205, 206, 219, 228, 231, 234] 0x49008006000008040002000000000000020048000000820040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
