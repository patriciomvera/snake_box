import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1857032aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23646a899)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc558a7) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe619c32863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x115195) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xde1b43584b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea35462855)) (.fork (leaf 0x19626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7a0d40e815)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bd)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be36c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x10d1d3)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4568ab) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x11518d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x109159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1101d9)) (.fork (leaf 0x13625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1dd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de37c678c7)) (.fork (leaf 0xea1942a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1141f7)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x121812))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4d897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3646a895)) (.fork (leaf 0x19226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1b432845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452835) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1887092ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e638c59873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x10f1bd)) (.fork (leaf 0xee1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619431843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1762b45588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b634c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1171a7) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x118a2f)) (.fork (leaf 0xd219c32829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba354698c5)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b434865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1121df)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45282d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1101c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1121a1) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c63897)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x720dc1a833)) (.fork (leaf 0x1762cc49833) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b5)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a625c49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3646b897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10e195) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19631c61883)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544a855)) (.fork (leaf 0x15623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca19422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15687c)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ae35469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc5388f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d89b)) (.fork (leaf 0xce19431823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0x120890))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x63e)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1131a7) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b2354698c5)) (.fork (leaf 0x18624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(finish h)⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1141d9)) (.fork (leaf 0x13625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17626c4581b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f1ab) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x114a27)) (.fork (leaf 0x1822844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x15a29416825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f85d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1101e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235462895)) (.fork (leaf 0x11e23445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17a2b45288d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c629c51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1111a5) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1161bd)) (.fork (leaf 0xee1bc34867) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d432835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1101f7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2344580d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x19224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd219422825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644a889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131c7)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b9)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6789f)) (.fork (leaf 0x110197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1b435865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235c4b857)) (.fork (leaf 0x11218d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x111195) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3746a855)) (.fork (leaf 0x15623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023f478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c64859)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x185703604)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23646a859)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x2023c470881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xce19431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1aa3144a855)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x1161b1) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bf)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1101a7) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x14624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc568a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1b434865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae34c63857)) (.fork (leaf 0x13e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1111d9)) (.fork (leaf 0x1a625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c23827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1121dd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1161f7)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x121892))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19416825)) (.fork (leaf 0x1762d459833) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1be2844f89b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12222408809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22e44c889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xee19c2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x15629c51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xba15426845)) (.fork (leaf 0x17a2d44a835) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1141bd)) (.fork (leaf 0xd219c31847) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x85)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0xfa1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10d1f7)) (.fork (leaf 0x1762b45582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a25449815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15229c52889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21a433865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba35469855)) (.fork (leaf 0x15224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66891)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110a1f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1111c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d452895) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b7)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043c841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7506a)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10d197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xced96242))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3646b857)) (.fork (leaf 0x10f18d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842c821) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba35462855)) (.fork (leaf 0x19623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e234466851)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b44682d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1568fc)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10e1bd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ae35469853)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238460881)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c658c7)) (.fork (leaf 0xf21d432835) (leaf 0x128820))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1aa324628c3)) (.fork (leaf 0xd618c2582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1161a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235469855)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1101a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x16625c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16e27c4b817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b4558a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x1181ef)) (.fork (leaf 0x1c22844f899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xea1941a825)) (.fork (leaf 0x1e62d459893) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021842f821) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439865) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1a233464851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b45282d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x12e25449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1131a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1a433847) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d42a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10c151) (leaf 0x112a23)) (.fork (leaf 0x1762bc5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a31461845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a453889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1a432845) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1151c7)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2d452895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bb)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61dc39833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2102202402803004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x115197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x122814))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c48821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c69857)) (.fork (leaf 0x11318d) (leaf 0x131832))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59833) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x114195) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1cc32835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a632c61883)) (.fork (leaf 0x104169) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544a855)) (.fork (leaf 0x15626c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92e70d824b1c390c765ca895b18ae256218dcabf17310c6646c8b27152d0c5e24d8bfb09390c560cf82048627266c10243118fba2e72187cb9504160c144708960861b13e427d879486172e4c5a1880c86132e743ea8307965a2c3a0dac1b517210c164b5830392ca082a180c5d312d624ca17fc45105fb159c29342f793ea0bda17dc41307fe0be61b8837304050bde4fc820a85eb2e443cc845109f6134a179c56b0a4d0bc64c0898504090bbe29382db86da0dac10142d786860d1410342d3a02a409211ac2351cf90b4611a8e7a859b08d473c42cb846a39da164c2351ce908ae1158d92858f08ac6c842c58456363a161c22b1b190b061158d8a825b04b46c242bf825a360a15ec12d1b010ade0968d7e856b04b46be422f845e359a159c22f1ac90ac61178d62855f08bc6b042ad845e357a155c00b1aad0aa612b8d08854f095c68342a584ae3412151c2571a050a460708ce6849b093466b428b849a3352127c24f1991096e1278cc6846332e412d823119550a2612d8ca6850f2e3c4724285971e1c7a140cb8b0e1109ee5c7865884f32e2c31b426d97161762026cb8d0099099e5c8879f18561e72132c3670405094e5ca84f7047f0bac19a423d8db61b745d442359ce20004739408f8cae023c5c9422f9ab608446ae412d9af235ec095c12b0e3604b45c9412b82562e42116cd6917aa35aa115cd8704323622114cd491a8e2f3c691400b801634dc6a2400b84ca08b412b8d0b047633f41298ced049a337411f822b045e08d411e82290016408c8108c6c8017002c63d42298452322211ec23d192508d611a8ca0845f08bc658422b8456330211fc23f199d08b612b823b01c209341278d1f1a42343c6848cf919f633c46748cd71992099c118822d195232ac6528c9901c6325a133ccb90d7232d2132c257047603846998d351a46098c68d8d0919f6339c66f8bc519c1098e6918d0d179a343a12dc25b192a083464b425b845a326212bccff0426340211dc0e104a633aa070c25704b608ec118822d197632f465a8ca91956329464c80e1192d096e1278cca84af093466c425384a6093c11f8ccc84a7093466d424f9986000c662424d99a2083c669423f845608ec65f422b845e08ac657422f846a08bc64f4235847a08d4648423d847a08fc810901f18d508fe0058c78847b08a4643423b845608c4656422b845e08ac64e422f846a08bc6474235846a08ec80f901d18d108ee0058c76846b08a46424231845608b464d422b845e08ac646422f845e08c480e901b18cd08c60058c74845f08a4641422d8456322c116822f2032405c631422f801631c2116c22918fd08ae115822d20364064632422d801631ca115cc8104532e3463e400b971231ba004c0091842002a112c009183e002a111c009183a002a110c0091836002a10fc0091822002a003c00917e2002a002c0051772001a10cc005176e001a109c005176a001a001c0051766001a000c0011762000a108c001175e000a107c001175a000a106c0011756000a105cb8f17162e92103cb8d17122e8a102cb8b171e2e82101cb89171a2e7a100c00b170600220ffc00b16f600220fecb71001507ee5ab800a83df2d5400541db95be002a0e5ca7100150726537800a838b29b400541bd9206001a0ddc901000d06ce47f8006836323f400341af91f6001a0d6c8f7000d06ae47a8006835323cc00341a191e2001a0cfc8bf00050676459800a831b22bc00541899156002a0c3c73d000d060e39d800683031ce4003417f8e6e001a0bec735000d05e6399800682ef1cc400341758e5e001a0b9c72d000d05c6395800682df1bdc00141638dea000a0afc6ef0005054e3768002828b1bac00141438ce6001a0a0c671000d04fe3378006827b19b4003413b8cd6001a09cc669000d04de3338006826b199400341338cc6001a098c661000d04be30d80028247185c001411d8c2a000a08bc6130005045630880028227183c001410f8c16001a086c609000d042e30380068203181400340ff8c06001a07ec601000d03ee2ff800681f317f400340f78bf6001a07ac5f9000d03ce2e1800281e3170400140e98b76000a073c5b90005038e2db800281c316d400140d1800e16cc00240cf800e16c400240c9800e16bc00240c7800e16b400240c5800e16ac00240c1800e16a400240bf8006169c00040bd8006169400040bb8006168c00040a38006168400040a18006167c000409f8012166c005409d80121664005409b8afe002204cc5090011025e1808004812b0bfc002409385fa0012048c2fb0009022617c8004810f0bd4002408385de0012040c2b7000101fe159800080f70aac0044079854e002203ac2a5001101ce0a1800480df04fc002406d82760012035c139000901a609a800480cf04cc002406582020002031c0fd0001018607c800080bf03dc000405d8142001202dc0990009016604b800480af024c002405581220012029c06d0001010e03080048083016c002403980b20012016c057000900ae02a8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xdb450b84028863000421844fd96ce0d2a212c20f08490e3e108838e80e3083c046807087c3083c1f0437d86da0df21b0c20f06c10d4e1a98b9486df2e741b782f285ff0bfc5ce44ed8f6207446a48d470db2039422c44c989922e6a02ec05700ba0eda275c19317a20652272c52d17390d661ac8b94814b084c05244e38f322e42270c79f1721137e2968b9c89bb149c5ce44d98a5e2e7226bc815172513464088b92899f204c5c944cd800e22d2265c79b1721131e00088c28443088457044c595322e62261c95917290896112858a898327245cb42b980020ae213dc08f04f512fe4e58b96843f087c53944bd92c22e52259c95b172912b64ae8b9482070844081402f841a00ba0dbc1b71721051e10c8146895713445cd44a989962e6a253c4cf173512962668b9a8947084437c4237846e2e4a11cc239172512862698b9a89272a745cc4491953e2e62247c22516e50cfe19f8b94866b0cd45ca448d96222e72245cb15173912265868b9c890f2a545cc4485962e2e72241cb13173912065878b9c856314a45ce42a5841e1872004c0090b2d093e15882a51aa2354c1148d371a76349c12780b19a1a02c468742a59a6e0a9223fc863188e219a115c573025208aa23ec417146e100223dcdc90f56372a18cc319173111e6004859688ef083448585f10b8911d65008a09175111ce2688b9a888f111c65b42a5854a34fa21ec43d1fd111c621e8fe6887310e46714433886633ca237c15502b60992236cb9711b229244e3446b8f2e2e42234cb97082e119e46c89ce868f3b8c1a38ee488cb386c4108e1c88c73cb44fd8f2e88c3386c4138e1c88b72e4444f85e70f3d11663dc81d904160014103444f9cae228c72a444d9c5238ac70d8e1d1c1e2fbc703444b9dc625b4772444994062ea2216c80d17250fc61fe8bcb080d0dae44f886086971a34430430b85d6127a17ec305085a082a0dcc1b917210aae4c18987054f0bf45ce42919726195418542638b9624ba12bc6550d7908ee1b58b9c845f046413f8190845b03f4086892c8457140c1f8412d841a1712070c98d1312081205bcee306963b92005c22d089208ac096824d1aee08bc15382910016038411d82571aae356413182ab1a1a351c05b8cde8557339c67d82ab1a1e35243588cf08557342467b8d071a3a34bc69b8d4085230a4468b82ab045234aa153c2ab04520a9c6978d4300163562224c15d1b4108b66d98db1089208b46d14449849a35cc15f82c7056705746cf424d856611241528d43049a0a9c69844499aaa0a9469b8d3e854b09346968d2b04c6093e1188d12849b08c41488d1884630a94224844b049a093c2238230889710e46724449886633d2223c447196617dc65a4447972a111c65a85f51965111e5c88cb5009632ca222ce63000e3992221ce9d000a3a7a220cf5b06da3d7221fcb991f762b047dc443d9fca0fbc7f1443ba00a089480342a9a01a002480742a7852234741548433047633e2148c2a7087610e4148443b886633da21cccdf010a33820aecd951b2e05745cd44379d220bb47474435823e06fc0dc425f9c36097c70e443399de023c678443185ca0ae2217c8d7139d10b64698936884f29145208ba8884b264c313861c88432e645ca88d7153e06b40dd895a883f2e4c32486bf027e204a20ecf9f09623e8220dcb910f3205cc087820a88332e5c2078c5b1399104609b81410d7d103e4e28b9682e72e441e281730f3110365c888a50e320f121fdcf2d1e5e282c5cb428597220f143cc812b02e60a121fbcb9d161a316c58a426586c609921f7c3ef17310fd62958b9c87e7227c35e43f185d612520b8cb9102e205e43cb43ef965615145ce43ed8d8204cc1f5c6cd041507860ef81e104050f9e5cd84e902aa132a1f2c14f022206fc0cb43e38486044410e4233824e08ca1f0c1e100e10f7e0e4818d03fa2ea2053c0a70156080a1eec45f08ba080a1edc4db09ce2e9a1eacb9506da0cfa1e8c97712fa082a1e6cb9711b228dc4c58b27079504ce36081330d790f2e4e38b9687932a5c5cc43c7848a081a10dca07141a082a10bc2171782086a1e2c79517210f0e17183d307690d5e2b5835684a3386c1288e1c8627267418943c1921e08121d8c87b07610ee644d87dd10cd0ec63a18679113e0d121d6cbd9036d0eae4168ba88753373c6f243a79c36092470e43a594ba28ca1d0cc290d8d0e7e3a1886a873b2e6c228839b89ee0e321ccc9cf172d0e4e5cd8451072313e41c6433b96760cea1c7c6fd0df10e362648b9a871704c409c86c287133f341108fce870f2cec5a08326870b2c446278b1687073c1c78c43819ece087c7b443759fde0dd21bfc8d917310df652e837b86ca0ff21bcc4510a4d0dde40b8b928447088c7fc437584463fda1b6ca6508622e521b5c52f17d6149a190c13d0642082a1a1ca650be60d0a1b0c6770c390c8619081b312590c8609e832086bf082c1828907118a24ca1aec7a50f522ea21adcad109910d664b18c2b12c10d5e0f1853086ab24bc62b892c84473fcc1118ff486a72464491895c86a31f9c3f28204868b2194627886a86871af461b86be867b227c33c86bc86772d045d4433998120ffa19bc12f04090cae5c98817189a203a193c96712d22ea2192c141060a082c0d7892c8647238c4ac4321835e082a18fc1bd0415) (ReplayFast.packedGroup 6 0x82c17b88e113e1196678a86579e4a3cda329cf371e8d193627b84a08c8f01240a6464381fa03d435f464191aa24ca180cabf060118f62ab8f7b0c6a3e2431ccf971f4d18de0b28b908c6b1104219822308e20acc1ba82c68c6700fc1aa462d903a082a315c297174d18966fc8e0e8b6b16d45cd4623926231444994613973613e430946218c5e274230fca610caa17cc35e461d879205fc248461b8b8e04b20c3c18702ee135a30cc6c718661b0230bc8d9020324bc08089368c2b2e5c46c8b37079518463088b9a8c272e6c0b2838c8c230594280838c8c1f2e5c59b846c8c1b21d41cf460b89ba15ac5c94609815202b41014239846e2f6411c4607840a179409646059726135c26787170c920c12301c5650aea1222195c495076604ac047832a8c030bb44f583b28bff13ec2524327829e0e42077c30510520c9a076c0ef01da2e9a2fec75102b221821facb27173a0fbc0f183f48bf7218462288668bf3172409645e58e9e1d3410245e18b6a2e442efc751095117660aa82028baf023c35e44c397222b343d484e285270a4c13541a9898612b40d4841a8b9f0e4c5c845cd8e921d1c10245c58b9604b22e1c109024a040a2d0c367015216822e0cb93048a022c11b45bf97322cdc46c84c48b7b2e64248849311aa1c1410545bb919a131a2d1c0af0b4516e613980af03ba09aa2dbc45708a22e6459484808077070c01d84ea875b2e441d681b48b3b02b42ce45b589522f8c25045b3912621c41a245b1811e19441db414d806602b40a6802e8b5f0ba415c45ad91362e4a2d5cb9d0ad613740fc81f7040516a60a5815110c1169e0c78bdf032116960df81c3040d168e1498275029609aa2d0c08d07c301dc1f0459f84fe04240c8459d806a059c017459b8d0a0a922ccca49172d165e53a8a7704090c9e19388230609165653a859391c6131a2c8cf391e423c24788458f972e28dc1e5458d8e8621d4434458b8efa1d9443445898ae6049c24a42a385463c8a2c3cf0d1e4516167868f1e8a4b3ba477f45239d7a3b4a222cebd1db1110e22284428a3f388471a451d9c4238ea28dc2c11c1514666fa8e0a889f37d470842b5856a37920aec15d1b8110de6d38dc0859305746dd42bd9b4e36ea151c2a30a4a3c3a151c2a30a463c02151c2a30a3e3baa151c2a3089e3b52151c43705460af41648e86886f10dc75f42a38a2a0a8c28e8e4c8a2b111c28d8e36888f10fc28c8e22887f0b0428a8e0c85830b042238df685830ad421f8de6856b0ab41608dd0855b057415a8dbc82bb0ab40ae8da88b070db453344598f62074422c45818e9e227c34488608aff29ac32f457d94d617822bdcad511d915e656a85de8aef2b54392456f969e284a2b4cb4f0e19158e5a7863c8ac32dac5a6452996d62ad221ecb6b142110ee5b586e688732dac32e42a196d218e214fc2a1053d0146150805085ab161c16a4231846214a2144c2311a760a2421d8d4e855b08c415684391a790e261c4843c8883110421e455f9f3a3eb22aecf9b1f59156e7ce8faa8aaf3e6c7d545559efa3e3a2a9cf7d1f1915467a582d08a9f3cac79e454d9e523cf22a5cf2b1e7515267948f3a8a8f3c1c78d45459dbe3bd22a1cee11de9150676f8ef68a7f3b8477b453d85963b2211ace41046914e672182348a6f386471645339c2e38b2297ce191c5d14b66f68e008017002c6ee452b8016376a294cd3b055908c629482311a2914a66888d2885533ff415442c79ff60aa215fcffd20010ace7fd9000849b09346e2428b849a370a005c24d0016371a127c28b1b55093629482b3058e0afc127824d1ae914a61458dae8a4f0a2c6d642a99ffe0aa2111cff1044510f67ef843c88e33f6c23843899f6e0e22220cfb5071110ce7d9843285a33d6416842cd9eae0b321c0cf55070211047b0438187023db2292cefd0a473b9c28fced1089f10dc75d42cb9d1a0b2a162ce8b05890b0e74482c288873a1415e44378592113c2218e83086e3a4a221c4431d41113e7558eae846b394c11a42b79ca20ada157ce4f055d111672582a28593147416484451c92113c72c4445888a399a28ece330a37387c28cce090a2b37cc223cde3087f3734160cdb9056b05746d242ad9a9a0a220aec43b02ba0b0415a8d6d1a960ab20aec15d1b3110ee69c84399a22349212dcca504b50b4e651825a85530b4c154843b20150aa6154901285a70b4c21c843b201110e6154901087130e247e5843f1f810e261c48fd4886710cc7e4843f1f7d10ce1c48fd285a30b442208f6485a30e047b842cd859a11047b142cd87023dba165c2cb059a10dc74d42cd88863aa2165ceab1d6d0b1616282cb086e3a62165c4431d4d0b167558eb485870b0c16284371d2d0b162218ea485873aac75942bd857a0b0c21b8e948587110c75142bd9d563ac211ac235057a113c73042bd888a39ba15bc2d1056e113c72f42b7888a39b2157c2cd055e113c72e42af888a39aa151c2cb0546113c72d42a3888a39a2145c28b058a093c6b882bc851705746ce428985120b0c15b82af1add0a260ae8d9a84b70a8c21984390516096c14484468a273f0c27d8fc48a2329dc37f87d509450bbe5ce856505dd143e5ce856b05dd11267968f2f07f61122286cb97164e11a2285c20f0c461872217cb9713fe10ba284c89f0695141e2b2830a8a0b))) (q (ReplayFast.packedGroup 6 0x2ce05980b48f672e5c10d87b70f66112236dc0bd0db5046e13980af02ca0a4a082c105023519b644f866c8e8b10a4202472b8e562e6a334c6691725198e21486628c0315d430045cf8e861d2c2e74327864e2e6a2f0c5e11735182e3e88b9d0fa61f143054595932e16522e1c7cf0c52166a0a4c1490b85134e27d84d2833f266c0cf44778b9611da25fcf9f1f4210743a240ab897e2e5a022c0ab008909e60428278859f1d745c482ce886f111c21b48159686120a409c45310231154101480f8fa21202406cb271739202e2cb848c9003114c17342cd9e8e0b323fec5f307891f1e024802e89471c643e384a28ff32e4444c81a8816b02d410147f593062e72251c6ff09451fc63d384ca8fdf042c07b84e08fdb149c2a945f5855a0ad41d486b31b69012e02585f517211d8679983818ec23d0c1c047eb954e3e8211cc23917250b4e3d382d28fd3226c436472f8042007c330455f9efe3e147cc855f0882088c37a837508e21cbc21947d99e4a194e32982cc8faf112c5ca47d59dc6300c77243a387463c723e4c743113221a21e0c91107811f0e5ce82b11816137a3e0c5f309591efe52e86bc8f7b218461c886889a3133c62084d08f572e4c70284650f47383c712443589f2126c5fd878e84a310d45c8424b84a2092c5d343c784860f1a24ec03d04fe034a043c495010e1272381cb990e060f22272cb9d0ace078c27244619c363874230883117511136715844d1c0a383a3cfc4530b5d029e10180a7005d0a26144869104151d1625b8ba688ef1d1423b4233972615cc11941d784ea064a0e9c1d303ae2e9a3cecf371f4e3d1c7cb82cd0f371d7c7c4479982aa1e0a3cbc879157a123a3cac4f909291e3e27c849c8b1f02142c7478b8232121a3c3c78717311e0e27487828f131bbc00182068f0f131461f84908f0b000c1e982068f0700f40c8433780de12620cfca75121e16ea08dc11b02aa040a078c0f1033e0cda3bfcb9508963bb23bec937020206cc105405b81aa016c06b4777973a07d417946cb9b92372c0e881d9040d0fae36583ea80db064403681928eeb1b0461886c48edb17cc3604107820e046c08145f7812e081a025c04b0bee2e523b5cd370451171634487490bde171237ccb91023e06fc0db46f78432082a36dc5970b7518d65cb86db0981144e2898f990abe1cbc31a466d8cf221aa31ec5130cda1be47798f051dda18f2127c6f71b6e2e446d186b3049e36fc6e945518a2618d2293c66d0aa10e063368380888f1bdc29344438cd6110a161c66b0585096e37b825b088e38ea162c66b058914f6335853c85171bdc14547678dee093a0aec25b0dee0572126c6f70499146e37b825b0a3510fe37b825b087d0b2612d86f70591145637b825b0a291d9612d86f7088e38d215ac6f704b60ad2156c6f704b60ab2114c6f704b608a2160c6f704b60b04708452d801614b2151c6f70cd6096c15144418a2611021c4c513071110ce28984328aab1be42aa45538df2154a166c66d05990b463368f4d05a11d8637c8f788ebf1be47bd475d91b62e5a3adc12702051d66101826505d20eca3abc15917351d565cb82050e7a232c1e54753874e38a239fc42907f9036e06d8bbb01b112fe2608c51097d1cf64c8899304091cee3ed87e90c151ce65cd850102ce0e3239bce1b04ba387239acb9d0fba2d0c24446038c0615cc3ee8b928e671f741dc889b188a2182398cb91113e1382397cfa91f223e52396cf9f0dde3e82395c4e902b21ca62548c1709490b5e16b82e1067d1c9604283ca8e472e6c274814f094d1c8603e824504391c7e43288690d120d4238ec3470e373b5c75c8ec08e1f0db4203470d920e242c102470986c63024304847c8e03104c19cc339080114ae5cc8b2711a20f22005c6f70a56002c3598db480170a2c00546f997363dcc22b8f748def35a408c8d6a8a27144c5cd466b8cd62e5a37ad00305511bce23d8da28de30bac0abc4f7092901160ab86e680630114018802e8ddf2ac4557820a8ddb108c20446eb86da296c1de468b822a038c10246878d0e1a2c10246e7806600ba07cc0f902161afa2dec6c301ee1af20ddcb99041616f446a81bb126d1b765a1857507791b6e61683988daf1b2c32486c289ab13e426a43618c9e0d8236acac117310b9e17382b882eb05d423546d18dae1b545d446cf88520fc2320c3050c82082a366cb910f461c5c1334667860a199a31ecf031e2e3c9431e46c9860a082c46a89368ccb199449b46bb89f612b21a4c349040d0b4e3d1820a827304e409886be8513386c4158e1c8463193c2164229846208a4144425b85a600fc12d405d9d823b5a020c0d901aa017402082068d733e7c5588fa08d6b036402080d48d6737240e38dca8d633cb41ec8f2e877f15cc17583b3181e0efa354c49917f2127234fcf851f291a566e487b91b951a4e6f88df88d23386c4178e1c84373cb410d8f2e8d07050c09d84be8cff133c0ba842c8cf70e6409e83ca8cef0ba424a41f39196131a0f8c1f103e6080a33ac1e703d2080a339c5e9095919c61ad846a8cdf37243d88dca8cdb3d3c2cc8f508cd739fc46d8e808cd32d0c32a829102ea133a31ec54f0b2215447a38553059a18f2333c20b05fa234c332cc251269198e5ca836d0be612b2330cd491a8e197e07280eb040d197625182048cb7) (q (ReplayFast.packedGroup 6 0x21b40028288933f37246e586cb04261ec24cecf1d1c261a4c71e88bf016a383c71285431db638e477882af12423b042a3863d9dae18f24cdcdfb122738143d58e0f1225265641b8ec08bef38e415743bd875237ec70742e5877a01642fb404d8096013215cc2e50571145628a84428c7318e42a8498f95120e624c6c5d1126126265c888990d99261e46c8b270cf505be7cf816f1f4122264448b9092fb17ac271497b837a0e624bcc83d040a17bc09644318862080a4bbc20512eb19442e14973868e3ae24b1c415174d25862918524834306ac0d0839892bf27e405548c588462312407cb9d165a203a4aeca610caa1b0a179c36505e524f66da893d1721256e5268a3907fd24f6164893c92b317c40964951851a09aa2c9c8d10b25206e318881a92931ac410389439e5a0f4c797493d87521bcc05847859e5a3cbc3588785043522363138360909323641e547b18f621ee410546d7821221221f5c0cf01920fac3638c290dad21b670d82591c39040e084810290c70d9411d418181fe138a07bc0f70216138a0bac18102e91f7e13283fc8e7f0da44c5873e8eab291c3aa47659e5a0f3c7974471972217cc206443185b610c21bac47106e91bd61b286ce8d030a0c13888628beb21b437a451390da0b2c289888c81631f7c05885f4846b1a0443682348abf21b42af463d8d0221b431e455190da1542292c6810a49096e05887df04b5151e340854687071a041c1415d8162057228dc0b10fbe146a21fc0b10fbe10fa164c0b10591145605887df0a2919ae05887df0ec90ad605887df05690ab605882ac845302c411443a98fbe0ea2160c7df01620b02296c7df0a59002e3ef800b1bda380a151c6810fbe02c433582a2844721b4111437590da0dd249dc6811e0524ae3ef8dea924f1f7c6f449218d023c1240dca470c290e861d086c2833706fc0cd46af973a13645f682b08c5b19e41f586ae8b47206c31641f183e2168a377c3a71c0905be45382130ddd057e0af816f079118363e6860c83db2e7411d81ed05b524560038ba69227389c6f88518921b2c9c5cb4905914e125a43fc57310fd240e37f881e920317cc09981a884ab09545d345e38bc6186a28ec51d055d23fe09583c491fb2e74594880e91f729743b648f980e601bc0cc48df91b2237a47bcecd0faa3b3a436cfeb0aea3fb2226ce1508990f4618283d1172a13dc1758429067d09762f2889f10d9096612e8259040d1f7e6ef81e51bc11d4e5c98e071c261d4a0f2c7df03ca2e4a47ac0af08260ffa479c79b1f2d23c64898915040917660ad85d891df148c476c51f08850eee1dd8bc9077923ae13f872091d335246a386e30dc22ea2473c6d509491dae058876a91cb37ec707889091c702d476d47cf972e291c318840e811b080c04683b28f9b1f343e7820491c32e5c20083fd14920da41cc48df972e28dc1cc48dd89d2129246dc0ed0d81233e0b282929197021426048c985ee274c4ec85bc918f04641e442f982c2059c17c48c58816100237bc3d3140e1bda461c03f007a24d2460c87708fd20de1578e251c710ade0c1846a855f19ac15742358cd614bc70a82351c5214f471e8545056e0e0c05a85491db61fb477885571e0a20dc2a844438cd6110a45fc66b056d14e63358538917b19ac11a435985d60d6245dc17708d50ede2b9808b076d1bde37b82068d7713dc35d48b9973613dc1c648b785d6141c0358494916b2e5452e81a891671c64288479582561c643ca8b9080b30ef402c83b2916315942ba848a915f09c41494307973a262c18346f59e223c9c2a787ed0aae110411186f506ea11c42198fa71f2e1e6c1668f370b2222b62318f1c8d2738a422684650d2522ae5ce87dd16ca2d0424148a9860a0bf42e98622827b04f44da89b10ef9229e25c84bb040d115e22b8b9a914317b42fc47f1972217ac3f8489d973613a40ac84a8912f2e442f9889f02e5224e77189731dc922461d38e24911b3dfc7c24789973613a42f0461f89761e221a4c8a50c3d02de7718ee5016e0d22326cb9b0c9a2f841ce488b90e221f45d448898bd61e9c271478989721e22443c15709ee2216035849e8aa7154c15e48838ca21af23a0c0a101761d0437e871910950e3e53b838e90ff04a43ca4241848e09045d3433782420cda432cee307a23b92335ce4705063912126c66b049a21346df424d849a375a426cdc91b9636dc5f38db48d033bec1b48ef88bf31a042fc484b8b2e197236cc6d90dbe082a424c1df08aa1d6a423c03f04fe0662422c8a304d607742d6483f91321d4443042dd85ba0ae2326c4510c99124e5cc84c518a6124a41ec6850d12081241dca2f07fd20e60b2826a906f3c547d38f251f2e3cdc166879a906b368c21b8dd31baa1acc419cdb505790a4e0ee829290630e04417cf331e6a118c78e8584905b02bc380482988a61154059482193162082413ce1b04b23872411cb9910432c9c2aa453791362182297c5370a5e386c70e8e131c0e2fbc702481f97322ca41e44817946e262c51947d384e607ac13544e587de2c9c272475f86da29741d982e5172915565ce8481189a12122a9cd37016208a2293c5270aa90b46168855485870b442a942af855e0b0a145c28b1bad19ae1268dd88aab1d7c2aa42cb8ebe3e2a162c2c50cd60b2c76547b7858a3b1a05ac2c51d89) (ReplayFast.packedGroup 6 0x15a4140468b8512000c436437796c221e443442a98c920dda111c223055101d603a8b988c5f102c376460b8f7211aa2fcc3ef165a1aba07ac0f5126901d65cd84f91736305c03a45b18c9e1af22d5cb3712bd08ce2748232879f1474509825a865f17cc099430d913e1d342f2883d110508ce01e832e83ef17c42fc41378bb212a203acb9b09ee2e5427a84ef0c5e294c1b2856b07ea2e4446c8a73173613dc5ca8365172201d444f813680eb01d45cd862f14a613dc5ca84f509de0d942b583f51722236427d889914ce09fc43183570dae168429d85350f3e0fc4304820306da0ce40ad80330be607dc5c88b950be62c9c46c8a471372228433d85970ff507de524846d095229b43fd872506fe29dc53a80dd0d16236a03acb9b0c5e294c27b8b9509ea13bc1b2856b07ea2e4446c84fb0f3e0fc41b685f3063a29e4483807509ee2e54483889f0be623640ad80ad09520ce436a846d0c521c342f286ff14de0c3203ac07502aa1824101833903f229c403840758952139c36a83650b560bb45c883f1113e17cc1b6860b079e227c2b5874d0bca20f410786290b86175c10180ab0b6207dc093807504650f3e44b84e3079e18244f281f70eb62bfc4fb43cf867229240d083cf06fd29e65c8889f172a17cc1b6866303520f442ef87050daa22ea539c27f03c6218c1ab86d70b4214ec29a879f07e21824101836d08460ce4106815b006609042f9889f149211b4254837f0e4a1b54352821d01ba231c46d86850b2d29c6042846c879f03fc1054075879e01d411b4a6f82c60f2245dc487030622ea317ca53173629ba09bcb3711b218bc33d860f015604dc0a085f30d8e1afc347850492bf18bc4af4a6f89f613dc4318b2717262e541b28a670fba2e4444c83f106da198c2f98a6d060a1fec38b817515ee135a536c411027202aa533cb9111320fc41b685f314ce193c34286bc94cf2e442f9890714cd1df633d877d073129ae0ba84d68ff72e4444c84ad07a21fea533c70d0bca10321d2c68d0749263e5c8889f131d29963db8eda8cb33bc432c4a5f956e0cea52cc1a1041510c61ee84308c4327e4310465d8bca1972529cb9b09ee2e5451b890914a62d9c3468a5d1465294e5cd8c1710c5040e0aa810294a306ac10546db8db61792527c6d509d212441e4817f0ef91b5e0aa86d68ff72e4438b817108d6060c24947c387de2c9c3e145a3850609d452742c78f8a168c3fd42b187de2c9c15842b385660b1a21ec43d141d293e3e2889910d502ce05988ae85df189c1e541ed8aca07b417740f781ee082a526c183090d1eae3d585f68f5f352436c8d468f5b1eb43d78ba8949721dc3364a4384520af251ecedb14773bc449540979db63bc42a38549012d277e01e841301a903b66a480ed1a8d025e76b892b13823c944ef406b9726025c1e3806b040d025e04b82df0769278e06e80d7010a183a4e2cdf11bf2113c4f149c39e4e3cda0eacdc903aa372a12fcdf1087e23b4377866a84ab386c70e825f04a924864e18dc88e833e7c30f8fa086e337243d88dca85cf0dc41734539817e1f843a042c58a720b1245ec8bd058914f629c853c857f22f429e422384460afa159c2230565151e4908546930f248478b492b92423c52145c28b12550936126892a917f38fc45f49279baa249a17ac6d505e91a1e48486868e771f9c39d41df83be2712424c849172d26064c38b968b2726042c948e5806e03ac06e48a18e9e22821bfc4e90daa0dfc1aa482190422e723afca5b0ebd1b6e05186da8237077408d481b90362e5a2e2c90b0b89041622a8104850f0bb4143428182320a02157c2af1335147e472899a8887147c2214a3982660c12505cd491a8e282c3304a31913616f2457c14b115d19ae33584429453389428e46539e4e194a157ca2911c9096e12d82ae8c73155c31c4a2f8752113a516c519133e0ea228fc51b074e147a4c7c5ed07892456543898e8cb3248432c82cc8ecb1d9448a8448832b065c5dd8194849f093c4934835906a249a49dceef1275272e33c889b139528ae44c87bc9453284c712432f88260cba322cd491a8e19143304537907a14da50ec64f0b8528665968b9c933b112c4ce4a1388ca381a4f9c9f3088528464fe8b371731282e00286d893fb06644fbc119079122464488b928697226c1a549f585963e5a4f9c9ad0a3d26fe6d18b911b6e1acc4df477f92761f543bf49eb9dae27024f4c89b13cb1a3c057886093c7266c1d38e248d0f2974343881693c33cb479783cf879e0f5c5d3463d972a3b34225863c90c72e742b2886286870d0c5ca45139e42144a4efcf371e220b3479082d10a271d8428949cf9c7a22fa4e6cf9f114e3e824e5c7c510ee219a37bc3d90ded27266e98926811b099404649c78b82229a2fac5350a61157e7bf8f1d1e4a153c3f68b991e22164479082cd1efe17d43cd8f9f1f421ae42af84bb0f0a1d824e2c1090eb5270e22c8dca93833bb449d41d7807a075a322c2190db1142e322850a937f0af41d449bd86ca1b3a4ddc03f007a24ba0e9cf2d1e5e25241eb83cf03a526e63ed888c93670ea46fd49af913e1ff24d6c3a90a3101ae035823691df3cb479786b10ded0fae32483ea8a4b23bc29249ab9d863b5a37bca0d0ded23fe47f8236934f146447649a59e42268e776893b1e21212659388489343)))) (q (q (ReplayFast.packedGroup 6 0x3ebc22b8f9109f2184422a8893094a182436a84db09ce0ce41e4849114920dfc0bf8119118a3c2475c844b1e7e2e443598da30ece36dc6df89c90ae61dac4df8dfb0b5a08d20bfc6090672292475c844b11b22e440a78f091b461d9c126800b17221acc6db8dbf139237fc2978b931c0a384c349853d0a8a0e0c08c8609118a0ce47c88fd71e3a3cfc42381c1037e070c4a485490fda05fc1b483f11a6e10ac11484bf137e155c4cd8551117e092a0bfcda30ece09340058b910d6636dc6df89c91bfe14bc5c98e051c261a4c29e854502fe3c247eb8f1d0796143435287f7037a348c3d7876b137e266c45f80b5012e3b0469b825a84973e9c05a86591f2d08d61258da30ece09345c886b31b6e36fc4e48dff001622bc4238e31038212fc4f082348a3f2e445cd814f0a02191c367838d08aa09921d1cb911736053c5b383a30a02191c1c6845504ca1b3a1d1c50717222e6c0a78b67189e0e4c5ca844b1d9a260c5c88b9b1f5e368c3b3824d00161acc6db8dbf139237fc2978fd709f20c9c30884551126115c3048eb9091a2d0c5c98e070ea614f42a2876b137e147c45f80b507463b042fb811b1c610e8e5ca844b1d9a118c79f86ef149211f41ff83a3012e3c22377cb9911b2276c1cc45938e1a164a335c3c9092205fc17e463d9d9a1edc31e46119736114c19345ad88560a64004459d818e174431643cf887e0f3a2c7ce070cd51486530864b13e1141e5938b9888131a142fd43a9904a03ba1c7ceb914a50d061c4837505650c6e3ee848884b71dac2238dbf13920af41d489c51be210fc12d86ef0a390be634780af06890b9e4138a0a84c72e7459385970901066e1a88480819b053c274803d04fe04440cd402f85ce115c5cc80cd005e1ce4209826317261154229852084c7208413142e7973200bc06682e704562e4a173c413173a1ce4131868d0c221cca131cb9d105a098c39983690d1e1d1215cc27f13bd0a9e1c18548819b00bc066845d08be0a9a066c02f019a10a41b2841308120ae4054859c854f10a41b2858e84c72e7439987950d121772017cb99157e00bc51b88d904c61ce42808429054e115c1738451054d0b9e5ce8821164e15043c38481090a07941a885750636067c023893e854f2e64280874b05ce0a9c01742e7973a15045ce873904562e4c3ee838e854f0d942148b99157e28dc46c82630a02141c45b82eb0aca0a9c172804706810a9e06682e70a021d2c4bf8a3717322afc46c87390d1a296c5198611071a167448785ad05f2083c158820502be1bf41a582a7172500be5cc88d915021b3c1b18455005d2a06367836306ce1672247c87d091d271e30483fe8c570a3c315473995021ce404089c7173a2d9c22a8b9911b200ba39cca810a021ce41c6816104c92a166a486e11a8d2a064e38b9d16ce1b3a4e3c9c716ce2a024e3c3650d9d25de1b6840685c30b84103481197322afc3838318896f2e743e88b67060d0c6e5c982eb0252271c24b40cd92ee0334542831b00fe2e4c2d0816708ae1d745ce8b99164e1e1c280857305d6115409484b70c12125c408820d006212ec10386fd0b821cf40f28480950b03345ce8b6712ee01fc3ae8455005d0c6e0668b9d0fba25dc22b8b99164e0c6c0668b9d12ee115403f875d16ce00ba18dc541090100be21486090d9e1c0419c836704ca105c0b38049005e0c6c129803f06a91b163628c3b0d7d14862d0852104051e5634287328bab291c2ea83548bbb2e7459385dc824b0494132438f85d62e74593838f0aaa184453a8536871f0e3c53b88b10f291bf65cc8abf0dfa29dc18c49778a02053c1c64815973a1f7440a478f82521e3a408c09112ed12de03f8810891f291424744b1896e12c45d349118d1a296c48849778106125a488c3c1102d123e5b08b23091d098e488826290f721ec33c83448b1f1824209840885e30bc44bb416782ce163a541c6b3139122de2b288b692db3ebc2194341866a0d04484896d126d1fae3f58f9e9503114443140cd88a20334431493f85da24fc19a49718aca1bc246ec0eb0dc9224e0a788dc8f8f174c49645ad83ca078c2d685fa8f4737e43d185f684af226c12b474b8e960e322cec5010e720e342c7c16104051486024859c819b26f45b380cd17261f7422885cf0c220d2a28bc429081103364de85410eba078c5cc8b27157e163c449845700fe148422f85170632182408c8707042a10a42d0840907ba03340b387c6912714040a7838c8a83262c1b486ce81e703cc0a9873c85133b345ca85450a823b8c77288931db625c405a828914ff389445f45af8b5e080a53ec145079128f605a8a3c8cb31e6c76d86588c7b3b6c31e47158e2a1bec4254a7b818a1c14163463d9e3a18f206bc03d0826035a357cf211d861aba53cc40b0846100a539c675107113ee27d8b9a94e3228c0994a6f9de2151a2c2cf090b09097e476846504bd299e12f851b08ca23b252fc8d9173118f65ca8eb908963b0477885470c7926767668b951c0a2e4c75c899c925f2364497493991b224e23c1c27f0f0524fe484893f126d294e5ca8ecd08962582509c69113ef1cdc49048db900a1af23b2cf2f07ae1d9243ccb910be6103429b47fb88261d121a3cb951d9e0d1c4f547bf8786081a3adcabd14bd1bb62f987be8d5f3b5c4d145dd8b2e15522b4c5dd090e) (q (ReplayFast.packedGroup 6 0x2a4a256c91b124a12b24b8c45112e12b6e40986f090572e6437f85be8fe3222462087f0849320ac1248b9294073cb45018f2e95b32e6c5ce81e305fd13c67678b950a7e15144b980b4846b13c411a423f972a10a411f4ad7829e00f42748893034e064a56ac457064d12962ec84a493f32e446da847b15a526be3ac89ce8a4327e4290493d935e2e42498c4ef09ea2e9a440c93d0a3121ce2e38930905321cc4408ba884d320a41348b9b09ee0e32414c8291735296e01c820692070b9424f454392062e6229fc53f0a8623dc76d498d86da29741b283f0857b1dac15e43ab90ee18c459b8a5a83ff1d3420640ef92d2259c0ff83ab01dd129e5cd84e9094d1b26182898d0d91071e0e387a0912322442fb4833845220ca569cdbf139116c641e85b10409126e05080bb017e1f9424d4a9b89f6277a47fcb970732292454d4239847223fa568c08507992b3e27d84f917221d0c271428d851a0a545d3478f8f1e0fcc24c812b158d2b2e2f98a63159e0c72562cb9d172e2cb4562846c95931b5c101432386462e52563c4fb09ee1ff45ca4ac58c52098a191ca6106460bc2401c89f073d132e271880309952b0e7098e28955700e41724aa5954a2aac5d449a7927a269a4f5cb951d9a112c4f542539036348a013c813004e094a560cdc91b961ed43dd8ba89577115c25445159be20e9c28a47118e222e6a55ac7dd09151c46280889285370a6c5ce457d8e2215f413642f385e62e72554cb9b09ee0e32550cb931136195433f4a7d81d6034a4dfc1851b451ff63fe8b90808f2e440e1804692272afc24340f7912e03da376c89f0d1a1bb247ec2050e1a07da461c1330d8204341054435825610d22d3c76b137d10b62088139081d095e530825686f3230c49b86d50b4d0a7633d8399140a082a14dc56506f1027614d809d11460a7214dc8a3053504d626b8135085922c63468a5d02650d0e21483428fd31fa43838abf06311fa64c9898b06d2165c36785c5172909de3ee87e8844b09dc11248af829e1e0a41ac6d509f612aa12dc25b17391c562cb88fc8d272e744c882628a3b2e744c1826284b7165c5948984812f025c5cb8b9910aa217c12d8b9d164e120453b8a751079096e0ac8392812f056404b8392825f058c53e40978cf23ebc691876b088e09340058b97173a260c4c5882d06d21b3c5ca844b173223647668eb90d1e29e413a885510be2a8459388b11e3a3cfc4c88fd7025e3c244578e05172613e4359885b02b234dc41e87150dfa368c41a8dff0a5e384c349853d0a8a2aa401f8ab509b6139c36a85ad13fa1bfc0df8df10f0a282c6fc80b11226146445f80b5012e3b0412d851d1b6e09540d1842b08f12ad627c815909492aa65cb8b9d13160da43678b95155213e40ac837f09492aa65cb8b9d13161a3c20b833895432e5c4c88b9914ee20f2044cabf01112a7e6298934915f1a3c4574a9d973a262c1314673972a25ac339435985da0d6254dc4c10c6a021406a4a99811e195411b42d785ae081a0f9c70d03e502260448b98952f04ac094842c952b22641cf4a93973613e422884aa952315cc0464a8f973611541c64261850609841a2476594ba1d92546c68d14f1218e5ce845110c5212e05f80bb0232212c5cc4a8988560022407cb9d0e7a203a2c4c2eb0b111c860ee82730e412a1e17589f08193033c06487ae95030e9c3488b9294f708142f6860694e71c341e086cf17290cce1b6833306390a2e1458dc9049a1d9c6d18be51b9527162ba8b4884db00fc136466b820219aa279c41309e516be05789c4879f0f3c12d42b584ca16ba157c2b5055d22de15a88b68b3b03142ce4a5b81a229ea0f6c1ed17390ea648483fc83ff07fc1d447238e462e6a0fbc74f03ed224e4498b9a92bf257c5cb45ab8b562e5a46fc8df172d26165ce848b18ba1202268c4d117250e161c28b9c891f2b142474975930a25d2282c4170a091f063e08b9494a7007400c86ca9457008c00f86ca93e315cc1da4335807e035201cc33f00720cd24efcb9b071a2f8425047139736120422b839a8df72e6c240839188ae0e4232ec16707250c6e18d8b9c8337066c5ce449b8e261bec32e43f3893e2f7424d41b58bda1a241f94047808e06d24e2c27314e5266e1768496927f2e6c2ec88c08e6b1cd45ce481583ca1f743e883e31725075e27481d68e6b20546308734921f165c5ce4703965212320dccb27037112ce5ca842904a506ce0d581b309650c7e381831f09211dd641e877491831b5425448858cf2230224ac885092913762ba8b4309b90a86150827885bb0bac44342bb85760b7245bc2af0bed1bae79a838081131c1c40f40838112020c375487f9652165c58c4825829e17f45c847958daa129a391c4f90e451d9648488168eb337e43a98e150d251d2e02585f304a51c560508714858310a41758058855f1dac2238dbf139237ec16082af04b51ce622a84530c111bbe174845310fd19662b985a10dae1d622d6c6d50631169646c8abf0dfa0d542e5873c8aa31794515434188660d020dccb9d16ce262c2404087972206e404385a48a3f1d441c64507838600dc4fe44f394921df20bfcb9109e62e440bf832689e72e6c0a7839287471d94796424b9736053c279823589b612920bfcfd716ce141c5cc8f7f07463c7428f8ecd172a23645c88b9b029e) (ReplayFast.packedGroup 6 0x26cc7078a7f11c618f451d8a291e4a153c3f686390f360b3479b89430cc234dc28d44d589d21c0439c84d48e6b06dc5ce8b290fa20aa45cb425b973a1f4439a825a92ff2e5c5ce87e916521f4437d42a9973a2d9c4c586fa836f2e6c0a7839281f706dc5c940f581f603d20dbc16f0e5a070c0db82a8903b3e7c7d087eb0e5a2ab436842a9903a0aa240cc2bb040d1e465158a0a87530ea449a462190de223c40c84cc8c2f2cdc46c861d146e25fc30b8621037506de025812b0f2206da58bca2f16092c562918f10935f36fc4d74b138fa22e72583ce07160e2e4a588c9c10fc51fc653287f094bf3b0452f4b0793662c1a546c9b3145d297e3ed8a8c8c4f26b452f43418aae0d0226ccb9d0aca114426c4595920e1652212c4250c4e27644e84b0f913e1db22c6c89f0b1a368c21b49279b6a2e443fe82c9124d2c361fb807916312c2e5c98e07074e27ca14ec29d06b91fc651d871d0fe11e761d387a286831e741a04b079c1e2c161d38836905f37c451c4381905e0e02581c4631e3a3c8238ac71517392c061fc8f3e95f705446f8875895af2e6c28089de8f2f3b043cb491392262e624c4c74313112b2e20b8400888b3b0c2224ac78826271a417c82f172d233628c89ad0e5e24822cac8cd0b292ae6304870082d305a43a88b9082e717cc0b9876c87db19e41f64a9f948e212201dc14f09d200ea3ebcf9f155a3e8205bc0b70fad27e621b89f91b451ff66da87fc951b28ec3f88a7b91ee3b5a538c51911d9297e514805c8eab0564138826a8b9317243aa42ef972e264c1774945939e238a493c9b30de61a02459c74d116521ce4a78945126d0bf6182887305f910de21b89c9124e213415e46cb91da1b2c4d64a39945e20dc2fb8a35874e20824d7c6b3139126a652a8a351465263e35989ac87e713dc1f94987957208824bcc05b08b2099a495cb910e9e263a134c26904d5244623a82d291871a4c3a948bf857a26b244ec8d9146e24da425c5f303ed208670289ac826f2e6c27481368b771c342dd45938b2608123aac755172d08a611489c9124e213452147fd832636fc49389f90ff3368c521477f8d0226cc6d1847b0efd073629681cc839f113c349852f0ea6073a0aec19302b91fc6779892a8fc73bcc4c345479de6151a3dbcef1130d14fe3db853e8fb71edc76e40b5816a14fa3cbc0b51db91dae71388be8bef389c2fb428b851637f2387c28b1bfd002e145800a849b09346fe4693849a37fa227c24d001502c6058844e8a3302c428c4681816237ea21bc76b086d111e3b58446845308a421b462b8daa13ec25045fd95ae2e6a16bc2d7172917d65b38910894b12945cd45a796ce208214ec29d172d166e050884a83e702fc0f943cf907a29ea157c2af079d08d611a8b9a8b1f1fc45c8453589f22b1a0dcc1b9173914c65998796811302245cc449b817a1a4a20cc9930fc50e965658b94866729dc24d42618c9e1f6c2cd42398d1e09820fbc4fb0665074e48581f682e704cc07b40e1921228dc07083a481cf36dc145824f01ce38c445e89cf0b4e05ca0e6c52f0399073e4e788bc839b26bc45e41938452111a0b9cdff1bf611320a9cb931c0e0e9c5614151972638142328ac281cf002c6ff852e81670a2c6f8800b1bfa14ba043c1d3039a073c4f040798bea15945838b0b1606262c62d83691736114403c80870d1e2a3461d8a9f17221d342f980b301ce13ec27a84ef158e10340a2835703c614ec52f824107e20df419c849304720ccc20b81ad011e10b407b86c481cf2e6c22889de81672e6c2288c3b17262c02043cb9b08a2021c5cd84510166227c5c8832681672e6c22880e704222e6c49286ef0b5a054c059886081cf2e442fe84a9173611445c8874d0b5a05143fe835a810f2e4c44d8b0080f32e6c22885f50aca163c57c8b0716162c0c4c58c5b132626441b4873d107a17bc57d870d00f21d3c0738b9102a213e449286d506fe2e6431189a9148a25ac30e86410426230c09480870e1e29c203cc83d0d0217bc1068b9b0c9a11442b2870d12f200fc03c8b9b08a216844c68a9313be2e4427d86bb113e05cc51c40799726226c29b89e9113a07ac0ac8a790a622e6413585350a7623640c986d509b618ac5c8841917262e6c1b6842b083e1fe427d8835095627f403c83da88331064524840288332e6446c866b126e04c4302814308312a7e5cd84f9153d2c0619389df172213ec3a687190ff9230e4b28b931136192446184cf14c603ba57dc72b15ce16045c841939736064c2558079126117d63268b9483130624213458f8dfa1cf42e2898b15f515662ac85f4887f10fc2c74afb972a2bea371cd490dc6351a252c4e90949289e1b68a27082610022c7c25f0b1d2bee1b286ce832b211c1bf8194953f11444ef413b882e287c2014131826204ec26746c9860a2a7c36443798cca0de2417c587105d2bb65938b9886df262c1b74aeb8bca292a518c83d14612b9e5cd84f911252b865ce898316860e12410c45708a2208218ac68d16ce1d9208bc11706292b7e22b84c895bb37246e58a5302de1ee43bfc6b317210d1e1a3877f13812b2630e877c95271bbc564493b88a214c2291c9c1127623dc29149999726229438c82908e6b2e744cc873487630ec40178b908fc71f8c446470f882e1c3a1b9c373101a2e5a492cb9b029e))) (q (q (ReplayFast.packedGroup 6 0x17cc0c2817e82a30c9c5cb825d01122e7427c898308ae2e545308975166e23640a78ae711ce18742a1859302a216aa12ec451064d08ee2cb854283e32e54530831c830b1c1c0c24151972a242c187830502a103ee22b838c81db03b4257866081e73b044f58f10812f1a3444d85fa811b2b744d64089973608ec0468b9908a22e7422b808911b22e5a046cb9b047611445ce8b9908a613e422b808d02ca09d45cb88d903e22e6c183808d047611545cb8591172a2e6446c882d04ea02bc04b8451173a2ca427c845702ca226c1a380f301f609740bf88b30e1a0de413b833911ce1664099866a83e32e4c0f88033029a0b1c1a0817e86f30994019814d0683239c0d28a1084ef0c1c1b683f084bb08ec5cd8b99011a0c1c07980fb08a22e745cb8347113611542c88b9511b220b405780970fa22ca427c845702ca122c2f7825d173608ec2288b9d08ae2e6459483070bde0db41f8425d84ba210c35e8133100a144453983390b32239c335425d973608ec2288b9d172e1f442db89911732368c3b380f31a4610dc349834708ca0c1c04684550b222364784882d1e7e025c3598fd708a613e422b816504ba36dc7d782bd1366113416381f11c0a09da163cb9d041a203c473854284ef3b345ca844b0ece113c21b86930a5e3ae429e854507063e447bf8f1d057a26cc7078a7f0a263c941a0854d1dae1fb47608735145234dc28d40f3973608ec2288b9d172e0d1c183808d08aa16445ca8b9911b220b413a80971652115c43b881b0c62291c1d587cf0f5609dc2ce82c702321bfc07983790b92259431642c7892606f41634307973608ec2288b9d0fa22d9c22b8307172d08ee5cd808d02ca13e426441cf8daa12aa0a8c5c71265039e2b68478811b2e5c11d808d01ce115c5cc87070309039e5cd84f913bd02365cb8b9b02a208ec0738b67039e02345ca814f080a1ca439c84570b5a0ce408c859906fe053c2d08847102606940a641c1838209f44fe44058476039c0bf41cf973613e44ef40ed8cc212d407640e7972e2e6c51e8b9911b208ec3e880e7110a348c0a8808d0b02163479f86b31b463e447188faf0abe115c22885b70e72203c7eb8b2306d2150c3a685110f263c240e78413123e24a420241cf9a6e2e542258ecd0ece073c2a288c3139e3ae44718a6f1efe3c7426a44058cc610122afcb9b09f2277a14cc299151113562898f250abe15344f587ed1d821cd44ce40e7972e34dc5cd823b029e054451e808d172a2c7c3e88faf09aa3ae42288fd701ce3b3422585451b6e368c3b3858d0d263cfc3598f911c62290c4d9844d139e238c5378f090a26157c58e89eb1a463b044e58b06963f2e6c0a784f907192c767bf8f1d1e4a15343f6855f0e6a27ac45b8ec0947b2e6c0a8823b011a2e5418a8b96811b1bbc2b982eb04561154046499d855a2c1a1b5c5e506d505460a88b96903b1fac3eb823d1039144e75c8b951d9a112c51e415184762e4c1a38151173600bc5ca85c517321c1c55f8597063105465cb8e31172611947028da30ece113c2998b9b04762c745b38b1f1d720afc7bf8b991f5e3cfc7c88f1d068e2c947eb832708aa16445ca8ecd0896151478483831a6e08a43498151139e238c51d8f250a9a1fb439a87ab1a46144a3d5c81b02fe264445988fc8b23191c13286ce8a271a043d5899d1d823e7c7d086b913d612ec2c88f110f0a0b342894b259736053c1c94b1f829e135258ecb9b163a13e44494b1d972e38c45c984651c0a368c3b3844f0a663ae415f8f9117361acc11d87d1165a3ebc5cc858d0d2605444e780b5163e3f5c7848383164636dc15e89b30f563b0452f832708ae169c2f78f3f0d9e2c72591c3470fa216044598597101d2c7e5cd814f0725240e10382e312052c764f5855e963717940bf423b973a0d945cd8b9d08a2159411d4b199d8227aa53dcf9f1f421ae425d8a0a8b1b163412747b7875a23ba2c8cf1d0b2102362148647011916462c88f250f6e29ec3f147e987f6280c3f44a838fd61f5c5d443419e3a3c942a68f911efe1fb42af834113811cd67bf8d491a8e1cbc075873486833dfc5cc81b7075a05bc1a0497f940e191421f47e98f5a1eca39ac6df139a0d0647783408a9f3b345ca8a650a9d1c2e44d85b08df701fc33b463d8ac21c2a31cce0f0d021e444d945ef86ca0da42aa434793262872124cec31dae0d1a05bce1d0492386a010c023004202da1d6c0c1018a2192067c0cf01a221920dbc019003602da0c2cabf063103ee5cd814f036e03ec3238b9b0a02061456a84b7172d06163678a8f04c903ee07d81b7173a06140258b950bde2e6c0a686ef172e1cf410885a104050aa62d08a92830b0aa402581b701f62e542f98b97173613e41d68b9d11b218e4044818508ae11ca31ccb9d02fd153e2258a3a855306dc5ce8b290fa21bea12dc4c90e721c0207dc0fb0852191c0db8b9d16521f442818b9b15ae2a3c39c826507fa0aa45cb40fb972e03ec5ca85f3036e2e7412d87e902fd096e46c80fb172a17cc2f78b93036e2e7450e8597011205fa07dcb9b0e6a3cfc2238b950be636dc6df8a830d2605442f785e91726226c70281b7173a1f4402584f909aa1be407d8d23088e113c23285331d7214f47668b95089615147bf825b1e3a3e447d78db71b7e2a0c3598fd71e1225fc1c18da3057a) (ReplayFast.packedGroup 6 0x4841704653810a1a9419a458793b63c72297cf091476194c5cb45279e122e5c2c3852f059a149c41889ea8ca711344d189a50492118c32942d397220b4c105817704cd0c2653b83088e5319545a1865a8b83086c39689c2819f20dc2e0883710421eac05840219346033c010451b9e3a3c245cb86570a361ca4477469f92523e4434f4a139e12297c02e858d9e122e5c32b851b0b1a086a508ca4310411bce2dd8db517220b2437948918c7222424fcc7e304ba28ac4fc4a09812a296a4fcc66f14151eae06489208de71eac37983bc93ef36d452188810192147231cc6390cde0ef24faceb9172a3b3422589f4865f2974197489d972a24245cb88d9146e229452e85f3085a0c1444e86bb08a2073a22dcb9104361fa422d49f580ba2692185c4f706150e6e5cd839a84632e4c4528230934b3c74588852d04920b3428d8f091349270e32b8905859a09263f682488f23270c581852e8dd30b2437446399a6e08a431c46e99a6e26b43c889048ac7158c374426984e2056413446af9e121abc5cb424991e6153412449979d9a29944ca422394be0e0c3f685570882088c1ba8927132e23ca3cdc2cd134627da1c4c1d30f35092649383890491272e4fa855d0882272c11149f79e421d8416889ea93e7249c1ba402182a2268c01088ec93d727d42ae84410566272e1ba89291efe1a7a4cfc99f1345272616689c191e6249a357c6570a361b2c357400b935e002a4d9c28b00151c3e387800a935f164438749a792da1c3a4cfc05d10432a3458288210bed189e32b851b1e5a3cbc3588f21141a248431389a2932f0b3432b851b0d96265a4cece0717260e9c2274995972a112c2a445479d9a2e544d58994888b111458a444d889a22b42a34999958228241b841519d9a05420e3c1c70789265e2228b151e4126562258b10931f112c46649898896268a4bac2ad01621a044fb8a7e8b9b37c42e6434b96ce0d2a2c8c4470b2216ea4b6c7fd032626ba494cfa912d90e267d38388924f3e9c4b647db9d861f6a25acfaf096911067d784408a5b29bc29645478a8e14b21c1c3830a59152653785488a97151c2a4444d8a8e152a12ec25d08991f8e4d9844c8a47148c3f149118a463c4a466c9c11e251dfe5b383fc895712ac5cd45cd8efe173212dc25b17351476466851c8fe31dfc3f8455f8abe2e6a482c98f1101101605f84048eff05743bf489582ba36dc164877f112a2e42480c2c50ab522fe0e6855a912b1acc51743ad9be21cbc39b89a6811b02341d6488589f6277a43bcb9b09d21f2e2ec83408f532e744cb8a7507091c0e5ce87cb0e051e4e49387928f4b1e943d4891082bb05742dd484385d610a454840e7852e039a21ec6f7087914765c88db70a3920be52b87c085c7081c17184968fe31acc41747df834a27f2292ced704aa265228ec6b3117d10965ce8a4713062c9c46c851d086619f421240498092204a244c457155110ce5ce87df09110eb60b789cd075a1cdc29242cb85963ebc2208f7f1f0a10ca3f0cb9d164e2b823efcc610905119e5cb8b2708cd1f5e17580388f9f10a43ef46ff888e10dc349825d089a273c52f8a3b0dfe22da3d5c25d1c1d1e6e5cb873d1035140e1758503092d06ee2288834820304040dd47939c1e22420bcc179149907566f88ba704aa07544f944ff805e368a14cc4ff05310fae33c889b07d51d4e48483fc8b831cbc058423f972615cc2e0414b84e2052c0cc4049972a140c024823e8e231c445c947358e0e20da1a5c7dd06951ca679081b713451c463f089988e0f1c1c5cb46cb9be21ac44a187070d95171e6f885bb1bf236d45c88da3057a171a010c02114591c1e05b88270f091a466f88add135a28a434887370e811bfe01080cf133d1a0653f8a350ed519ae22487e9159a138a32ec81d1506295c587415182a23c42318c6b11399039e21580e68c5b165c586455f82d62a3a219c2b30abe10ca2eac8d9157e175230bca7f0e6e29fc3b58691124226b2255c3db126212aa2e6c5c70b9a2c5c37980b08c172e444808b948bff3e442ae45cd960a171a2c7c5df0b1d17265c885eb0c15171e7028e0f172620dc5098a388b77111c4fc45b78e1e1d4a2d5cf090a2509261ba82b282a309240a8459d823e12ec18b44cd912a133211ec23d0415164e3f587d7103a2ea444a83a08b231acc569458d9e420eb44d1415d8d6605722b8c8350c4515b652483fe8a673e14299408981122e622adcecd172a112c2a240f39d7203ca219cfa708660dd2165c2cb0ab5157e1658f988a9b1e6c2ad45338f363e62297cf271e7114b6792854c8a373c9479c444f889e14ca26ac52d0a6512de227852e8017002c29744419fae11021c4cfd707110dd67eb8374896b3f6422044af9fb20dd2152c0850549126e5b38b9c82e705cc5c8448b8aea241223cc5cd1635101605e85ba875719745cd42998ae20a62073c4f501cd0de654f8b9683e702f40f9434793122e421a0c729173502c612e80b0861f05a456f43078146126a163c1690bfd09de3f8854e84bb10dc340408981122e6a0aec15d139106ee30e81ba830b0e0c2a541519d722c62044c32708ae2e5c0a8818501120c9c5cb845702a2236459b8501029e239c1e486ff12ea1c4437a83c10c2d061625b84550b2105465ca8b97166e0c9c22b808904ba2e743e8898502a2)) (q (ReplayFast.packedGroup 6 0x31345cc83070b52179420c8007189a2e6418385a90bca1d44593855508ae23643928da30ece112c2528f3f173622647188b431e3a3e4421b8693066a2f2c347847f0be6193c50e86bd0d8e37c41b68a57031a07343ac89cf0eb6127405c80e50dbe273447789a11efe01b436f86f708cd01b60368eb9016a167c36b8e050c4a20dc3cb85490fda155c22082b306ea249c47982cd0cae28ec7844335800e2e642d48751164e155422b8b9b0bb62e6459380070aaa16a43a78c4d060e179453b883d0a16236439282b908ae09fc44c803f066a23fc56288490ad207140e5876c8ad31d4459388d911822d0c59d874f087a180406381bd0ad209b2300c5e502262264105822d0741176e1bf84a88b9f001c6268539060e20f22cfc0ad0c12099417486dc80db02b413f84e90b3e01b430482651031127613f80d3093a18ca21ec0c501a209b421e85da8b532e640038b270aaa29dc62683070a6d129618a8b96891f02246da44498aae1c1221fc54f0cae0b344e588f30ec21574790844102a20acc21f837515ba249a1bdc7e906f6112217acb971e1219ac2a782a70f89073e5cb86cf09ee15045cc836306ce11bc4ef8a8f11ce129446c84570e122b220c8c7971e122e5c78e805d162214b41f989a3059a3c8429382d113d625843b08f2d1e5e250c3f48dcb12fd033e6d180ce81eb03d4578819111662e620c8c70d143a2e5a07ac907011231345cb80f508ae277c27d887881eb242c003880f11662e62071c7ab0e15001e0038b9117361144193400795e62ba457b85ef000e19345ca88991212242c4838b9b08a20fc41b685f30e161d3438c853513bd001e1b280e30d1e2bcc62680071722226c2d48392800f2e646268af3000e038c34788990bf611fc141883f15ee2e6c5748af9172e236407a8abd148a26ec46384671302293c0c840f581c619345ca8007172e0c543478c4d15e611fc07a818d17962be45a08b3b039e2e5456689690cc6101a0e7c4270676072c23340f5989a001c071868f15e62264430864d172a2be458783a106da023c32786010db5038e3268b95172e0c545cc80e301ea1c0419c8b9711b22ba457b8af9082e2b2207ac64d172a259c57c8b4116761b5455e892317360e1c4c0888f07a224945c887170f5a099c3a885ce81c7038c2cc833881c7001c5cc8af915d22bcc0e7848f0e022e5c46c8c4d1302212449a86a50daa24945c888991736173c41f816901c6045443487f304f218fc2bc826d01ea03fc17a45cf9736114436a84a8891f2e5c46c848f0b320ce2247c8490e4a24dc49c86a50571073e5cc8b9711b2073c0038af3189a025a0e7c701039e001c5cb848f0c9a2e545798b41167631344b38969070e222c44788690b9d073e33285990671001e0578b990c9a2e5426c857503d62e6c5798ae915ee17bc49d853b08a215643268b9514f221fc36a8abd156e05644928835039e2e44498800706760e1c417487f972e2ba457c88d915ee1874279833889b30c545cb4209973619345cb8b95062a0d9426c820905350dee1338acd06f5148e4d585228e3b09dc47b8a3a8a472c444b985228a97152438e854a90632f840c746ff81122e4444f82f90e01117e6d18177011236d415e89af0b762e4471889f9128a1bfa1f3cb9b08be0f9a382c4410e091f163f687458cae155c166844111e61c164f982b2888b05dc0448db51b4634dc52187fd172238c422243f380ba3c741f944459c0e224202bc9ab088a25cc4d1405587b20ed402b805501bd17ae1b4898b0e8916c65c8821b0f6625f21bdc7e90e2e138c2f5821a856f2e4444f860a84df0bdc4ec80f883eb09bc4a8417786f605dc5cb8541085202bc5cc81f508ae0adc1a085ad08fa1fdc30a437b90c62e6a15bc159173507d60bb8b9b09ee277a0bbcb9b10c602245cd815903ea2e4444c817708a22e5c5cc8b3711b20dec38b8705172a17cc15b87c500f22bdc57f8a1d10fe24ac1ad42b78c3a124c41a82b686f71cac5cb8b9911b22cdc5cd817708a207d40ac8089172202bc44c8b95113a17cc1ad837b06720df420b842d060a198c48589070b621eae3a6847082ef2e543958089172207d45ce8b99172e2e6c0ac8899062a05da3cdcb9508963b3475c800b0a7a1514505878501620a9c53f851305fa170402e8695055d1b4601f88fe8ce3242419c455f906e14ae02e82fd972a112c15385130cae1e6a179c99f1e4109d65cc8a750a5507d65c982fd03ea2e6c22882f317360bf45c9864d172a1cac5cb831503ea0564057827504d6228c0bb8b9885fb022417e8b9b17322e745cb8541103613dc4ef8457172605640578b2d0fa21c4c5b388e711b212441c281ef0c3a2d9442f884f08a609d42af8b910ce22e7405788c90a1a0ce2338c843138a10a43a5833900662d4c23e88e10c1e278c2bf8981037a18a413d86d90d8d0bf65cc8b9b02b22e543958b97173a02245c8889f062a05da0c1c6b90c4e24120bbc089172217cc5cb88d9165a2e6c057834106721b5417e87050c3a121c22b818302ee19c217ec59901122e442f98b9711b22cb4057823b06d226444c983fd0d520db4485842d05f908ee2cc8b9711b22cb4307877d0c5208ea354c5970a86081219bc033102508ee485823b0e1901ce0908337093201cc0c7423d8da208f21f9ca13018a146a170c6a907e6) (ReplayFast.packedGroup 6 0x88205ccab71736129407a87af141604444b78acd04fe35246a380c9000e313411087bb031e2f840cc80c301720ce20c7c27f0222055c36f83e5032e063c0b4846f007e030c05c81fd107619020fec879060e2e5a0d8cc4d16762d0403d8b610b0235246a380eb06be31345cd84a501ea2cec5a0807b16c2086408887af036206f479781fd08261e0c0b489e9067107f62528b9b01922d0c10c83d101ea04443718a850eb631345b08d371b4608a46a38d490dbe22640038f1d1f2207f419d81bf1b6a0af47bf837b148a2e5a1bdc4470d2612dc7188eb9057e032439789210fc6273c05a844b1a92351c07589cd1e7e14c46f888210f2e15243f6855708820acc1ba892711e60b3432b8a3b1e110d7e505833304022e5a19dc03f04fe20c442341fd925a0d7c0fe886908fe1a142f2426d989a16046a48d4701d60ccc5cb82018e7a01b20e5c7510f05055e274803d031d03d637185f311322d0459d8c4d0e8603bc474835d159a1e8438b87af17322a8c4b7898681df2d8443e87c880f72a1437188e9154a2a8c3d7404395e2143420b898117362c9c57788d90086293c1a08043082e2bc44c084131736053c03d8abf068e22a203dc44b173612945a1846f0d9e3b342098eb91c62053c6da8b2715e211b420b8981008605a40e586a51a46002c15f8545135e16ec46c8725179609fc01f80dd16762d045b0821f0be63c2479f8899000e3c747c88c4d1b460af43f189cf00f603bc23287f310d620f400085d90b42381431c883700ba0bf43f4837b0dc21882077cdf1040101ee05080bb0e3222cc13c87310c7e03fc2bc826c8087129420b8af113022c9c2368b3b16822d0c5cd8b61043e17cc2258e31000e3e444858907008605a423780f507e237c41b6870b0a72368c03d82010d4a348a03dc76716762d045a18b9b094a2bc45938b61043e17cc78484131d72105c79f8e31000e3c747c8837f0396242c48380f5068237c40a7846f049a36d436783f115a63b341b68759117e34dc38589cf14861c64199882108b614aa021c90704fe2bc4286841713022364593872508da2bbc2f9840b082a2f2c5cd8899167615d41a086d506fe16b4463861d092200fc35287f70ef2211c0de80dd00f61ec402180ef067617cc5778ae316c222643a8874d10b2055c1bf834086770cec05d871904f21cc429a863b034614a454484b115650cee578850d15de2d8420b8b27107a055a100c4131d721d9c21b8693096e0afc3ac89cf016a3cfc0a7846f1b6a1b3c15e8ecd104234dc0c841cb91b2105c209837f16c217cc5a08b3b126a259c18287170f5a1cc40a7834082af260446c815711b22d0459d891d0e1a1874248864f037a08f43634157949e0d02077cb9901b626040368ae308da104c5e5846711b21c942f98aef11322d0c59d820112d22adc4968937007e03a4352890701de2adc2e9831e81df10f413f80dd01de21642f2864f09222a8c36c86c681df12942098eb91c62111c6d184370d2612dc15f87eb159a3cfc44c800716863e442ba80f51be21d644e780b51efe12440ed8aa709961e8409588090a063814312833481b72e6c252806d1732119c46c8aef15c621244c080db12d22adc07187010ce224da06dcb9b094a01b45cc88d915c61c942338849130215a4577889901b61a3c39c80ef06c60fc430886cf093a0db43058a4f0bbd03be5cd84a500da2e6446c8ae308ce26047848aef16c2112c79f8e31000e2d0c78e8b410aea1a3c05487390c1234dc1088193127e155423089df0dae0c9c2ec8877067613dc7028db50ffa0d041aa849d0e1a113c4d38afb0b5a193c50e89cf12023dfc3bc85930b8e144c0ab40db8ad217cc46c8b6111322d0459d87010ce2036c13f8653126a259c077830503961c5c3d688410f41038e46c872504fe02a4056868f156e25a444c80e306c6099443b833b042224b4386803f0d4a193c30e849101a60e8455186d88677293c3e541cb91b22d0459d833b099a09fc3d6865307a224d206dc1cb0d3a0cec37080da8ad313ec19c873913bd155652b81cb161d12762f9890b120e19c41f8873906da277c193870b09f61eaa071c5f3159a25a424e890b120e19c41f8873906da0c9c071449d8cc6101a10fcac1072a259c5208dc91b961eec3378a57043e08f44698398872b27fc5008370866b3ae47668f1d1e12144c1c187ed0aae11041598375124e23cc16686570e6a0fca036cb991efe001c593855514ee313403683351b462d045208b3b148a2b042528b431f220e540038b270aaa29dc22b8c4d060e01b422383351b4610dc3498b41148229142528f3f173638c45a18f1d1f2215d404484f9029e37c423981cd0eb213a44e78eb9016a160441e826304c2193c4d88f2f1e120a9c3f681250a26195c16688f30aba110415983750b26249a1cacdb5057a111c6d184370d261f8c25b8e31139e0b141838a41148a3cfc78e8581107a14dc13182610c9e28744d88df11e5e3c24410853f054e1fb42aa8457072a1e2475c43959e123cfc78e8a5f0cae0b34479855d08820acc1ba8593124d055e7c883830fda155c22082b306ea249c47982cd0cae1e44796894913460e5408888870f063b3438d412585d610a418581570c8e221c09282e4866b001c6268743173214e4183853680db2264626806d0bf6173c5cc406d800e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc5cd80071e3a3e442ba8a5f0cae0b344e588f30ec21574790844113460acc02e83751d9a249c17584291f3e0b941b4815d0249047e5cd84f91125011e5cd84f911cd010e0888b91011237c46db828b049e07343ac89cf1d7202d47848b971efe2e6c0a784f90d6609fc6d18f1d1f22007c08f81bf0df227340cc8d37004a290c4108a8d04460cd470285a115b500ee03d8b9b00162e445cc8b9711b2053c27c827f16822cec0cb844b012e01ec5cd800b17222e645cb88d9164e053c79f8e31011237c46db828b049e1d644e781cd0d6609fc6d1800716863e445a08b3b189a15d401d81c3006e3ae40cc84eb016a046408486d50632121c22b8af500862e5c46c8b271722053c27c82eb0852191c115830b008e09945538ab111460cac3be818910cd010e02180891be22a3469b8a42832f065c10c83e5022206fc12884e90daa0cec451892f12660ee44b4830507be19241d041978896025c03d8b9b00162e447848f7f029e13e479f86b3049e368c0448df11b6e38c40038b431e3a3e442ba8949032e025c03d8b9b00162e445cc8b97164e3c240a784f91e7e38c40448df11b6e0a2c1278759139e07343598da3000e2d0c78e8f9108ae17bc12d86cf1d9a03c415e8820832f11cc274812501c70a2c0e68759139e3ae405a82a70fda3b342898657059a272c3b082bd05e5025e18a8b9680f72e6c0058db7172202246f8828b1c62001c5a18f1d1f222d0459d8c4d09f234dc4b681cd0eb2273c04b8f3f172e3c240178ecd17322c9c071868f015a02a439c873316c22bbc03d84f9099212840b0832d056901ee2ea844b157e236469187870c3a01ec2ce82c90f0a1fc407840e3801638c469b8c4d012e001c5a18f911efe2e646db8b91011237c44d9828b12da1d644e78b97005e24047848f3f039a3c7438085130baa112c1c18d230fda038c00d801d0086198444a40e39732236455f8f7f0172038c4b585d30ce2105c496409796ce025a0aec00708ae208a07ac38d0b4e2e62071cecd089626cc75c82bf0a8a0a2c5cc8f7f11b20c042c888ef0eb20a9c4e787ed0a2602e2061c4370c4a0ef46f8848f057902e6477816f0e8901b622784b708ca37c412640439efe2e6400d80191e122e5c7668f1d066a1ae43a08785150220dc078400b973212945cd80c300da09fc3a68b970e9e1cf40038c4d001602e40058043172d02e6183820104c622642f9883d0832098432786c7010a2392005c06d0e9a2e5c3a7873d0e86368c3a88b270896002c05c84a51e7e2e6c44c8e31000e2d0c78e8f9116822cec05680a90e7234dc2f980e30ece08a434984b71d723c245cb8f910aea04ac3c6871710121ffc3c08adb1b6a1e147028afb1c3a372c7668a43077a273c480883700ba0bf2071c0e316c22a6c554821f064e3b3475c876704521a4c25b82bf1e122e5c6da8a4308d61f8c3f489cf01e2208445b82531be103c675c85450a55038e2f9868f179609fc39e8899000e3134183836b0402106432782a5006e29f4363406d972e2c9c78484a51e7e2e6c44c8e31000e2d0c78e8f9116822cec626806d1b461d9c07189e90e7234dc5b08af10186087c4ef832704523ae427d84f70a6a36d444b86930b623b3440487ff0e1e290c7028afb1c3a0ef44e789010abd038e0368b9711b2112c2528899000e313407185990671038e02188610b021a142ee8da30ece34dc1148693096e17cc5cb8b271e12002c05c84a51e7e2e6c44c8e31000e2d0c78e8f91189a0da457889910f7a14dc691871911660ccc156825d0b361e142e689cf058a14fc15383f104fe3c241b68429085a3b342a78657059a0b444e587611e42268c02e8eb9082600f40ab88af12f1036e7bf8a8b11e63e842244043894a010c19c406d80da2e5c06d84a501c6166419c40e38a722e5c2e2873d00da000c55f88d9164e260423388490e4a038c08a8597063d038e44c887b0be6313407784a5073e16cc3808283070e0d54332803f0e1a037408980eb0d8d01b662680ef172e2c9c2528b9b11322d0459d8bcb13d21a3c39c82f915e22bbc2d985f3070e01b44c0846710921554071888a80db2afc03640db957e31340778b9b11322d0459d80f1179627a4347873915e216cc2f980db070e01b2078c539094a17141008043067101b6520842706ba2b3426182210f422a9c21a400b96862e6c2528219173201b45cb8af101ea3ae4225801f0036273451580b91e7e38c40038f911a6e010c06d81930672291c39c8d2313be0c9c0ae84f71b6a1a4c766800b05920afc3f18545139e03c438486d71c0a1bcc7bf833481e30ce439c89df09ee13ec34785f31132101c24e836d0ce61aec099830280db006c036801b01e21d343a78201172d03c6626889910d2218407a8b99172e23640cb80ef0a72162c438877b070e03c44994197800e2e646268b97060e129444c87bd1a46111c43080f51d72007c00d89cd01723cfc7188b431f22368c21b8693096e0afc41e88b31be21d644e780b51a6e02c47bf8541066901b60368b9681eb12945cd80c389d20d0407a80c30941063e3a181ca81eb1ce438040c3882622640b4846f0672101c347836d0be6236c29a40b9973206c405c8b61164209b43d788d5150a1b8c6a48d4701d61d6c5cb806d15ea124205cca850dc62d0459d88e9159a02e43d6875b070e) (q (ReplayFast.packedGroup 6 0x31c36c80d7172e236408e8b95024e2e5c0578671082e040a093c62303761f0208ec365015e0db4093850507522e52087cb910bce047c07c885b0d8202bc1be864d172903e65c885e7023e03e408784e1025625c2087c0f902922e442f3811f02161b0434686f481f305640a48b910bce030408f8b9502ba1e9c07f87b9021e042c07c8b9903ae2c3c08e8b9711b211440a5870d1182032c20683c51726058c0a284e5079105765c885e7023e138c27d845113bd052e2b881a882932e442f380c1018a047c07a81eb015e0db40ac83650a0a114414d8b99172e2bb403c88d90e4a0ae432683d1172a1d4c49b8935106a0602093c0af0a0a1b3c5118b9711b224d2092c1eb015e1d5208fc1eb04e602bc451889f10722e4207ac0f51731039e057862f03d6041c12580e6820f11442ac40e784e602bc0f58839052e0a3c0738ba681eb0d942288b97015e256c0f582b111b2056407a86a502070e741a0837f172903d65cb83cb00f20a6a073c3db0a76105411240e38cce031c5c888a904161b54315858e819713ec1c640b5973a001c18d4047808e2e7204ec43f132e0b0a04dc1771be22e4c69b8193049a054c1d38e0704e629fc31280af05261ff2049c6d71725018642a83071079012627b8a8e808f001c55a40398026003c409816b00c2004c007881302d60124554816b173a004c00788130072011c00381df1725011e0bb8df11a6e064c12687fd0eb22e745c88db5096e09cc0b580af108a2e5c18a8f3f0896079c009800f1026041c7c88f090422011c009800f1026079c0958102808f024c0938b931c0a08c414886251e3a20b475c853d004e17146d18a43008d024e009800f1026040a030caa9172901260f38013001e204c0a440398026003c409816b0fba077c5c94027973a2c9c39e880a80132e743ee800713162d9c2194007973200240058b95016a001c6268b970a822c9c240400997322d9c5cd800b172a10a42ba86cf06ce0d8c00480270c121bc40308aa880132d0c5cd800b172a1b3c5cb836306ce12cc025842905d613dc01c833f15c62bc405a8b41167615d43808339118a105c28688d91302002455f861d063e0f443e3400993be176411a80490682239c5c885ad0c3a1244452811907a206f4496820b01fa032c04983d907ae0d34103848b069e026c090829f04e609f404e800907b5032e1da808f0d7e071450785830ade29a205acb9b0aea2d0c0058b9508ae0c2c16e86f109ee0bac21484b315560e34014c06100520992058cf9f1f422b745578ad30d161e8a04dc495066e01a647c819900d2125a023cf7f008d025e69b8df1104220dc164807b816e0b9a022c6eb0b0900ee5cc88d91591002e7848b971736002c05781771be2001c5a18f1d1f221cac75c844b0076046c0738e0517323dfc59388d900f6368c3b3824d00da025c36a84db09ce2b54463809b0c8e00cc0228d3702960c5411481a5010e3cfc46287590c4a36dc12a853d0512290c53f82a70085026e5cd8b9911b205dc59386d515aa231c309861101ce13e40ac80af04e616bc4098675051e01dc10a821d01ea026c46283da812f2e6c0ac834080f72e6c0ac8341015e2b542d6877906fe166451b83388077002c5cd8159172e02bc5c8889900760ce41a0841706fe2e6459388d90b7601ec37e87630ba61de42e5873d122626041cc81bd05a501ee03d800b015e2e6c5cb815906822e6446c8b27172200ec19c841706fe00fc36a827311321cac21481cf15521504439894d11c2115c4c089fd092218740de820b0c8620142e4407b9b462e6c0058159068202bc5c8803b067205dc6f88db505161d6403d817704e637c43128e0503ba16e469b822714862a346e48dcb02f613b410e80b10196348a03dc00b0e563ae40bb8df11b6a26cc29e8f7f17322d0c5c8803b1e7e112c7848b97000e3c747c8807b074e209c7028553008d01ee005872b1d7205dc6f88db5136614f42258ecd0a8a2e5c5cd8159068202bc5a18b9100760ce420b837f1efe2e6479f8f09000e3e4453f88e300f6031406080030d2a03f42e88d491a4605dc6f88f1d1a6e1e6c157801f139a27d203dcb9b001605641a08f7f172200ec79f8f090e563ae40bb8df11b6a26cc29e844b16863c745cc84db015e0ce420a88c5172e001c7c8807b1a6e290a03dcecd0a8a2e6c0ac872b015e05dc53f851307061fb405c801b008e38140ee85b903ea0a544f084bf1385011e75c82891d9a37c430b85130706010c38381830f09010e2898ecd01e2195c348890480770c545cb40379d9a03c2005c00b172201ec5cb811f02fe002c5c8807b012e2e6c5cc8b97000e3134183803b00862364593814f04fe070c01b84eb03321b544638a771079010e2258b271e123dfc79f8e31011237c46db824f0d66368c5a18f1d1f2215d40218949008e29dc41e40478bde1b3c071403b812e01ec5cd800b17222e645cb88d9164e3dfc0a78f3f1c6202246f88db70516093c3ac89cf039a1acc13f8da3000e2d0c7c88c4d0aea00ec4858047023e3ae415e8125016a2a340018019038600dc283819908ae2bd42cb878b0a16187c396830b066904960058b91012e01ec2258f091efe3cfc71880891be236dc145824f0eb2273c0e686b31b46001c5a18f1d0aea3ae402182bd016a252441082a70fda2d0c4a48f09172e) (ReplayFast.packedGroup 6 0x35208ec11d023e2e4c2d08a92823f2e5c3ee800716ce262c08f84331731047e228831515ae2e5208ec647172a0c545cb404380862e6a087c043173503a65ca844b1d9a3ae478e88e30a5a16aa021c98b13060da41f8842b06da02bc69b8339082a292478486cf172a23d41398f3f1e3a01e462d8b991efe23640748da302b221140ca8087021e17cc06c80430346069c0d28755071a1b9c0f4881280872e54766844b1d72064c0bb8df1049a12dc11487590a7a151415380171b6a290c54686810a26195c1668043023a0774475411d8e823e4412440439d9a2e542258545054e2e4c7028f910085043e4c580af04e62e444678b93000e0da43678b9500f21f74030817f15aa0fda083c3a301e103a62d28b9880c31bf42e2873c802f049478e86b3172211ec08e89210d623c245cd81070016005c1b486cf1d9a19bc43280611d7221340bb8df113661cdc1458dc902b203a43908e05158614f42a282a717263cfc6d18d3712da290c3128a7f17323dfc7c8804281d305ec1a040178d662e4408e8107172e2e6c0ac837100162e740578dc9002e04640bd8b99164e2aec19c8a49023d005e5cb800b173a005c5938b98802f041c0058b9d02ee1acc5c8847b023a24843908b93000e0dc40308b9711a6005c0578b9b10ae05643378695091a115c19c88c117322924279850d08da29dc087832105021a94074857c824b04943598b910d2a2e5c33782f700162e744c1850d1731049608380af067104765cc8b9711b20474083800b173a02bc3598b911b9637243da87bb002e213c42f8b6116ca11d4470836d02660e2c2f980ab0a822e5208ec00b173a2c9c5cb4107802e2d9c0058b9c81270e5408e8a0515810186416801700162d9c5ce40179736002c5cc86b3172205645cb8127172a2e7400b8855015e1f7418a8b930be6227c0bb8dcb1b920d040bd872108b204cc1b6847d07e20da44c040179732005c5ce8127172a1acc5c8815902ee2e5c6e4866f0d2a10cc1838b27000e12045c9809308ae29dc34380610e122aec4c0817b0e422482030cb95164e277c1f881251096260452c4017973a005c0938ecd172a1acc5c88159109a05dc6f8828b13661a543378b97043609c44c1898b06d2316c78e8f3f11ea02bc75c826b0896228c030800702a6026c48088e30a9217cc5cc8f7f11b20fc41b68f0901b2144c7c885c080c32e645cb83f708ae1acc0ac8271002e2e74057826b1146049c5ca8a77173a264c3868991172217944c5836901960fc4331836d12ca01840b94017824e2e543598b9102b219bc5cb81e503d607740838b9d1726115c003801713160da44c983f106da226406585f3083e0c143e0870d14ee2e6200bc0171731049e0058b97024e04b40ac8b9902772e745938489070904b65cb800b0a822e72093c12700162e72093cb97024e2c9c5cc41278d662e445cb81250a8219bc34a812705ee2e64233412788522e5c0038b93173223643598b91024a150434a8a530732260437b892101162a1a092ca49146e02bc19c411f9732235c4bd84c4823b0e544cc401783d62e740f281dd002e10ca087c1bd035e121a086c339118a258a083cb9d03ca07741fb8017800e2e4a00acb67173a004400a83dd002e07b2081c1750c0903e62fb883700f6146207ac7a5172e235c217829c81cf3c245cb86570e0e189a072cd3712da18940c9824d0eb229fc3b58827141634dc37440cf88fa24b2005c00b1735019e03c8466808336d46d18a430ffa2e446f885c7074e033a005cb97001619345ca400b815e0df45cc800b01ce047c07c8b9100ce0d940f5845105620a6c03c80e50416235c2b285f301ea09cc05784d90dea010420b80e71732002c0f5836508a20ac414d811f01f22e4403c80e509b21bd410585f308ce06cc27d89de80832594002867106b212f435d84950356041c02040e58be602bc536850513010366458856d0859002e2288b9901f2047c06c8b9311b205645c8871703d60d9415885f305361f74005818709ae05d40be8835090d03661b283570a7607ac2ac80af0eae1f4c0fa82950c5e12aa033cb9906ca07ac22882b103d603e45c88b9906ca047c0738103021e019c22881590219019e53080f9172217cc073811f01ea05dc0f58273015e0bdc08e864b0416001446b806703d601e417f40678ad60fd423488cb0d6a03641e38a99043a0e64033820707fe039450f86c0823b07ac08e807905fd047607382f714c215ac1fa8469023a298407c8b910be6039c08f81eb08a2139415584dd14da196a08ec0f9172217cc08f86bd0d7e03d40bb81eb04e602bc08e85f314d90476105800511ae232c35a80d9078e039410e82070732019c09d83af046d043e53085f31726195422884dd0cfe107c32d8079053504365308b99172217cc065889702e20c3446088d11175041e46583ef121a137a081c45106ca040c5c98b990ad60fd407c8b910be6047c3bb807911b216541b28a6104e602bc42988550e761f941a886bd0e1a04b44ee86d0820703e45c88855069103e60b2839281cf0d940738b9101f22e6407a80c5018e043c36c8b9711b209cc05780d7021a03f43ab874d10b607ac09285e7023e0d94083811d0d7a040c21486cf0a2e08d4317847d082a0a3449a8b930c9e0f02081cb910eae2e6408780fd021a09cc07a80af018a))) (q (ReplayFast.packedGroup 6 0x10645ce41bd80162b620ddc333173906e62a18b9c83630c545ce41af8016218a0d5c2391739069e2d68b9c83470be45ce41a18dfa2e720cfc5411739065e43d8b9c831321245ce41878fba2e720c1c73f173906064c08b9c82fb14e45ce417b903e2e720bcc73d173905d63998b9c82e71c7c5ce41718a222e720b5c319173905962d98b9c82bf14345ce415d87722e720aac3451739052e53a8b9c82932bf45ce414193262e7209fc7e7173904ee4c88b9c825b262c5ce412994ee2e72093cb611739048e5b28b9c823f313c5ce410b8fca2e72028c05105b1004e5c8889f00260f7417d87890d1e05ca081c4471186054c2dd824d011237c207fc9831726001c5ca81f10a4219a453085e90e5101c65c9864900e2133a005c00b173503865c9889b0c9e133a005c00b01c103de55f80b5063d03862288326816b2afc05a40df8e2220f2005c00b173103564ee867f05ed01e65c88b930e2e29aa005cb9100122e5c22886f5172a2c9c03c800b172622643ee800713be13ec1b283f106da212c2f98a6d01a2037c5c88899172e2c9c5ca85f314da277c27d88d9082e14340d080d514ea241c52785e10351037e1ff868f0d7a193c38687c102060c1206acb910be6034444c870b0eea1d3c07b40d183fe2e4205ac5d306a902865c885390826105c42480e3022a1c3203acb91113e05ca005c00b001226f2038c13f0741002e5cb800a80d720f4441820480cf2e6455f83188027003400980a905f5002e228832700f2277c03a84ef09ea13ec0358b950142002c228832717221b542ef80e108a223040ad815505b60c9c5c886d50bbe01ac4ef84fb00f201d43ae8b99164e227c5ca85f30256159c1f8836d00e205140b184c503ee0d4c176849900ce29b44eb80df0c3d01c60ad815505b60fc41b68b91113e2e542f9807900e2000441e860b0d7a05cc0d980d480e301c42ec40a181420db452e836507e102865cc8b27172a2e442f9800b016a03440d9842115fe2c2453b8a750b0220f41028765164e227c5ca85f30eba01e40508113098102d603c8b950eba2e442f9889f17322c9c0858b99016a2c9c5ca8b910be604ac2b3800b08a201e407f874d0bbe139c18a8365063a0fc4176842309322e645c8889f0be6159c0f1823f0482187c11b8487011e05c405040ff9722227c5ca85f3112e138c07081730836082c34780ff0e020ce42cc892c821704e420884c081c32e445ca81230dd9037e1ec83b681ab29cc48c811313a102d65938b91113e2e542f9845100f21c6440387170dda0d9405083f106da1af441e800100e224fa050c36507e20db435e868f107a0ce448384f280d711444ef84fb00d501c61b281f9015201dc038406b8b4201aa041c3270ff901ae5ca807917322364593845100d6159c22884f9025219dc1d5406b972224f42f9889f02d21d3428f846b118205e44c68a6d07a21aec483870d107a2c3c35e810b0226082c0d980aa80971e2449e403b86a22e7200acb270c59002609380090e7213dc4ef4009973203845ce8b67002a012c01d812709ee03840ad8795006208345ce8b67010600540478b97079a236459380090226237c5c987150b2e2a742b98485118e07944ec88eb085201ac170404b972e0f3400481131726012c05087e51539012e0708b9d16ce1a3400a808f078217d440b836d0cb100ee09384f704fe03845ce8b6701be2e4444f868d01060054047845717322b4405a815b00661b9c018803b17322e745b3868d0d6e035451f850d109228cc5cb88e7022626dc4da83c102be06e201dc04b11f61864360836d142e288c175860307662e5c23388e707d206e4593803b00aa205416b40b5973a2d9c22b80b517262e642298455011e210c409865107c20dcc5cb811f0901049e5ca80e1173a0c545cb40e181c2218a092c4fb13bd03862288b6701be2e443268b9500160054091874d0e9e03845cb412397222e542f9889f0d1a0cbc27e81230fca23c444288b4823f1f942fa403182b600c2041c86313162e5a00ac0df172200545ce80830fca047c51081b50625047e5cc8015173a020c3e8827f023e2054042811103ca1f745c98243042e0fbc0558219172e1f9c06f8b91113e1a3446c88491436285c0da85bd0d860d442cb814114a2131a08fcb97002a2e74041827f0fba2e4c3f387e501be2e443768b950d1a2d9c08f8429024a00145cc82df146e0f041e68467130226a41e983bb07d20fe4237865302760f3c0fd819f141e28542bd8286824b00545ce80830fba2e4c5cb811f01be2e443768b95085228dc092842901162e6423383d9150d04961038b9509ee1f5a08fc015173a020c3f387e50be903f652182c91b460ec46914083802a2e74041898b172d020e06f8015173a2e44041868d113e2d9c41280fd090200545ce8b99121903f63768b95173a2d9c572871281072e745b3843317310056431808302d20054005834a8107037c5c886ed01062e5200ac0df172200543768b95010711441cd401581be2e441048b9303c605540ad85a107ba143c2ec8001001605a400a850906a217b43f387e5113e1c7c346856b17322e5c46c87c306de0d9413f86ed036a1b1c5ca8a1714461d7c52a86a1031a10c41e587250cf6181c045827901060f8c07e863b040e10ec46e411d82b602b437340df823a218a06ac0df0da6) (q (ReplayFast.packedGroup 6 0x16dc4e78b9711b228643878eb9057e2e54483890b0f9a2e4444f85f31e12112c05d874d034205c40dd814502c607ac10884e301e23e4422285bf070a048c48c87b3006e24541008f1c809702245ca804912162e442f980a3120e0d941f8836d048606f45c9401381462e540248907121602245c885f3172e246c48f891701920f9c1b28ac7131a004422e82430026012c5c981b30bf2103c1cc812f022d032648b891f1236241c4858b97173208440a086290c29028e5ca80891722012427d890b024a09bc22b84510e72114c19c8b990146239c2ec820f0e1a071406440a3972e2e6446c8a19037205e430e823a809302245c8889f172a17cc5cb81af1432012409284570e7209bc19c8b990b32236405181250e720ce42cc826f06da25041f889370daa094a051c42d0146040436a82c681472e540448b91009204947bf8f3f04de112c76681771c6236d469b87fd0e1e3ae415f854501462e5c0d784570356368c52189a7162604146918217139e03a43f68f090a262e6446c8739067216642298f9109f63c7450c889f0be610b408088e70bb2083c0648007020e128c013813b0d12178c3ba85a3017201dc47240c98b422e4a024c1af162602245c88169020a348c5ca85f3113e138c44b8b97143234dc3fe8db5173223640f3846f1f2203241b18c0906d22e5c46c8a19020e012422b8701043223043be40c99c0e16dc10a844504c621d444487710ee603240f68640842b05dc71880891b6a34dc3fe870f139e22f44808b95172206bc5cc8f7f113e2c4c0b480f104ba028c78e8f3f0be63c2422580370e0207b434789e510de048c10a41e784d60fc20b4c25d01463c740d78f3f02d20d0469b80891b6a05dc5c887431b46290c3a687fd0e1e269c7848b971c622e5422584e917323ae40f382bf1a46085c4e78271088a3e4401b427181122e443a6874f02f22c4c0038a1d004d097605181af1e7e02246da8d370ffa1c3c4d38f09172e05dc7188b9508962e447668f2d1e5e1ac44a18a07141a24843228f9104e205a43a1874d068213a45cc8f7f1d72079c3a08d231b460afc12e845f116e15144e7822684e32c4c0448b91113e03c4138426b86da09aa138cb950112225c5c8889f172e086c2d88a630ce5028e5cb81af143202245c88b950be61fd413e80bf01460c8c138427d81122e4444f8b9514c22e5c0d78a190fea257c2f9830d035209c609284570e720e1419c8b9913b6057a137c70104db1ce4092426b81122e4444f8b950be606a415b868f01b107660448b91113e20f40ec426382ee38c4044879284a711bc1a042519e12144c5ca808902ee112c7668e311d7236d4128870f057e15140018f1d006e18c4113423b973208ec5ce4251811236d42c8424b9f22089a121c08901a21c2a120ca6708862e4a0f4c54d03d108fe5c98e070f3908e63128237906e28a471880171359042613f81090f3108ae32f86a301a5089e7668eb901d20fcc112c7ed0441088e2ab82228443155c11042239382002a110c9c9001507a6493800a83c71fd453081e88017002c0f18440843328dc56540d981b22e5a04bc591012d085e11489f881ab276c06a421197321aa45ce420193a609ba0fec54b132907d60ee81f483cb05dc57541e18d1e289a0ecc1770c19075e22b81fc835720445ce413786c61e7a083c0070e0504160bb8a4a81e305dc1bb8b9c8133148c2a3405780ae0542040c1770e4101b6036899c80cb25544ab83c480bf229431b884480a70d8c024c05306ca18245cd805f1736182402985d90091017e02f816709f22a3a02fcb95062208440038b9706d22e4402f8d231372074c0138b9880bf2e6c7c88137172a1a3c5c883491e3a36d47668d37032602bc1888b9b0e72020c34984b7042238c40038f09172e017c58083691d72112c15f854500ca2e545c88311043e13ec4ef40659b4611bc0828a4306b627e44e78b991efe03a4289880d08661fb41c288ab024e052c0318a1d004e075c38685e3112e086c05c8a0b01e2294c45b40639b4636d45c88df100820642005c00b0565017e1b280651736017c27b820080bf020475c80af1c6234dc10c87fd1b6a1c3c15f89a703ca019410b8b9b113602b4003868f16020da45ca8ecd08960d242f985451e3a0d8c1328b971e120844031805f09520e341ad8099043e368c2738a4317323dfc219880d0246049c7c8838509ea052c083881b143a348c2f280270e1a27e40d5889709c616c44ac861b139e0a9c01f85130fda06640ec80b8820f3c245cb8f1d1d9a2e5422585451be207843ac8e05139e189419a87eb0d22041a10fc5f311361d0c54a876f09c508660328b9b00a60d8c0b384f90719085e0568b91173613e41c6816104c9020609b8b9a80cb01940408608842b197417a41378e72014c1b18136840302b41c6806304c907fe1b68a25080107f627d84a0816736dc5c88089016507e66db8b91011237c4145400b86ea002c25740ff81fe2e7207acb9d0f4e105c59380f508d1037e06f8b9c814302845ce404380862e72030c0611739043e0878b9c80cf019c5ce4015802a2e72003c007173903be0778b9c83ef17ac5ce41ed8dfe2e720f5c309173907a63948b9c83cf0e245ce41e3801612d20efc4671739075e23c8b9c839f0de45ce41cb8b2a2e720e2c8b31739070e1778b9c837f) (ReplayFast.packedGroup 6 0xaf406880df1c621d9c21b869315f6273c5c98007173603845cc80e31d9a29947bf8e0500da0b1429f82ad1e7e115c4ef84ef09ea3c2404f80e1005e3c246d182bd01a2037c0c280f2813f1c7405181c505361fb416688f30bfe061419c88c500160e3c20a8927013e0752077c283042e3c741b4818506720fc475c829f082a10ac784805d0fd610741d1829c813f027c25f40e3844a060c131845709ee277a070c0e1172d01ee476807b048103865cd8b991726090c003825102520a240bc826f0a6e16045c884f9061d037e6f8802f1b4610dc71885c70d662082068cb9b172e004c5c9819f0496004c1218007042e115c27b89de812f2e5422582ad1e7e38c401b8097150220da04bcb9508960ab479f8e310a2600dc32b8837059a1cdc04b40b19726037c1a440978e82088a017cb930486001c5cb8b99005e2e440be80a9016203845c9800704862e5c5cc802f172205f4054817502460ab43a1889b01de08941a385f3012e067c0688217149203d420984570d06138c4a780e2812f381401785bb002637c431282af1a46111c0368e311b6a26bc57d89cf058a156c5c98f91172217cc44d824317321d0c077847b055a3cfc0ba816502460d2404b865d1e3a0a947bf40e181c211dc01340b1972e2e4c003824317322e6c5ca819f09ee089410b845713bd02a63448685004d00be5cb8b99044a2e4c5cd889b0486001c0178b95015205f40588649026213440a185c502f202aa058cb9317362e5c5cc82b1005e2e54054817d0486001c40180b10c9e11dc01340b19726226c12180070cfe0f445cb802f172a0ab444d82b10be6033c55f8b97005e2e542f9817d0486001c15685c5004e02f4385836d01622f2c0298406819f104c380805312ee1af2058cb9711b21dec06740a99b6e2e6c15684f901621c0412d80a9015a1ce40b082b5065a16d2058cb93173613e47188447011237c4126859115f6273c5cb802f117e381431281cd17320ac45ca8243000e0894784889b055a3cfc2e2844b1f223dfc03081a1042e009c22b814b0a16193c54b831705663c7414f8fa10e8212e435880b1006d0ace5c98a611462058a158c243000e1a24342802703410abe5c9889b0486001c0cb87470e922e5c0df802717310ab60048b9a81e3146c06280f085572e5427b82eb07a90a9e4c487db0e3a0712107cb11041d06160d7818482c706bc0b140f5835e03d206fc1af01bd03fe0d780fe814306bc0504063835e018a021c1af008501860d78060808f06bc0234067835e019a04ec1af013903f60d780fd173900e60d78038804f06bc0134015835e0052003c1af000d03be0d780ee83ef06bc0fb42a5835e0bd205cc1af017106460d78190806f06bc01b429f835e0cd213ac1af04ea2e7214ec1af05f90a6e0d78526852f06bc29741e3835e078a124c1af04910a4e0d789ea852306bc165428f835e1dfc5ce428d835e1ea2144c1af0865077e0d781de850f06bc2124283835e1f820e7c1af039d072e0d781ca838706bc0e1427d835e2b820dfc1af037d09c60d78849173906ee0d781ba84df06bc183419b835e066a135c1af1309098e0d78384834f06bc0d3417f835e05fc5ce41a3835e068a0d0c1af0341067e0d7819e832f06bc0cb4189835e06220c3c1af030d060e0d78182830306bc0c0417d835e05f20bcc1af02f105d60d7817482e706bc0b9416b835e05aa0b2c1af02c909760d7890e82bf06bc0af4251835e0fda0aec1af02b900ee0d7803a82ab06bc0aa414b835e052a0a4c1af0291092e0d78a18828306bc0a04243835e0c4209fc1af027d08ee0d787f4827706bc09d412d835e04b2094c1af025108960d7880c842f06bc2464127835e049a091c1af0245047e0d7811e842b06bc2414211835e1202085c1af0215083e2268b96841337c45c98e07074e08e20f6c38f070107ae1d6892083cf3c745cb8f0911de0a9a0f2c7fd09fe08a20ecc5330bfe1a7c00541c58f222e5a0d8cdb712da368c0d841bd907a0d220dcc49f092a282419f41af835e2e6a0d8cb911b6e1acc50841ad9b6e16420d5c68f0691061624d870082e3042455c41698f22268c462852482c72e4c00383111542078a08bc6af0599041e0c288ad0a59041634786790571040678e89490cad03c678e858c81a310a419c805307e10326314860e81470e0c4568184808b3c745ca838f131e3c84022404b9e3a3b342a783f307060892024c5730f1d004e5cd8b97172a004c10481b08027028c5ca80491e7e02245c885f3172e004c02580f1063a0db41f883690192034450e870c81932e6440d8d23172a02245c885f301e207c418e83a5172e28642258ecd02ee38c46da8d370ffa1c3c75c82bf0a8a241c4858f091726381c2db80c9139e1c340ec851301d218a42e18da3088a02ac0c486b700ba29146a489a30126110c1c78f910a4d03c65cb8b9911b23dfc50c8b95120e05dc48587cd011234dc3fe8b91113e17cc7188db5128e090c2db89cf01e21fd40a0817900c20794108890f0376348c48c882b1f22111421681ad04a2082a078cf0902ee38c40448db51a6e1ff45ca890b172217cc48382430b6e273c2898f7f17322e5c50c844b1d9a1c3c75c82bf0a8a227c536881b1a46032417881d9088a03c47c8825081e31cb412540c99732206c69181771c6202246da8d370ffa)))) (q (q (ReplayFast.packedGroup 6 0x2e4c121816d09ee00341128b98800b000c057820d1726090c5cb80090672105c00c80051732008408a8188801f2e5427b80031726090c0b6800d044a2e62006c0191726001c07d8216800b000c0b68b9304862e5c002802f173100167028d37032601b4001820d02da2e4c006801104862e5c004882d1d7205dc6f8824d0ffa2bec29e86251b6a2e44057827300be001c038844b0672105420b800f1e12231479f804300323e445cc8225004223640af82170e4a06fc32782310682115c691867f09a20e8409586d5071a0394105821b064a13bc27a8037000a00fc12a8237014e037415e82c90056197c6d189bf01da062c12c81468087000c05782ad105a0ce45cb84171726090c001816d041a02bc139805f0032001c0218b930486000c0b6802f1731010e5c885e717320a2401088d910be193c1a086c70daa08b2017c0191726001c1128391042d008600c8b93000e08940138129042d00665cd800302b2000c5cb80190292010c08c81a7068100665cb812d02820da45c9800717361b3c5ca81871732094400a8457121600645cb8b93000e061c1288ad480332e4444c85f107e20db44ef8125083e1aec03c830480072e4c0018b991736001c5cb80e300a60382001c02f0042000c5cb817e80072e4c5cc807b15aa00645ca890700060ab41218007172e089446c8a47042e070c1b485e5008901ee00c8b951216241c5c98b9900060ab4121800717222e5c11288d9148e070c2f2825d042e0da4022c3f106da19e433686a1161d00865ca801912162e645c980030cf20574350889b172a090c00383a10c9e00545cb4019972638c401780031732006470280131be2093c6d18767049a2bec4e7802100f63b3475c88e3172a112c45f8b910d6636dc1568f3f1a6e0fac44d867902ba06c452186ab0d5a1a8402e89ad0d9225741078b11016e1ae407888ed059a0114168829080f72e5c0bf402180322e44573401d86da07fc029840680332e4c5cc80030486001c00c8021172600bc001801d1736042400c867909d2226413f82ad030a17f455c805300020fc42f2836d0c161ce426940218512154409d8b96803b00645ca800303a62e645c98243000e007405f8027172d0066001867d172622645ca82ad04860064327836906860fc200ecb9311322e640018243000e23f42f28719037604d400e86c90d561a640aa401d8d361ab443540198be60d84327869d0d8d000e01780031b6a381469180891be2368c42680c3003238c469b80f88033000c6db8021172a2e6403d82ad005e00845ca8b9900323dfc2258e311b461d9c21b869315f6273c7668a65003a381403682c50a7e3cfc78e80990a5a3ae45cb8f090fda0fcc07982cd1e4207643b08f2d1e5e1ac450687411f22089a00ccb93005e000c6da8b9b09f200845cc8ecd172a00747188da30ece348c21b869315f6273c702806d058a14fc0a780891be236dc44c82ad1e7e090c003868f03561ce40388d3708e63dfc2748eb901d201743f68019013e3e44113409f8e8229ec39b8a7081330ab4380407b839602c2010c003173236d45c9800715aa2e5c112819f04c500760018db5003a3b340108b9b0a02224a010ce31005e368c3b384370d262bec4e78eb914be3c2200ece31005e368c3b384370d262bec4e782771e11000e718802f1b461d9c69184370d262bec4e78b930486001c70282bd01a237c406f809f0d1e34dc44d80ef172a3b340388a650a3a000c04c807b0d66050a001c0d1005e368c15e80df013e1a3c00180ef02623c747188767086e1a4c57d89cf1d9a2994702806d058a14fc00e81fd0a5a1edc5cb401d9a4603446f88b9b005e368c15e80df013e1a3c1568b930006007407781311c0a34dc44d8243000e2e54038851d1e7e00847668b9517260ab444d8d37005e09fc6d18f3f1c623814515811107ca01ec5c889ab0be603c416682d11f220a4c0228157031e074413684e2804304044a482cd05a2058478e8e05005e368c15e82ad1a6e37c45c9889b0d1e090c0038b9500e2147476680df1e7e38c43b08f2100421acc03d89ab008a2b9a010cb93055a226c3478243000e2e540388ecd1a6e014c0178da3057a037c6f88f3f1c6238145c881431356011439c810915720aec4368f09004105867c8829282872e4415e8df10a3a07ac03d41319726226c1218007172a01c412b85e902c62e5a077cb93055a027c02986ce803b38c40178da30ece10dc3498afb139e0af406880df173613a475c87971efe2e6400182ad013e2e4c0298e0500da0b1429f8df11e7e2e5c78480e10e3a028c3f68f910119006675c8b9311360ab479f8243000e2e541c780711222071416681d9008a0e0412b8aa11e1617a40f140039726027c69b8e31005e368c3b38d23086e1a4c57d89cf1c0a01b416282bd01a2037c29f8df1003600745298661135a097c3ed8b971726014c0708f7f173206dc00c800317260ab444d868f1e7e090c0038b951d9a151c03889ab0e82058c10780f10fda0b342a6800b124e3e4447940e1855a1b3a04fcb971f22027a046ceb9055a3cfc7188ecd01e60714166829311e60e042ff800b011a249a04fcb93000e090c0178b9b01c22e640718ecd044a3dfc09181271c62368c3b384370d262bec4e78e0500da0b1415e80d101be14fc6f88625055a3cfc077802f1b46) (q (ReplayFast.packedGroup 6 0x2264000836308a60fc44ef812506da14d4238870b100e06d201acb99001605f42f9800b055a001c08f85c502f2009c0af80bd0e160072018cb9900160a0c1128007051a04a40de402f874e000a014cdf1002700140094023800a3b32005cb95000b2e6c002800b015a00c2005c2ad17361b3c1b3804e800b0ab40028b9b09ee277c39c84550f9d001600280ad172e060a002c2ad001609fc5cd815b015a2e5c5cc88d900a6001419c860f0fee008c27b88e6804706bc0bd4005800610a40058033015a08345cb8b9b1732115c094814b000a0bc406485c305d615cc02a808f05ba1efa005c00300a208340178023085200ec5c88043001617cc3ea80451b6a37c41458b99172e08947848b9b113e38c427b82eb0ae6015c1b4805f0eb2273c02c8101147600d45cc82251736001c1218029023900d611f80650006002c3ea8f09004600bc02c81011476010c7188df1007636d41458b9b172e015c1b4805f0eb2273c2b982eb00a210a4022823f14be013475c8413006a09fc08e80550662081c048823280cb297c026830b092e3ae422b812b0826061401a827f0422066c02a8405040e254c03283c310a2175a02cc00317362e5c2b982eb09ee014400f812105ba125c22b88a70006048424b806f1732089413f88d902b600cc3c3806880af0ab4214804507f9014600180230b4210a45cd804f09ee15cc40982c105ba240a017c02f008a00ec6da8df105162e645cb8b9b008638c402b85bb1a6e1d640e689cf00a208fc00380e280a3008c78e80451be23c245cb8b9b008638c401d8db5172214fc0f38383018a031c34a8a5f0e3a1ebc75c87db01fa01445854057801a0b347bf87ed03d23e44479402f80060ab40118429008a2e644e6808b05d615cc4f8805907b20da40af833880470ab40228b97173208ec01189db02be0ce2011cb9717322e6c0058a61047600ec5c885f3008a0894131828d08ae04a4156883d085213dc01d8b91113e2e6403586bd041a2774017802280a72e5c112803304fe236447f404f89ee204c017404d97322e5c11287971d72236413f803d11fd009611280070486095c13e81290151002e022803b172e2e445cc800b1f3e3e844e6816f097612e42f38025055a000c5cc800b139a3e7c7d084bb008a10a404582eb0ae60b944f8836907b2057c2004025855a08ec5cc8225085200941cb89fb00450096001808b048a01f401d8b91113e029432f86190d121a14002826313ce27bc35f402382be100a005c045172e060c001800d007636d46f889b3008638c41458b971e1201140298153139e0b142788e071d9e2e641128b9b1efe3e4427b805f047e09dc05187ed0852168417584b30aae0cfc005892711e60b340e2805711b209fc36b8d37009a009447f804f08ae098c4ed8587020202e432b8023018e1b2c32280fc809f000c69b8429008600ec5c8874b0ae60bac27b8e3105ba06e408083ad13ba275419e8d22809b000c1568573173600ec409804d04ca080c185804f0ff6200404a82d5059d017e69b81e480a7090c0038b99044a2e6c25981830053000c2b98429173613dc131821508ae0a3c378802907190146121800717320894209818503ee0852022c003172e2e6c5cc8053008a08ec27b814b08ae00ec5c8889f04fe1a3c5e580ad044a10a42b9874b005e162416e86f106161864304812b10021d7404882070cbe084c03e808b077e13041cc8635039208ac02f8a61055612cc194804d00a20b3a02fcb91113e1a3c30c830d0d7a068c3f78651031a09e42b186e480a71a3c5cc8b97044a2e6c01d8b91113e014c11d826308521d2c4f789e70d79014e5cd8045800610a405684f70e720bac2b9802f05ba0b941854043972e2e6c0ac804308ae22e2021c2ad000605dc5cd81dd04d20a540578159046a07d4086824704e62e6411288d9033e10a410c8725043a046436781a704a500ee5cd80030c8e0aa201cc13f0811006600c81ce805f000c2c4826480431d3408587bc80331a9c34b81548023074c01d8286801f25b41148db70e86368a006c2ad1e7d00263ec8248800b09745cc400397362e6400180af000a002419c4005800600340028f1d0032057c4ea841703122e5c5c98655000602bc139805f041a090c06a802f0041003600880051e3a00640af89d7172e2e4c00180af04e6017c00481590d9e003c00684fb01fd00be08a85bc802300e4132400d801a08945cb4005800605645cc800f172e0014112800c800b00240178003015e2e4c139805f000a14d40294005800a13e45c84005800613ec0088b95000a2e4c38b87190086192432783d10e1a198c02283f0808700445ca8003105a112c7668e051a6e064c75c81771be2093427c87fd15f618946da8f911e7e00bc00b806d00222e5400185f3000a01141f8836d008501b66d18a430d022e5c784851301ce0b345cc8011172a000c416844b1d9a381469b819300da3ae40bb8df1049a2bec29e85450c4a005c34088e30a26041c79f80af172609cc02f8019000e0a2409180a9024e0e8440e82491efd014e00180191726001c5cc885d0511011613280391731010e00184f9015e0ce40088b9517262e5c60b802f04e6017c00c8007083e1af40508b98805f090c5c94011800605645cb800f09ee00341128b98801f090c5c94005972e003c5cb80050006) (ReplayFast.packedGroup 6 0x195c04e80191a4500b600382430511009e1568029000a3e846d18767049a3e447bf8b99172e20b47188f1d003a003c11488bf005a115c094814b0e4620f46da8a43004e001c121836b02820a22016c2ad005200140058023002600344168e311b461d9c1268229117e003c5cc8b9711b208947bf8f091e3a011c26284911c0e08fc08c8277115e028c6da87ed0896290c08b81af01b5009e014800b0046004c0068f09172e381c11f82770146112c3f686af044100760008b96801f00bc0018029032609341148759139e29fc7188017023620cc5464001805e002c0148023001a001409181270002381c26a8b99004e3ae422585f3113e111c12681530a7a151469b8f91005a216442e800f1c62189400e823f11c601741078b111efe1fb478480f3038a0b3447981e91f3e3e8435c881d097618643c28f1d012d00b600182ad000a00340058029005e3e4469b80011c0e13540138eb91732111c12681530a7a227c2f9844b044a048c093801d0dae00b4784803308ae052c0a48ad50106049441e8db5050a138c39387e90afe00d41b68a6107e23c743848253006e0dfc11c87710ff100d6005800502661af418e807513da09ec0d98113015500ce156800b005a227c2f98b99004e2364112800100660fc41b6803502661a3c06c4035855a002c0008b99004e00b401983f106da227c2f98225023e00d410b803b13de072c0da806a807700bc014800b055a000c0098023001a2e64112811f004e17cc44f802d000200cc1f8836d006a085c36b8447049a054c00e8f911a6e112c70384d51d7214f42a288d90246049c01d81fb03de18d40af8d230672271c05786ef1c621e1c031403b855a000c0058b99044a047c01385f3113e00b4000803307e20db401a82170dae048c01d8225023e048c21c8561138a098c054814104f61af201dc63b138a2d4c5a8857f0aee00ec34286bd022611b419c89c70e721bbc09282848077004c156836d04f61af41a1868f04f211b419c40358006002c00285a1028205e4386820d10262a4c09281a88067000c00580130dae2364112811f02460da43848253042e077c0c086d5034e276c0fd89c501ee187431e8280805b000c00580130dae2e641128001023e048c05d8129005a0da43848253042e077c0c0827106fe276c0fd89c50d4a0a845a5402d805e008c156800b001a000c0098029000a2e640948001004e111c1268153003a09fc7c88d370b42112c70384d51d7214f42a2889f0be6236411283f106da00d427d81250e72114c4098f7f034203642ec8033023a368c78488e713fa00b41148513118e04bc0d280a30e6236d43f6845914860204104808c806b00bc01480050006002c0098023001a2e640dd81290002009c223824d02a600747c88d370b42112c70384d51d7214f42a2889f0be608940918127063a0bb401a815902b6053c718881309c624f402481450926019c55781db155a0fb411e8d230d8a27b403140358016000c5cc812904fe227c2f988d9044a0d0436a88c7034204bc49e81c7055200cc0cc4031801629842e281a100d5009e156882d000238c40138103139d009e156800b000a13a41a0815b08262e642f980270d1e04140f083ff010a01dc1b48271102604942564027805e0014014889f09d20d043a880011c62009c11f8e0709aa22f42ad8155055a000c0058005001a227c2f984e90682056c3a88ae70dae3e4401e8b9911b209fc20982250246049c2d082530ae62ae440983f11efe0ba409282bb06da138c3b680750ede067440e86a1036601cc152865f1e3a034c11d88ca804f2b9c2dd401d939e38c40ac809a801318940b44001800a0ab4009800b0052003401180010e86368c3b3824d10ba38c43a7874d02f2216444c8007023e048c0938d37069217cc1148759117e273c5cc8225004e085c7c8888d04c2044c69180cf15aa010475c8db508960642000c001055a000c00585f3003a22640c2868f0e72033c4038125127900065cc800b00460ab40018029005e0014006801d1b6a0a2c69b87fd0eb226cc0008f910246049c04980311e3a3ae4225853d0a8a00d40ee80af0012002c2f98899000e047c09181270d9a05f455f85c502f2009c05e82610e1604f44a5867101ea138a004cda302b21d545218f7f067223141a081f5052a2a34784841509b612fc53f89e101d2144c0044035801617cc00e80011132001c08f80350d9a05f455f85c5015205e401380bd04c21c2c09e894b043d00d600580290026008c0068005003a36d41458d370ffa1d6471889cf089626cc75c853d0a8a047c0008f910246049c04980311e3a368c5218f7f10423c2403180370096348c50183fb0fd620a4336401d8006002c01a85a1000e047c37784f902ce2e640308225042e115c1c64001800200d4156800b023e17145cc80610076057c00e403b801617cc44c8007056205f435e864f004d00d6001814f04fe2e6411288d915aa0aa427c814d0066239c3ef400180060ab400580290026008c006803500622e6446c822504fe368c6da89b30516168444c8123024e34dc2f987fd1f221d6436b80010c1205c42ec820306723ae41a0820d0066014c524844b11c214f436a814902f2103c1bf836d0a8a231c4fe871902721a9401d81af021d00ee1338d231c6213b44ba806280030ab400580030be6))) (q (q (ReplayFast.packedGroup 5 0x83c3f6801d0022348c7c88e31002e3c2414b801914f61452004c8ed071e23340e282cd03b2088c3b08add14f60a8a003c00b055a007c5cb8b9900022e440078a61113e17cc00e882d000e002c5cb8b99003e13a446c80011722003c53085f30476227c08580090042002c5cc80011722003c0e5883c80431af44f781d704c500260058b99003e2e5c085823b1722227c2f9800910a220f4082889709c60a3410088ca801300140058a611722227c2f986bd13da07c2003c26b04de1604094806a800300bc0018b99000a002c006802900460ab45cb802108a61ce427c80011c0e135408d8e310206273c48084571efe168414c870102ce34dc75c88e7118a0ce422588d902d6292420a8f0906aa144c01f80a30fda001c5cb800b1732007c52488d900c202d40af8181063d001e6d1822f000e136c11480090599001e00f8f910042115c7bf81c1097e088a000c01f1732000c1568029000a00345cb800b0042115c08d8e31000e011c141826300023c740fc80b30b420a640138eb9035a112c15f8759139e3e4437784f90e72059c4738061067234dc784816b149210540d88119006e021c0ca4027855a1ce4380402189f2277a008c00b172e2e640e58010802b2e645cb8007005a050400a401f973208945cb401b805200bc11c8d3714850066011800b000a00344d58151054e0b340f681d8801f0ab4001800b003a16844168b970ae62e64112800f0e8617cc44f81970032006c00182ad0b4213e4377816704b5006e46c801f159e1cc4095801b0bb21bec09b401f8ede1da43b9827502e5006e001803d04fe15cc2d08413094e115c39c88130f0e035c02d811d0056229c1714019800a00bc1568029001e20b444f801d0072006470384d51c62040c4e789011e122e5c00d823f019a16ea00dc003004600340058b990036007c090889f0be63e441128f7f0ae63c7413b80a30fda23640d080610b8a02e412e820501821e9c3c381f30c3e2b3c4cd4019855a003c3a18b99172e20b400e824302fa09bc29b400f855a2e5c5cc882d003a00640a0800f000e090c2c08014801f13a41a08023055a000c0148005001a002c7bf8b971e1220b47188da30ece09345cc8d37045222fc007823f04ee007444f8019027605042f28369004e00f4274827f1f2215cc2d08f1d0bb2053c09b82e900fe0aec6da80730092198455887850cae0274691802111f900661568023000600a4002800d105a38c46d18767049a2e5c5cc8d37045222fc0078027113e00f4274827f1f223dfc2b98f090b423c7400e802d047e09dc1a087510bb211bc0a7813705d201fc15d8db500e601243308ab10f0a) (ReplayFast.packedGroup 4 0xac4d180f11e42009c0ec803f1e5a3cbc3588025141a2e5a012c03b1f22088a009c0071d7200940008d370ffa2e4400e804d048600b400a804b002222846918013008100960118f911efe000c00380011b6a012401c8d370ffa00cc75c853d003200844e78047005600d478e8b1101e2009c0ec82231f3e3e8401284bb00861e145cb4043807e3c844d18f08805336d402780291a46290c0218da2805300a44d6404f80522202016c02d17310136014823e80972e5c030800a808f0014074401f803e011a006cb971732003405c4049805226ca022c0290c49008e011805c8087002c5cb85d5173100fe0068760807b0014289403b8e822e62017c02f145100e6014828a806f00bc53f40358046238a019c0290eb100c61568338805700343f64027801a0b32012c6b91731008601185448033112c00540119216002a007ca49172d00265cb88d91731000e0058b97000a00345cc802f0052008c0008db513660a2c69b87fd0eb2001c75c853d089615145c8889f0be600747bf8463004a072c0088f911c0e00c469186251b4629fc4fb801b11c60174588820f0fda00245cb800b005e00a4011800d1732000c0098f7f000e3ae40008db5051634dc3fe8759172217cc0128e070c4a29fc471844b136614f42a2889f039600c46d1801b00ba)) (q (ReplayFast.packedGroup 2 0x5422b83690d121d3c0088825001a032c1b68005056d003615683f08017381c01280450062008c01b800f005e006c0238f090052368c015803d1a92351c006800b016a2e62006c0eb1f220032012c0031e3a00046da8049007234dc3fe8033000e3ae429e801900423dfc7038045006e00d40238f091622) (ReplayFast.packedGroup 1 0x173600046da804900723dfc69b87fd0066001c75c8019001214f401080031e3a004c7188017015e002c0008b91113e0074121801f005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000080000008000000004000090089004000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000080000008000000004000090089004000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000080000008000000004000090089004000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 74, 84, 87, 91, 100, 103, 122, 159, 187, 205, 230, 234] 0x44000002000080000008000000004000090089004000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j4.mp hpred)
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
