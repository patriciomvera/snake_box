import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235462855)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x107151) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e634c59873)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d2394628a5)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e80c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd7da8248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf0dda256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2444788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x102a03) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61dc39833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x102145) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xed5d3254)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2444688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d239c71867)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11f80e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744d895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61bc35863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf4de2258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b235c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b869) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1025fd260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd259d338)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xb2d5e2ba)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xeb5cf252)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca31452865)) (.fork (leaf 0x1ea1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22e454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4778e9)) (.fork (leaf 0x2022043c841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0x104147) (leaf 0xbbd702de)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023fc60881)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c828)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10d18f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x128820)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1005f93f0)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a432829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f43d83d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd5da4346)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10ea1b)) (.fork (leaf 0x115195) (leaf 0x148860))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeedd63aa)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3746d89b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21dc39837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758723e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x17a2744a81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbfd782ee)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436851) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10615d) (leaf 0xe7dc8250)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea5cd252)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea39462865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc2d7e23c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12e82c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb9d6c236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc778df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf1ddc256)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xffdf825e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a433829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x104a07) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x101153) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x105145) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xee5d5254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12789e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc658523e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x12222408809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf5de4258)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1181f5)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe75c7250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcdd94242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61d439833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12a8a4)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19626c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b924c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3a4738e3)) (.fork (leaf 0xf21d42a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4581300)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61b43582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c4768b1)) (.fork (leaf 0x14622c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbcd722e2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf3de0258)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10a177) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1308b0)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x141852))) (.fork (.fork (leaf 0xba15429845) (leaf 0x124818)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12b8a6)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xe21bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e638c69873)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf7de825a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x129822)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x122814)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1d439853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb956b236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf15db256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe3dc037e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xff5f73ec)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10317b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x139842))) (.fork (.fork (leaf 0x103145) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xeddd4254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11f88e)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac3182b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x18624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d80a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf55e3258)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x118629450))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcd593242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239464869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a824)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc3d802fe)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfb5ef25c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61b43584b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1cc32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4778d1)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0x107147) (leaf 0xbc5712e0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c460881)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12c8a8)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x108177) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x130830)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21c434865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x116a2b)) (.fork (leaf 0xf61cc31853) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12b826)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe2dbe37a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x73066)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c434851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10815d) (leaf 0xe7dc838e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b23544a855)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c336)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb255d2b8)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xeadce252)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623c45883) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c63897)) (.fork (leaf 0xf61bc3686b) (leaf 0x133836))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd219c32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4778ed)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274))) (.fork (.fork (leaf 0x101147) (leaf 0xba56d236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd256)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x104177) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xba1540e815)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf83ee)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a432849) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb6565234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e195) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2344580d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de39c71867)) (.fork (leaf 0xf21dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc6d8623e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13224444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436869) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10215d) (leaf 0xe75c738c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xce595242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10117b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb4561234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xecdd2254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b9370)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1d432835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc4d82302)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfbdf025c)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x18622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdb5af24a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239471865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbd5732e4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf45e1258)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b875) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x101dfc260)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622a452889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x124898)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1722dc5a8b3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c63867)) (.fork (leaf 0xfe1dc39837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e638c59873)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc157b2f4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1298a2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x104151) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fa16ec1cb069a13f204dc5a701350b6e4da855b0cf6196a16cc829032a20ba16ac9810db50b4e0e086a90bee17c2168c613036d0b3e3c08828859b20c4536882e857f25f43eb8828857b18b415842bb92b224744d142b9915622b40db42b79122224c4e542b3906e0aca15ac30d061e06d2151c2a310220ace41d81ba8563184445685f0855f19d452b866e855b042408581b8854b1f543ec81b6854726e4406819b10210a86185830903690a76237844685370e0c1c482998fa621ca14ace4b1cb5079e0f38c9e8513079c64e428583ce326a141c1e7193109fe0f38c9682a7054c5da427d82a62eca13dc153176109e60a98bae84ef054c5d641cf839e2e9a13ac1cf174909ce0e78ba284df073c5d0426d839e2e7a0e8c1d1171109ae0e88b8684d307445c2426783a22e0a132c1d1170109560058b7884a70844593425184222c92125c211164509261088b20848f05445824205840a2bd2122c20515e5081e1038ae68427081c57241d795ae084c0eb8ac88463084c562422d93620a8a04dc9b1013500fe4d6803e843f11bc4dd821b8c1619ca104c6770bfa1962101c77311ee1e7a0ffccb30f0a32d20f3cc93000232520eac08500f9074e4da86591476195a0e8cb7d03822dfa0e7cb9b0c2e2e720a9cba9038a2eaa07acb6b16d227dc5a040eb81d62d52005c00b16ca2d540a9800b03fa08445b280f5162e2c9c59c800b042205445b280f516ce2d345a78b41166a2c9410d8b1482a72cac4fa8b2c81eb2d5458689ef161d002e10f80f504222ca40fe8b1b04122c2c1028afb02a607440e981d503ce073c0058e591cae2a2a005c00b1531073e0e78aa683cf07fc55841d583ce2afa0e9c1d5159d07460e88ade82a7080c57640f5842207f40a88205040e2cf459f8b2b165a2c9c58b8b19161a2c1c57a8ae701ea075c0e98ac715922b0c55b8153156903d656b80f515a1087e10881fd02a22d445a98b41042e2ce45938b1904372c1457e89e915fd085e5a08b2b13e62cb2109c213156606f455a421383a62ada108cb1d03862c7a0fec15104122c220a8c211042607f40eb81d315b22b6c5698ac715922b0c55b81511569084e1038ae88423081457b42098412081c1018aea8413081457c420795c2000c571420595de06fc578420383a207f456e41d183aa074456641d583ce075455e41e783fe079c55741ff83fe080c72b8e551511080e0058a9683ff073c55241fd83a2075c56541d183aa074455d41d583ce075455641e783ce07f472a8e53150d07f60058a9483cf073c55141d783a2074c55c41d183aa074455541d583aa075c7298e511509075e0058a9283ab073c55041d383a22aa40e981d51c9e393454041d580162a3a0e9c1cf153907460e881d31ca2393c54141d380162a420e8ca9f039f26c454d400b935a2a32004c0091472002a0e6c009146e002a0e5c009146a002a0e4c0091466002a0e3c009144a002a003c009142e002a002c00513b6001a0e2c00513b2001a0e1c00513ae001a001c00513aa001a000c00113a6000a0e0c00113a2000a0dfc001139e000a0dec001139a000a0ddc9b3135e271a0dcc9b1135a27120dbc9af1366270a0dac9ad136227020d8c99f001506be4c9800a8357263c00541a7925e002a0d2c929001506863ce8006833f1e6c003419d8f32001a0cdc795000d06663c98006832f1e4400341958f1e001a0c9c78d000d06463c58006831f1d74001418d8c52001a0c5c627000d06263128006830f188c00341858c3e001a0c1c61d000d060630d800682ff186400341778bde000a0bac5e7000505ce2da800682e316cc003416f8b5e001a0b6c5ad000d05a62d5800682cf16a400341658af6000a0b1c579000d05862bb800682bf15d4003415d8ae6001a0adc571000d05662b7800682af15b400341558a9a000a0a9c545000505462a18002829f001c2a080048297001c29f80048293001c29e8004828b001c29d8004827b001c29c80048273001c29b8004826f000c29a80008267000c29980008263000c2988000825b000c29780008253000c2968000824f000c2958000824b148400441238a3e0022090c5190011047e27c8008823713dc004411789ea002208ac4f10011044e277800881ef11fc00440ed88f60022073c4790011034e23b8008819f0e4c00440c7871e0022062c2bf0009030615e8004816b0aec00240b385720012058c2b7000902be15a8004815b0acc00240ab85620012054c2af0009029e1568004814b09fc00040a384fa000204ec27b0001025613b8000811b09d4000408784e6000203fc26d001101ee0b4800480f3059c002407782ca001203ac163000901ce0b0800480e3057c002406f82b20012036c129000101ae092800080d302d4002406781660012032c0b10009018e057800480c302b4002405f8156001202ec0a90009016e0538004809b0294002404781460012020c07b000100f603b8000807701b4002403980d20012019c065000900c602f8004805f00cc000402d80620002015c02f000100a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2efa118c23104f209bc1338b90846311845de42138492115c2318245042608c423d44079bf209446fd4389871226da0a6c839106a101c159412b838205e40a6812a8a5306fc2c28580889b19dc226407d837e020c03e45278e920b92228c9b50cf61142258c1bf0172026403e43c583820f121b1c00106c5082610489b484bf1d3412f4203800a080a158c1c105610af60e082bc895b26fc2588a2309590e761ce8102871f22b41c740b7838602da292c4b1137d12ce25989be8a47196c4da4335866a26e2290c0010ec9147e47789ba8a3b23a44dd451b800a1e7a28cc8e51375145e47689ba8a1f073428d450d902626e2283c80f13710a0600082808a0320444dc44fd838e227a27dc1c102550cce19989b8866f0cdc4dc4339867226e219ec33d13710e5e0e3839689f3071431544f7837e01f201ac1bd006905ae0e2816a888b11144de443f887e26f2221c443137909c60e085f0800f001c13842e185c226da223c447137913d632b89b489e719444da44f18cb226d2277c653136913a60e689a285d30ba44db42df85be26da271c949137d138600489a689bb250c4df44db928a26fa255c4ab137d135e0df858089a700242934269936a19f448986568497157c4da420784d2081c5b98b6b02222da2103c4d3049613341038b47165e092422b8463048a084c23d82311582277c56144d384962d045a28207099b2cac05f8b2c8993319c2188c64898b35641f88d5a897f1c4452e871487fb1cac1fe44bd85860b240da44bb937e25fc3578448896b21b45378872895f2fac33f8bec874b0e940da421b8cee086a0bfc2af02fe19ec0dd44a9909e21544e5447b88f62b521bcc3791c3d12761bc8e1c8497092c5af446388c62c0222bc457162107ee0fb8a0103f5126609d807b03f1125661d86f11879124e6ac883d1ab5121661d86f71879120e44383f510de1e8c0db448185960b14437447f8e92158c33a447d98f21d3463b446f989230ec50a8c3c871b03744f880da85cb172438742558e461c42128c46f136d091e15a84b4842f20e441a89ca842315543dc41fd871a26fa0e8c6150cd5073e09f840482a70d2441e89b882a30b944db40eb837a153a074c7e10fba06da064cd0705f63422005c47d08fe054c0e78205173207441288247001605440fe821116f22da45bd8b2b042e03a45958b6901922bf2074cb05163203ac5958b6901d22c32075cb27162a2c9459d8b4d01d62d82123c247166a095407a8b4884a3095407a8251169a2d8c0058b7a88ff11845e1447d97aa2f12135c46117810816135847d04962d8c1028251169d11f65bb824b16ba2d545ba8b6b13f22da2125c20516962d2410b820783ae2cc2102c1d7048e2cda0ebc24b08fa11fc102820708f6075a23fc463160511f622b8b1288f72b4402c8ad288f332140038c8688ef33040028cc288e7333c1658cd088e3363c44b8d8c88cf37bc2018df086f30de470d84c51c310de61bc89be88cb38ec0e68e3c84a7390c0048e4484a3091c59d825308ae07f458b424784a21194231824688cb115c58a446395fa024457f4461936a2edc31b8bb883ff07fc4dd445b8c2a1d0c37144599876090461e4457961a169c58743178c2a1d0c18b44558f46221c2a987b888a7070c0dc44518ab2196a226c60b0ce1106e6e9841b1ba905fe335817f0cdd11264df894314ea2522220c04700b607d221ec06900c607d221cc4af137d10de32a89b4886b07640ed81b488631cbc4da4427899a08a40fb43b787720edc0da4419936e0b944f182e8882b1f1c3e881ba882726e43bb887f0fbe256c20742cb937a0b2c4db4411937220445358812881f20344dc432590660c94414440d844e06e2205c24f0e2110266e988fb1ba9101e34389ca880b07d44f281f88807114c4de4401937a111450e843e80b301644db43ff8d2e1a544e543118ff20c421fec6330d6e1c421fdc35f036e18cc38b43f98d5a1aac1fbc7a1036d0fd63fb87a110dd0de670c8e1b06f225844dc43f38e561c421f8c84d108e06ea171c2e3136d0fbe5f88c06845730ec1158c3c87db20cc522882c87d718bc38c43e9902a26e21f3c92507850f961d0831c87c720cc523883087c326d433b862d0be6195a1eac60f0db50f1e21089c8878b17e42f843c3937a10f45148440843f11b410f43bd887a26f21ddce03039238121dac5f9036d0c960b7832487671e0447243b19ba63754480890303750ebe12c8104875b06ec3b88814873f2254166439d93da03fa1a1c34313790e6e6958d40873336640e38d9a872338941c84395874212aa155c47505550e4e4db846d05c50db61b68e2e87230db4716433b867626e21c7c62d0c220b4a1c6c4b3142212a21c2c19103261eda0c2c9b50caa06143294381936e11b4172434d93120d3219dc33914320cea1bec6790cfa272a1bcce1909a6386a1bbc84913950db671481cb1c550d8e3d087f70ece1d921afc6b90d6e06da1aec2b912850d664bf834d8c2a1b6a16cc7f306990b563f582d513020b64370818103750d560b981ba869b1fc40db4343923e0e8421f422d845a0d063c289ba86630f6c50c83dc863b26fc0ee831c864b06840dd42a3854626e218ec4c309610c663a48712862f1abc4bf86da86231fdc0db42e785ce26da186c6af137d0c1e0e584fc86071abc16a42ff895a)) (q (ReplayFast.packedGroup 6 0x180430689b88bb738e412945c7840e08122d6c5db137115962e385650b5919462578bc686470c8c18f80dc8097012c01b80348c9f33cc67d464d921a242c0dd411196d604445b44197832e145a321c36906c9170e2e185c7036d17d62fa89b88323066c0c888328c7f26044c684b28c7717dc277463594820fa20ccc7bb03321ee20cec19d032620b2316c0c5069e06e20cbc1970a31182633b86090ce916d62da87c08c570bc40dc462988962722313c677037518966e685870bc2188e6ee8dc11b8d08c661d86fb1879075e2578bf481eb075c07a8230852b092c2ae80dc84270a5412582128c43339467d403381c200cc06e414d829a13f44e5418b8c16145c0c5867283130624278461f9b6a371a147c6ff037509f64dc8779135a0a3a135c089046a07ea0e8c26b04f905660e8861502b118766098c1a8c3730ec37f8c3c881f05bc0b3850083031b840c086da82e30fa40b8840e858f1dac29042c1858e0b040da4619812e02da2a8c9b50ab6247c2a8460d99420a3465146039b020dcc6c1460199421de465141738b3e20bc0b986e08bfb20cc0b788288bf717cc138415982b219ca2fac7710f8206741f445b5947a1efa08ec6eb0b6904665b58b69023204740dc45f184e206da2f7c637136917b66a88d6682b7058c0ad86748bd7359c6bc429f853e0a02022c045007d0576277815d09e117a66dc85e79b96376a2f1c1530371178629f847106da1504135839104f9177e3168631036d164660d8c2e874b0e944de45518f7629a43de418d8ab61eec0b1843681d715440754183831a060c371415f8f72057c3e043ad93720a8c15985910759176e15981bb0ee214322ecc4c70955175e2ae89190f7117564dc81bb0566164428645d38c2a16942e2c9890db517060db85b101d516d630686e28b671c3c52d87148b6318ec31c81b68b5f18d431981b68b5b155407545ab8c660f122d4c8a3114a06da2d0c76d0a41166e47b88f9037516664da863707e50e9621f8a09088d0e8e1d183a486e70dcc44789b88b2f26e443f840e8b2b18bc3918716857718ec2e6870e839b22140e687350575022e04580e08b1b36cc6e445479b663712142cda91b0a0a1229ecd5f1ae114ee69a8d4e8a7334d46a445379a1a348a29ac1ff19ed14ce6708cf688e7338467e4249849211ca23cc47908e514c66208c548a5f310462d452d982e30aa295cc17186109de13b8c0684ab09545f1451597962f8a288c25517b9139e5e58bdc88eb11d429e8d3688eb09fc29d8d2484ff09cc29c8d0e84e707fc29b8cf883ff07fc124827304fe32a20ffc1ff19c5092623a82490a6a31b223ac4670a66315a233c4650a62310a232c4610a5e30b2230c4610a5a3062230c2770a56302213bc26508c22fca132c25504ee2f7a0eac1bf00260a840ea425584da09945e6417d82fa09544da438b8e6a0734445891d12da268a050c38b01410c0623a8300808b11d402243bb8a2a139a154c5150551098628a82608523144414841d783ae151a118c1d716b208c42338b7084db075c136846516b50de61dd83788a870eec2a1453f8a7e150a2c3cdd11bc1160e6e78de08b0337446ef457f9b9e377a2becdaf1b7d15ee6d78dbc8af335f422b45779aae35b22bacd551ad915ce6ab8d6a8ae335546b5456f9a56350a2b6cd2d1a8515ae6968d408ad3340c68c45679a0a346a2afc28319d911de23b8cee83cf31840f3455798c6079a2a9cc391899153e61b8c4c8a9b30e4627454b981e308a2a4cc111849002e0058bfe8a8f2d6413641d78a8e075c5994547965e2d1a129ce3304a509f6718825284eb38cc71b426b9c6238da102c20517cd09161028be4801708140058be8840f09145e742058a8e09ac13e8275040e08145cb4547848a2f4a2a2c24517a1094e71a825286db389c1b643799c2e0de22a1ce1506f11276709849c8a83384424e43bb9bda0eea29fcdeb077511ee6f4847a88e3379c23d44639bca118a22bcd8b08ad0a266c482888733361c1cc84711b250e661cc8d9e8a7b348429dcd0b0a7333d429bc1ff19bd0a0e657828288ef32c4141427b995a09ea13cccab04f111ce653827283ff09fc2398477194a07fc65b447788ee3312239c47319a5079e63a81e684df31cc137447d98e209ba133cc6f04cd11e6635824884ff14d413f847918d211f463d447988f2322229acc530a6730fc298cc290a5f3054296cc050a572fbc230cbdb04ef09945e4426d96de08c2132c46708c209dc1368b8f16da0992230c4611775119e5ab8465965e2d0a109cac304250a56560821284a70a5412984651c81094e1298e48852b0a5423384651c7d119e1298e4687770eec70084671bed0eee1dd8e0a88f711ec6ff84671be911ee1dd8e0888c7118c6fe84671be5118e1dd8e0688af115c2388d9688af0e646d14289851211c46ca428987323682142c28508e23642142c3991b390a0e141828503fe32fa142c47719990a0e2398cda84f709ec14181ff19790a0e23b8cca84f711cc66c427984f209ec0ff8cba84f711dc664427988e6335a139c27304f207fc65c427988ee331a139c47319a9079e0f3827308fa320a139c479192109be144826f08fa3202137c479191d099e142826708fa31fa133c47919190926141824908fa31f2124c47919150916122827b040e2e4c139424588c2) (q (ReplayFast.packedGroup 6 0x311462c826704f233ac337852d0a6211e46738d0117b212bc0ff8d170a96153c0f384770ace347c694856d0c1226ec6e082af19e619ec0dd83b10eb236c4314824907ba03b46834753890e127c2e485cf00c207cc218873b0b7e2d043a94761876226ea3aecbd9095e1d723afcdb10ebe06ec3bd8db10ed2148445988b1117213bc12580e306de17d23afc9b50cf6156c346475d81ea18346068c1f1866081c12a81d71816306c2378c5d08fa09ec6178c4518b2099c13c8ceb0cde14b4298847919ce34040ff8d170a96153c0f384770ace1fbc68f8d290ada35647108cf304911d6e68387511a111d662d487690a411d5e3c089ba8247049409181008eab342468382f5136d1d4e51187ef1a3e13246288227184e304c24f8c0116562d5407a860d181a307c6198bc5136a01945b4820704aa075c6058c1b08de317423e827b0d0e30bc6228c5904ce09e4675866f0a5a14c423c8ce71a02121c21e806110ee33742398d171a52152c2a781e708ee159c0f98121046a08f46ac848f1c4235bc2508e0f137a378c2828d450ea621fc6984753873615c469e85791aa2359c6bc82890ab215f417c4273978a26d45ec84af04e50be64db8cf30a66344c6938d391a9a358c6ba83990d1636ec39b82850a7a14e429b8d071a120bd417c89c88ea30be44db473d8a7a0a1239dc9b50e721aac3d086ee8e7318bc3a187168e6f36dc32c47358f52342237fc71314ca1c421fbc7a307ed1b862cf86ff0dc2295436f4731816a06e2397c1f300c207e2394cc27092a30bc6224511968214422edc55f18ba15a423e839b04f615c4674857919fe15ec68a857f1a5214fc69e836d1aa2176c6b383911af21504144872788e217a62ac85e88c330ab430c440d844a1032392ce23131a3882390c7e90fda06da38ec7ed0b46135a242cc3b187a121438089ca8e3706dc1af85cb0e1d1c562e487148c53113c314446f989611bc6138c2e87eb21fc3ef866d07ea06da38ac7eb112a12d2385c3890fd612d2334c7df0cd11c1e118861b03751be61278318878f374c6ea841b078d0d560c086e106aa20b2328c2b90ca11bde41e8306817302e405d81b48d9f108c4dd81b912021b3a37ac5591b711bce1fa886f0f460d7a378c58f03751bbe2e685cb036d165e04780910b2d03f607d89f101f91bb6444887f06711bae4c0894c867b26e419e89e7066d0fce2d783f28dd31d1436d46d780ae0e4a364c88910dd147e4dd851f14ae1472163c5090d920b1c36b86e906be26e43ef866c8dd30b1c4da87430b6514a6027839c881f26e420785288dcf1a9c4af894c8db31abc4bf894c8daf1e8416385090d9226e43ef887f10dd0b1e36489bb0b9a172c15c81c1036e26e43ef8781058d1b560278102858f1e8416346cf800606ea366c5a7062d1b2e3c085208d93023c24484a3136a1b244da86a70c691b2609a81f308621abc3a1862f0e2d1b1e45385a08d8b1d0c35787168d8716fc443886e8d8304d41eb45a18f42168235fc63708851af612781f28d77180c15646b58e9a1abc2d946a98c5e0c62352c88910fe0cd2351c1b705721e043d085208d3f16fc2e7810b01c91a764db815113c60ba234cc7430575194e450865192fa253231ac7430b29013607f804d01f518964bf84dc8c1b15141028bfb17f2194428a460383e601d40fb4535821a043c4e44395937e13041ca435d937e25fc1ae4511822209b2283c4c706690d46444838906a221da124c20717c22fd46058c1b185e311462c826704f2092429a8ce70a6e33ec6888d271a7e34ec2b98d530af2359c2bd8d790afe0a2429f855906da36e42ed8dcb0722376c23885408633172418c4407937218d42834277880e1892109c60d17b2084c5a0851107de194413b45e1880e17822bcc6030af10a1632986030509118e20384628733180c1cc45458c1a151223cc60108f107fe3068601042607fc67e42798c0209e2233c60d0426119c62d427b8c0209ea2afc6010abd09163068244840f183410342558426183412a42058c1a081223ac2130c02183423a8d4884e71834300821304e5092610986010c1a092229ac2130c1a180429a44658c1a084c232427f84261834300827f1a451a5e109860d0a211a56109860d08ce3152349c60d042609da132c60d04260992136c60d042609b207ac60d042603d2230c60d04261184618454b8016152a2a4c00b0a9114fe203853e86f3101c1bc4543880e150a23dc40708f511c620384708afb194c2be457b8ca615ea144c6030511115e3018d7f08ad1a2e3298daa8ab3194c6d6428d8ef20a344dc4451936a11442ac867b0d151a3e05e81008d1b26d4291868b94a610da344c9bd08da05ec1de4687987608fc61e46859372023c26883328d07167c416468192fe185437145e596d617945b44169907605a4417464d9ba619346ea46719ba637544828909056d19be109860d04ca12bc1f7466d8f4619a643f886e81bf037c4f280e28ccf33cc68b866599f6337467246638ca6180c6d88cf319ce33ec68b8d291a7a35446b38d79051236b46dc86591b6a36ac1cc8d751ac6353469c8d270cc3344c66e85328cb3101c6e686230b0e150c238865786da15041c885da8cab1b7452f86da8b8f23ec4dd400b8c1a2f142e3800a8ca726f46d283a71b4d18365c5813f1719101e20389bc8c03) (ReplayFast.packedGroup 6 0x10c6633824f18c9081621882050d422f82102c20517f11a865f58bed141a2f62345cdd30492375232dc58f05450be617c83bc8c77094428b463186d21b2230cc7430c7a1c3a306c87f11121bb405883348bb326fc15085d88c0302e40ea43e587ca26fa2fac9b700ae0e0c16f45cf8b12135a2bec82914e220aa02fc05f0bd6011c05b457b97ea12bc4da40e98ed603a429045798fe20b3a2b6c4931ac50dde42083768acb26d433b85ff09e115663ba84068aa70acc0dd877f1065153661d823b187914f617c83c28a2b180c0dc44c98aa6153461d8c3d18662854613449b90fe1f7c43c44879a0e1f3c6844475936a06f401a81b7049618ea1e4c5790791115e22b83c884f3115c2bd426784ce09e2218c20517f50f262ac857c86cb15646dd428386ca357c6bb427b84f618041418cee875309ec675439984f633a21b2c3990d150a266bd828886c7092c32d42f984a226f2152c10b0172038a0c5c18b13750a663ef86e682471f5c091428591561dfc1b142738c6215920eac00d03a9098e3fb86c68493109436742458a8a14520f5c9bf076e12aa0ebc3b70501072e4be89ba831f35e41444161854a06dc0c7883280ab015401a4157832e06ea092c16102ae19d2091c95f0d421baa090c3a9075606d208cc38306c904064418298804700942df8687093e3004609854b144600945278b55017e2cac07a860d181a307c2a98545091e008c42c88610712337423b81190246007c00e84c90fde347c7108d6f0942383c2438b4101120ab412a80db00ba016c6a28047012e04841278243184e26d45e28c51186619bc0eb85cb0b9a079c4db8cf3189214b4605855f00ae31742988c1b01fe11f423c8c2f0e9a049413d8533188a33a462c8cff04ce159c13c8ce50cce33ec6948d130ada349c2b88d3f0af235446b38d79051215642be81cb1bc604043b6876b1a62198a0e5ca231ade1fbc68f86671a5233cc66e853319ca33ec6898d271a7e35446b38d790512156409a89b7091e38842508e0f090e126c0e58cdd1c420f2448c83070f72092c0718de305f234bc18f8d30839707ac6978d3105420c7c06f824b0052009c3dc8403039626f20f5cde30cc5072e2368442820318242d7871681b704044f08102804733742648687093e3004609854b17b209140918023136a036c6068c1f0aa612bc5e2820717c22fd46058c1b186a11bc2ab855f024207ac5118025149e2d541c484770232007c00e87ef1a3e35bc2508e0f091e121c4de850518a216fc2e78c5d16822cac23e8243055a1194230827b0a623114674847918b2099c13c8ce51a0211cc2b38d171a5215b41318cdd0992304c24f8c0117b209140918023136a036c6068c1f095e2f141038be117ea302c60d8c3508de26f46288c5d08fa09ec67486870232009451185cf1656293c5aa85bf168211846228c5904ce09e46728d0108ca14c423c84731a2e152c2a985570abe159c3f78d1f1a5215b4121813f0c5e10c42e68505026a048442c886108ee123c7108d6f0942383c6f18273147a2464489891d0a4636c433c87ef1a3e26dc02982a11a8a34bc15b8d3d03960922139cde319ba13246098c0117b209144da80db181a307c2578bc5040e2f845fa8c0b183630d42378c5118ba11f413d8ce90d0e04645958b55168211846228c5904ce09e46728d0108ca14c423c84731a2e152c2a985570abe159c3f78d1f1a5215b431782db08ee070c7108d6f09e219dc0dd87390c121d9c3e08193136e148402982a11a8a34bc2fa8571116615e46d8857b0cc5098e1ce8103184e01746a282730ae2344c2bc8d2719e634fc13f8d511a76359c6a68d791ac60a246ba8559073215f43458dbb1bc613246098e210e6e19641428db50a7a36c423a83c9060e1d5a12fc5790af5008e4de849f090e17ac023805f004a293c1c480190a0a16fc2e7810102060224135861901ca097c1258023008a098a012c025136909262b885790af6092417c4759881226ea3abc7550eb6272223bc477092626e23a9c10113c60412023c04700b607da39dcd630e5f1a2c6ba83988a271cac130406380c6144a37fc6090e1d019643f8480804b288c3f7802500ca21ba2f5c06300d207da032c7a30f4217aa02fc05f00ca07da313c67b0c4d17ae30487430b65036e2578bf8804b18bc0448889093e121c2f580db093e121c04485eb024604d437f843d03ee016c01246ff94461fbc25a40db910e10f406d40258712225443f89b90542009401181028c33007c00c840d012e02da304c6ad0d5606da289c0690a2517ae032851383ee10c437f450b803e007400c840d0c3111de6ac834f1ab5046600f801d0231048e24f8487024626d4397862f087b10c4130c71314ca1c42124c55903ff35442f582888247121c24f8405093e121c03081f30242304c3438227184e01945b48235047a2f144da843d0882070c51187ef18a2172c26485c90b9a16fc2e7843116aa2d04595873b02461d4c1c488590202040c3a6805913c2097c317873904c2182435585130dde142c0ff87550ebe092433d82af137509263b08dc1091e288c6b7849f180212847078de30eb907fe6288c27093e30045e289b514461fbc3178d59091e38846b784a11c1e121c24d89c91bc61d5c07a860d181a307c619820704aa075c6058c1b08de317423e827b185e)))) (q (q (ReplayFast.packedGroup 6 0x19d629185850d2919a629185850d250996291826481eb148c07a43ef8b0a0fba230c5850a4611822a5c5850a95002e2c2800b181e30921b6c5d306d90e462e983908cb7174469346578b0a3032329c585181518762e88d2889b7135426184da8093012401a44b3937e12cc50984aa8287050c27d427f8b0a17442918cf304fd17a62e985430cad17961158c268bbf311c609852c846f08dc4e4452f8a5e099a062c1350201019e062807b037100ee033803b0e61176e3bb84788ba738844c68e228ba334743f78d1e8b8730d423745bd8dae26da2c5c23f0b1308ec0dc458598021ac4601457b937e130418284aa872b26fc284830507290f6e1ef8a0107b5102e6b1840a899b359c266456b8dea372a2abc5330a6314c41fd4549809610320d0c193033e147a0cac1950342147a2a3c52316aa04441324521905a29dc41544558b7e1152288c1b70e421482095c135025509b6291826d0a21148e59580bf165914061cc8cfe89af13041d08395142612ca266c18f0e4d122e29a839c853b100c14e447d8e96248c27041f5827607d2136c26d01ea17945aa4479937221fc1f444558e561c4a139c7a304e510c60bc817b0569104e3a785d2881f099c6228c5888171cbc6da42678862099a1fdc43108f10fe6218847c876b10c42ab41e78862079a13fc43104fd0e9e6e089bb06ca372c13b85871b6a17846d884091bb50af63d183f8856310c461084c91866079c0b285da85470b1423683c284df339468081d10ace34a42b58d3d0ae2354412f8d670afe063c2f485e083a3340433341b1937e1fac26e4165989211bc24a861c8227045408983dc820313440f940e7874e26f2052c69b0c69028e41d8167105d024644a83b480c7375c6ec84091b62151a00bc0a30612005c00882b519ba039c5ec8de3094e300424584a10fde351404a80a500021c545aa84cd022203d42a2820517c230342bd8c0b184226d45e28101095e2d041098c1d186a11bc23084310e2a13345aa80f50a8a08146008c0d0a922f842bd8c0b184213242ab855f0c5e12bc08889b910fe16b467980911a3e1c942498d2f1ade26ec6e0897d029a36c40e8895f182611946238c5f08fa0e6467f8567073615c412f80630dde0ac409f86bd0e71018e218862f19e626dc0488d6f081607cc301813f057a0fd42c28165062e08ac031852f02d2099c68a8ce51a5233ec69e8d111aa2349c6b38d39031e353437a8d631b961cbc2c381b083a310c407a8545040a3004606854917c215ec6058c210992155c2af862f095e26e443f85ad19e626dc0488d1f1a5e35bc4a688ad0dde0fd4207858b02ca304c18b840b08ca08ac0318603188e14bc62f826704de0ea46728cff19f6159c333839b1a5215c469e825f1aa2359c0c786f51b96161c0b48d111a4e34e46a68d630e5e06c66da86231b8e11c41bc836d03a20e4424e84631bae05d66e98dd512061a2a0b4cd071a120324315414d92b6194a051c9b50612005c00882b5137221fc3f780010c5e16b426b8309002e004415a800113721404052848b012a0c2400b8011056a0004051809d0fde129c07389b50c5e26e443f89bd0be605d40a6838902d226e433c867b0cfa162415141698e86164a0a6c413027e26d42fb81cf137221fc2f981b102ea04c4094887310ee115433c867b0cfa190431382a3056624cc4a889570a1a05a43d2814d0e960fea22ac3d9023e01ec0d883d70896113c20189b50c5e26dc4dc845505460acc0dd89330a1a1b843d68223086e1c0c33a867300b2094416f837f0a451406377871d07e9135e3b389b910fe16b44da862f0dde12d433483f509ae207c280850d12a2255c3d687ab0ec613d22d6c6f30d6e1bba2c9c6750ce6016412882de8b1325444ab82b68a470e1c4e4445587ae100c1ec89b50c5e000c2ad84370eba1c0c04486750ce606e402c8251018205421dac5c3036e1e8c43a43a58a4628f427841d381820ba20d8c145029616b2080c9b50aba26e443f80910b12164c2c785df020226d42ef89b910fe256c1d289190eee196c0e9845507690406080893312a2255c49c88030b7a1d9c09f83d70eba100c3b183850c4d04064dc8593012226d42ae887f0ed226e42c98091136a157443f8839106e196c3ae813f03a609a429181b10e66174415b81008ed30fa43b8865b0eba04fc0e985230f5617443344385870a20ca3b3c2b1137516f60db85bd07e91d761eb81f308061d723b2c71f0e5a272a378c6f11371196e33b89b90cf6196c31347638cf219f415b475f8566154c2cf82cc8ebb093c21b46f18de20a8a2acc6af0c31142e044850a874b26e441b855880c70224031850a81cf005c00882b5061226e404a809d0146029400083a509420294051809d002e004415a830913720004253848b01ce1d721d2c9bb130212841d289bd0916129c3f7875f115a1bbc3ae475f8db2257c4ad8939136a1d7438a80bf0dde26dc319861300ae11b4364838105be073c09f838706fe0f64060807b023e0ab43148257046e04142d386de8ebb26dc4de805708da1c2c16f40e7874a26f437785cd06be26dc4dd805708da25f4456838105be0a64073838706fe26d422786330e6e073c36447378452088c4e446eb812e1d4a174c9b705d2278c0a846cf9a0e105468446c98c1e09c2363c61304e1138e26a84c109c5) (q (ReplayFast.packedGroup 6 0xfdc30989ba86070b1c2c484bd00fa169c1818615137516262368875110209643a6805713760b1c3ef898110fe1abc2e585cd0946122415c858907120d6c1fb888f0c261b8c2fd858b00061d7a2c4c5cd0b960ae4357846d05be16241a0856101d204fc3ae45898d5e172c2e6846d057225fc16f80a70b9a02fc1a0808701d206d4377817b0c261b1c02586e30b12073a440c64310fe172c2e680bf0946122442a80570fbe11b444b889b05960d6c44c88811375226e32188550912128c05f85cd0b9611b444b887500ae128c24488811375226605380af05c1225e43f86af00ae1f7c084804d020a0d6c02d83f71376223e15c8123039e1b1a440c9810d5e172c2e682b90246223c442887f0b9602fc3ef82ad037203fc44083ae911f223c00d813b080a162c22d488f90fe172c05f87df055a06e407f88810209221611288509103000c1c4835b0b4e0fdc43dc87f0b9617343ef82b912fa0b3c16685ad0566181e30385fa90eb029c05782e890db1abc3a1870e90af11b4344885307791f0e3e18dd290ab190c38a485382f206d2428c13b0809190e162850908da0e8432184310779190e28482c508da02f41c186430bea021c053827d05260aa4116484f889e112c1e68737080921262df8710908b31141fc47cf8ae21fe43e748418bd606e2128c251137920fe5a085468e0f34542b74183937618540ac86db03061b8a1acc9bb12fe18541ac868102b2060e0b681828de305a40e186ce880f16944174197832e1bc2135c16904d61d5a0cbc771080d060e28b8197030606ea267c5370a6614c41b5c7070006198a13ac4cf06d5094e13a8252907b0ae436c482b846e14c2412cd630511046605e811887730ea467f43b783ba0ee41db82b50fc11d2e02c82ae8963079425845f18b6217c2372ca470dc916a666e874b050516862d485a1036d1dd60e284148b1f163c3ba47fb92b61fea411c8a30b39207620a87b6902b339c66e8600902717342e586ef0b521dbe3b786ca902318540cb480f99ba1cca137c77b04dd203607a84e69017345432b48099a8a14e2402c4c7011e07da401c5311a5e148a3ffccdd0c011e7666e81690f391fee45086d88f37304c60d852b0f35193e6a98d668c3b193c3ca460188e6196c67985328b9f070437743fb9826119429885e507f511e643f84790b77290c28644598b76173a11bcc3b187a116411b426f854209ba1f1c21707c50ed600980150c0103a63d0813701d109ee1da827a83cf079c13d455f876a157a1b6c1e70abd09d61b682748adf18742b747f98c3a34fa32bc61d1a790816102865687f3317c1fc465397ee194a158c00b05611da63b489b4897312e44df44d789ae26fa3fbc9b70712015c17142a3854626f2385c3830e150d8e09f83628feb1aac45286130b55019e03480668fe704fc36344cd9aa213323f8c41d083e0ab23f6c0ad05591d9e29a876713911a3e29a868e8fcf1ab42d187e58e860d32294c10b0a5115860f0808303e503ae2b080ea8fc3020c25847dd81061af23e7cd510bcd174e2e98dd48dd3169437447cb898612aa3e4cd671a8a35423e2c29705011ea668480c90f52376a33ac2ad01fd0206049808087f719d41fd47918f22374a3e1c8fd1ba909be6a2826e8bcf097c6b385e689c3261427047b1988a14ba3d7cd451a99146e159859b0a3606ea233c35f0299099e23382668243130c09084aa8f5737541d888cf0d0517862bf85e08f531f442294775907614321cfc3ef0a5505260a4839e872311c41c8451b8efe1dd428d474f931216943a786150ca9196e689865a8f4f1d3438b479d99ca1e7224ec49518890e461bc846306da127413a839104a5114e6e98dd50762109421184528f4b063c37a858485cb1d14172479f86ca372a124c90304911e7667d87948f37177c1158c448f3331741fc479797ea194a3cacd110cb51e4e0ef81e103690d6e1c4835b10ed09be697826e8f231de46ea478f87de30720a3c14702d51e361f7852c890f341c68484870f96272a3c5c49d0721155e2ab85368f13339c67d47878a5a14c23c2cd4d0f07344432d8d388e53341c1788d088cc3198432d415782b2055a2efcc1d184e1ca461785de8efb353439d477b98b2099a27bc3ef183a30ba040c08109ed179e0c7857f0dea062e6e58ddb08e217a20abc18b02ad17862f385e08ef3108c21281b88ee7374c2e38dd48ed319dc2ff84f48ecf095c07f475d8d8e1bba3a5c7330a711b0626186c08a1f337413f436b86d6143a25cc4d909721492399c5330a6d16763b586ca873f04e4159859d073d1cc64df830509ad13863a584e08e4f1abc39c44fb826a13ea392c60f04e105fe10d81bb0ac605fa1f6c77f07d91a0e41d86828b9f1ab42e7432d863e0cb425946d79202146a34bc57104bd173e2d185ce88230acc2c78410829b1f5c0a6466199e6339c67d86608d2b226427046639876162c61e4659838606ea024c0370091174e47e88ff1395018e4dd8dc11b8e018a2a0c541072112de4df84b709b214922e8c5b9112a21d2137c5d10ba609ba158c5d10ba60ac21d3c5d3074d09de2e982768b0b174c32c45238ba6174433142138a461614109466f8b0a148c33745e18ba6178229bc5d10a6d119e291858508cd15be2e8856e873717441cd42558a460952232c5230b0a1192349c5230d2d) (ReplayFast.packedGroup 6 0xe6467f8567000e01040ee84910d622f141e7844b077e142443f858b05361f4c1ad87a10dde378c05f837f1ade13fc28284c30246383c4dd860f131203dc2d387430db503de6d884931a8a33746288b5501ea15141028b4102221bac610866f183a30d423787990732002c264836d19e633fc2b381dd0bbe1dec333856f0ae2097c6728cfb184e374c3a88dc10afe14fc129854108e2376c6e586f5031e359c6a886570ff234bc30083290a5a0c1c0f48c12800f0bfc4c68007022e02941e540078c521d4429a82570486169c2be882f107603dc121844b0806213c39b87230bee05ac00340f78682177c0a8877b052a199c697856f0d2e058a021c44302f62f143378c1d186a11bc3cc839919fe159c02187a10dde07046798cdd092635140f081dd036a177c04382870ef605446978ce50cce0e6c67d86570ae235446b3818f08ae0612021c2ff131a190c0a8804301e2088401f404396aa03d42a282050dd6308460e8c3508de1e641cc800b09920db46798cff0ace02fc2498d4500ae18d40da82871a5e0e6c2b881fd09b20ebc3a8810b055a03b407b840d0276051a01fc9bb017e33742498d450bbe1ad43bd86670ade15c40fe8d2f06560a1c06f81b5049600e401f80810372010c09d83bb022613920fec9bb19e6124c6a285df0d6a1dec6d88ce50cce097c67d865703fe06162498d451376370435a8db10dea16146e58db50b0e1cbc29f8d6304a635342a08d3908e21ea43ca416b8cfe13c20b1c50918a235bc2498d45184e177c3bd85230a6214b40528c12814f045408b816a80830e842618123051a11b43e9887f00821cac2ae80a7012a0c842c783c310ae111c31b81e10806061421b85250f6e058c4c68415056606ec3fb8384814f1574395887f0fa60e84261805702460a3423684ab03c2111c20183c310ae1edc31b8087050e06143ae815080831f4c66e858b16aa03d45e283030926015c091846d1682044433781fd012a0c84020809500ae11b41c180a704fa181416f404190ea09f4149829105520c54189800d00260784020803d0de635bc6288b5501ea15141028c21183a30d423787990732002c264836d0742383c236838706fe378c223844f077e112c1e78dd31b621d4425b85df1b8209ba379c2df045907f666e858b18a22d5407a8545040a0e845e2830318422d04088866f183a30d423787990732002c264836d0986015c0918e0f08da07f425984ab131a309c2ef81e10ef633940e886f30eea1f4c6798cfb1ade124c6a28d010ace15bc2b8887f00ae11b41c4838706fe21dc6f183c310ae111c31b8087050e100c22783cf02a234bc6d8865704be26ec6a88d67031e1bd413b8db50e5e358c6a68d390f2a180468487350a5a1f4460987110ebd1dd616f808710ad1d762c784148ea314d44e482570ea51c4639181848de7015c236838310ae021c16f46eb86062f1217ac0570ea20bd43b346df9bc60ac21cbc10f072d1b766f1847087e716fc3e98459057a0fca35ac7f50b960fdc30e4295851a0cac04782948c0333743ca86010eb620aa1ffc3ff086d19d636e8a650dbd192e30e89ba8c870d04043857d036a169c31ac1e100f918763e987f510250a560708295055a1dd43db45a18b9a172c2d04605845a0a4415345d787ee175a16bc2d71a0e187202fc08900bd17ee1a082de8b17172444a87450fa621fc2d982bd10f115e60ef81e109790376127872b01b915861a081508797130c1e68404865f0cbc19084aa86070914257879682470e84317812285d70ae436542d590fe0fdc1ad42bf814e19d20c4c13b080a01ec1ee412387961f7c14686af02460afc3a68717049e1c8c26189bb05961abc2e585cd05721b2c37781c103121b1a15fc64310fe1f7c09182cb10ee0e241e580bf10aa015c146846d01fa013407f85a711320bac15689bb0b961734261898105961abc3ef82b90d961bbc0e08613097a1b7c0f0823b111d062625e813f0ac1048e357864307960c0c091874d04b21c5c26189bb0b9617343ef89810e46093c357887f00ae0a3423682b9057e0e2443b8173088e0fdc20183cd0c261b1c2b085fb0c92215c3db808703110afe43f85cd051a16f416f83410d0603a437786130d8e17ec32586491039062620a82e88247190c43f83cb0b9602fc181885500ae1f7c23684c3031201341c48877088e0fdc1e689bb0d5e172c2e682b90246184c2fd41898606190c1e584c308da215443a805705d606240e2813b024626ea0c4c9810d5e21fc2e580bf0fbe0ab40dc80ff0ea6000c1c485a710ee20bc22383f710760acc20182d50be6181438181890dbd048e2e585cd0fbe260443f8057051a11b415c8123057e0e243af84470272156c20187b702c6105421b869d049e021c2b08856857f260443f87df051a03f42de82df0b4e0d0415f86830a42218420a82b30ab61efa175c4c313021abc0ee82eb044a04ec31a840485d7015c2bc89ba814f029c05782ea8b1304243754579817e0ab40dc839d0ea6000c1c485a710f615e437743cb8606215432186b50fbe019402b846d10fe1bcc38583bd088e1c440bc817d10ea0b7c127808710ae02e40f0808301fe0ab41e58602860721b435785cb017e128c24484a110aa1f7c43f88810e9a096438b824f0e46260418182590e9a0224084804703f6036c11f835b0dc6))) (q (ReplayFast.packedGroup 6 0xa0414f809f052e1a0c4148521060206e43fb8217038a10540e482fc8643180c15684d9064215f226cc7f7015217d221dc0bd04b20e740ee80fd019a035421d8246899b219426180bd0706015c0008281053e1bbc4dd82971052184c2d380fb01b61d3406680d5055a1b8c24dc13b047607c2172c3bf0a1203dc17244918a1210c41e1448180ae1e9c07f447985c6112605482de8877082c0fb4435886a1ad44dd44358e8616ca210c72b10910ffe2df859887e705e402b846d0b660a6c3a682df0176027405c40bb81f60b7c01e809d011900d605d803487db1f7c3fd43dd873615c21e7c9210ec90eee3a283ba8797103417987368423304c6798cff0ace3374672866719f615bc2b8825f0afe2f1429f866f04a614b42a0838504210efe3e9811c83ff1cb40ff43bb8d5a16ca1c9c3870e6d044e02b8112870b1e5440a87290192198c2984315937e0a7c18a4381842e09f42f9869109e10d8e3e989631072176a1adc4df070e134a197c8a30edd0cae165887f10ed0ca633d84f486430d042fa427d907209f218ac7930f950c4e4c48682857f0d042fa42a985660fb40dd42a78c121ba2095c5b71681026602b8259025603f404c84bc81af036406b405f881a017c0dc429592fa1122095c1d902550a4e04480b681af035c0f84291836a10d40954215842a083c20241ff911607fa138c5c9112a09c213ec8350566156c1ff427187ee126a137c72f0f0a358a11ccce503a2340432b85671aa215bc2bb85e684231fe426641ff92ae13a20fec7a3042107a64e48737048607da0d4c07703e1068e3a68752800f001c4df89810d5e06c44dd86af115622b437787430b6505ae11c8404828f1e9c07d4141808607c2091c7cd042d047644a85c90969044e43f87d30f8221dc1c487f70bf61a0c20a40f78c6e0a8a067c403088d02861d682b30b7502360bd88528083100c2214007800e0b2c16287d30d86001c3e98041017e0192020c58b08da015c00382c50fa60b2c43f8877071222642bc808d09860e84091804108561204067800700820b1443f87d3090210ec21584ff0a0a162c14682cb0b6a11b402b8877071222642bc82c9011a0e84247898d0142020c3f0808100fa169c0ce80a705c20d0434189bb045a1ad415382ab052213ac13e84e50656044c09d82ad0372037c0708003049e06ec317867706c502864c687d309860e840da81c1025613ec09a86ef1376185c0a08823055a044c07f80db09ca1d342d384ed0caa0284220809a819f0bfc190827d05220c54189803d02060ab44dd86b5014a0622053c4c305f60bd40dc81150c9604ec1ee40418b1611b402b8007058a1f4c165887f10ee0e2444c8579011a130c1d08123051a12ac197852504fa0a4c14882a907760c54189803d01f6040c12c825d04ae043c15682c50fa62634165887f10ee0e242bc84c3074211b4020813b038a21fc3e982cb08da029c20186290f82057c08b87c70baa1012053c4450352068c05384e480830b8411640078082142400387d30b7e220c43787a107e5025613885ab027e0f72043c7230d7900fe6e98dd5083610843a8400780ae11b443a8007012a0c8413e8293055200fc2c58b5501ea2d0408886eb18a22f1433780870ef602943cd40878926351400383211a5e33740208c510b162d5407a8545040a2d0408886eb18421424236809510ea09f402b8de3178a19bc60e8c3508de1e641cc800b09920db46798cff0ace0e6c2b88293055235bc0918e0f19ca199c67d86571aa2359c0c78457010e21fc14d8184810f0e04116403f85be08b2003c3a108da033c221846d0742033c35f81230986383c2c580410a12001c07b82ff131a015c16f8087072621d46798c5116aa03d42a2820500162d0408886eb1842132466e836d0a0a05ec0bc81b5178a02e46f180830fc219bc3218c27183a30cc2378799073233fc2b3822d055613ac2728115022e00fc43082bd02fa10f40fd403f937621fc3e98d6f10de187401f83dd02760ab2067c3a10246130c707858b008214243e9800701ee0bfc4c6805708da0b7c0438341072621d443f84ff0a0a100c22580cf017e02e4336886f03821e841fb822d0c12168c38e82a70a420a44403827c819f015c067839d09b214d2067c98d10fe1f4c02b8683023a092c0678117014a0f2a08ec057051a1ee43db82bd05ea105408b81c513760f2c08e82be819f1d9c29a80cf01bd04763a6811c81ef015c23682df010e0e4c43a8cf318a22d5407a8545040a002c5a081110dd630842648cdd06da14246b784ff0a0a124c6a284c30742077c0f081dd092202e40da8c2702f600d40258c33178a092c0b2866f0f32177c1cc877b19fe199c2b3856f0ae2110c331887f0fa6124c6a2828d08060efc1e787b71bc636c417a825f00860c1c37b832908f234bc60987870a45010e11e82390371001e236858b008214243e9887519e631445aa80f50a8a08140058b4102221bac61084c919ba0db443f8d6f09fe141426183a100ae048c707838906fe0d6c14d87a1017e378c37781c100860104284887f0b160a6c2e587d306b61e842d786ef0712378c05f837f08da21d46798c5116aa03d42a2820500162d0408886eb1842132466e836d1ade13fc28284931a8a130c1d080570246383c201844b079e2f1411b8db10cde307461a846f0f32) (q (ReplayFast.packedGroup 6 0x20604081b480b711b41d0805b00fa110a02dc007074210d417280570986016c05b850508da017406585bd05be03362d3834103921d3412c85b300f226244dd40798fa620b42be868303020acc4308078819703f406d8257021e042c156813b07ae0f6407b8628816f11b403e83c280f310542a8405d889216f202dc87f08da01f41d0804105ca2d5407a8545040a002c6098c1f09923144261804d1ade044402b84351b62001c1c4837f070e351424987d3053621dc67980bf0b7e172c2e68de30786110c3d083f716822f1427f844b19ba16bc3378303046e0db460e879b186a11bc1fc877b0732339467f81d10ace15bc2b8825f016e169c07c80cb009600d4125805b07b204fc27a805d068220c441d88370c4d017643f82e5053611b41d0804d07121f4c03e804100ae001c22185cb10ee0fdc3d085af086a35bc62885bf0b9a378c1e184ff0896337405b85a701f2032c01a824b0986351424980bf16aa2f140888b410cde0e1c1bf823701ea0c0c3cd877b19e615141028c13183e307461a846f07f20e6467f8db119ca074400584c906da159c2b7857104be012c02d83d9027e13bc381813b05d201e42d3858900b901e60dc82f10f6e169c03c81dd00b901e60ff8e0f05fe2634110882f100234bc0b1405d8c1e17144dd405b898635bc02b83c100f2304c04484410b12017402d84a3184e035c707852d067e200a03cc07103720304056869c80e301e403881b28197032c0e081b50f261f8417e80cd0e71032e14f82fd0af902de6d884931a8a2d5407a8545040a304c60f8bc5060604445a0866f183a30d4237879b07f20e643bd8ce503a2002c264836d19e633fc2b3856f0ae2097c67d838706fe08dc0e080bf0986015c31a8751007e02dc6a284c31b620a044dd8dc105ae15fc3fc8d511ace063c37a8dcb1bb611c42f48e0f09460ae408a80ec816f06d40258035049603dc1ec813f027613bc12780cb19e6339467d84931a8a36c412c80f3184e14b429883850a661fe46a88d67031e1bd405b8e0f03fd02de6d885850a4636d4697872f011e358c0708d4d064e34ec29b872902d2010c05b40cb8ea6042415680d1019605a43ca87f91aa2359c0c786f5023634bc69c8d4d1ac61cbc6da85851c1e07fa08dc347067d03de20f811f023610741568293037103b63f983d880fb03b403e82e502f618dc261805708da21fc1f985bd05be02fc04e80a9017602343c9874d010600f438b80db049e1aea076c2e5070e0dfc1c4817902f601f41508d2f16aa03d42a282051826307c5e28303183630d4237811107fe2d04337879b07f231443bd83a90016132413d800707421f4c2498d45098601346b784351b6211b425a8cf31bc602fc67f85670cce15bc32b85711aa2097c6b3818f0dea03dc27f842d0942127c1ed8e0f0312148c2c28db50e5e358c6a68d39031603e401e808d013a0ba407682370a6214b461385890f39062e1c3837f007e16040c540f7886a36c40268d6f05ca05ec0bc84931a8a31445aa80f5178a0c0c08883ff168219bc3cd877b0fa615141028c13183e306c61a846f07f20ea46798cff0cce002c264827b0ace15bc2b8825f0712378c25a807d054234bc2368cdd19ca33ec180803d01ee0232180c00707420b940bd8179009a1f4c6798c5116aa03d45e2830302220ffc5a0866f0f361dec2368389088e33746728cfb089e0e1c1bf844b086a36c46b784931a8a01f41508d2f0a8a08146098c1f183630d423783f9075233fc33386571aa2359c0c786f50016132413d85670ade15c412f887f10ee12d42e583f7017e378c31b84c30ea206b43a9810901ee1e4c08a83d9027e04ec0b487951a7235346b1872f1b6a161470781fe831737040c542bf85721b1a0ffc6c9115a26ea08ac3c1023e101207bc4931a8a199c32b8d511ace063c04e801705d2383c0c240f18c261b8a03ec07d0742001c21a80f7085a0f6c17280f1017e1862078c5bd0182015c0d681c880fb0b941bf83890742001c261843501ee10b41eb83db00ee13fc28283ff0fa6013443f84b510ee02fc2e583f700fa0e242d382bf01e2169c05f837f0712001c1d0817b0c6e130c2368341053e0ba4180879303fe030407682430372272400189bb022a21ec17f430185d20a04060808d03fe020c0dc803901c90afe17e857c80fb06b43a982bf00f90bf64c489ba857f105c15640f781ee02fc3a185b281ef0b9400380f70b7a015c23682df015210d40d681c883ff05e40bd808d01031e4c05c80808393130c1d080fd01fe169c156813b07b201ec4dd840503ba1f9207bc007086a0b941bf838710fe0e840bd829b017e11b402687d30712111c225844f035a01f42d388770b960fdc0678637098618fc2be882f062a0a7c0ff808d0f261f8406687170e8e1cfc1c040cd8e061b6c30989ba80fb130c1d086350ea61d440468281052e0ab409d841f07b10136236850907860e8428482e501ee01340be872308da0e0c02b87170e9a03f42d388650862130c31f85fb0af90136284846d07860b9426180bd0706142407b80570742001c236817b02f210c408c83670876013443283a102f61f4c28484310232130c05e846d0c7e1334046879300fa169c15f857c809b18fc130843d0b661cb438f874d0e8e03f407f804d0b4e042c06683210b4e1f4c0f087930136) (ReplayFast.packedGroup 6 0x75403783d8808f011c39c406f826a12f202ec0ad0459011e0038009058a17244df87d319e60cac1c489bb01321ad46d889891126124c6a28c27098631447078b5501ea1514375820500ae02fc43f82cb0e5a1c7c38287031b82011c38f872d049e262461382c305921e4c66e82c51ade070430984bd0db61b8c04185a70b3e07ec1da8701047e1bec69784870d161b7a023c6ef0f021dac6f185b500ba169c07d80db00de0974010804680df093c16285c918a20b0c164879316aa03d42a286eb040a02fc66e8d6f01b6042c084879102d20ac4697808f03aa031425e405d833a20b40918354806b304c60d8c2f0a9a311466e80f50a8a081460f8c3508de1e641cc854b0992157c6798cff0ace0134296866f1789002601a8009137e1abc3a185b2806b17342e58009137e26ec15c803506be1e04074404d99e633743bd8ce50cce33ec2b783850f9d00fe442805e8073113c281824d04e900d64df82b90529008e35b83f48013002434d80090d56013401c803f0d6211b443f82bd006a1f8c43b886f017e1bbc3b5805d0a0a13fc1c484c300ae008c2da82e3008a0bd409d816a80bb11b41e1403580121ac435784c307420bfc4c684ab09fe141415e846d007e010443f86ad0d56013401c80570fa621bc16a82e3017e1bbc000876b0986015c08987b90b6a0714125804505ea00d411e808100b704d4202404d807e1424151404585f618aa01cc03908da12441df40398072002201fc045007e10c43f1887f00121c1415e886e808b00fc2188179077e015c3f1863700120e84003846d0986011402e82df013a02e404680bb007a1d3412e80cb0e261ad44dd404590fe0e2415e8876807f0024022805708da01341d084c3007e1f4c43f8389057a21da026c05d0b7a0e840bc817b0c6e00e4261887f0d621abc15e86ab04c20bfc25586ef017e141427f842d00021dac04080a70b6900e601c83be808b130c004870510fe0e843e9803f057a21ba01fc6b10a121abc255403989861ac41d0850909561adc35c8270801300fc3918009017e12fa004c62f007200fc39182e500ae10d41d0800708da011423680390742010443f80090fc600fc391804d00ae0e2425a88770b961e841fb8475038217dc150815d09de08243d680a0808b051c24080ef008a0ab402d84d5098201ba022c05708da017201cc4c3008a00fc0be85cb10fe00243f1804d08da0b9431b87230e2e1d3402b80bb071221dc1fb85f7070e0ffc21a83a1000e00e403c872300e101e622383df09fe01ca01cc46d0e9a015c05d837f02f605e41508753007a023404e803902a101ce20b841d0a69011601f800908da0b9431b87230e2e1d3402b80bb070e10d41d08007008e00fc0be85cb10fe00243f1804d08da0b9431b87230e2e1d3402b817b02f202ec1c4887707ee17dc1bf82a107fe10d40038753007a023404e8151007305ec1d0846d00e2111c1eb84ff03de07b407080e506ea092c01c804506f501c631b84030cbe13c2037c3a1008221fc39187d300ba0ab40e283ad0ab619ec21b405b80e20f64039806f0365002601f8723001202fc25f400980b60e8421a82e5098601f42d3800900ae001c236805d00f203bc156813b00e20f6203cc05b05ca015c07f83a1086a0b9401f87230986016c03e805708da0b7c1a085bd0b4e1d3412c85b30e2e1afc17e8078808f0434087804705590026261803f07161c8c1728057086a0e84003846d0c6e1c5c240874d021a043c3e982df00ba0d0415681c50276011c1eb80090a0a134c201898d04fa20b203ec057000e11b407e825d00ba032a02dc2e5007e0e2c43f8723009a10d4003838906fe0e1c3e9829b10ee02fc2e587a107ee16bc0e085f70e2e1d3402d85a705fa1d1c39f882f042e244c278869104f9016e2618057074211b431a8105021a011c15687c5011a06d40208474808f04ec1eb83d9083e18a201fc03f017e1d0c2d9403f80b602dc01e803f00fa0b942618057086a0e84003846d0b7a0b7c02e809d03921d341e1849f019a1afc36081890e2e06d4127804b008e06e205bc03f05ca130c02b84350742001c23680fd0e9a09742d980bf00ba032a01fc2e500b60e1c1bf83890fc601f462884c3009a35bc02b84350742001c236804110fe12d443b8de30786110c05f85bf0b961e8427f84a1091e127c2258b4105aa16bc707803f0b4e03440258035049602dc06b83410afa26244dd40d7800a0ba406083d9137604fc16684f51076189a05bc0b7049e090c27786290086073a05bc047037204ec05b40d180b611b400383a1086a0b940268d6f18a201f402087e3071212d46f18443078613fc247849f089616fc5a085cb05aa21fc43b87a10b5e1284707803f007a36c42498d4519ba2d5407a8545040a304c60f8bc50606306c61a846f022219bc3cd83f90732002c264836d19e633fc2b3877b19ca07442b7857104be33ec0e082a1036a34bc04e865705d235446b3818f030902de24c83d8807f33745aa80f50a8a08146098c1f178a0c0c60d8c3508de0444337879b07f20e643bd81c1001613241b6838706fe02fc2498d450986015c6d88751007e04541ec813f016e34bc150831b006a0c1c1258229048213bc61387030422370c4c480f0816f36c45aa80f50a8a08140058c1f09920db411c8dc080b7016c05f87430b65))))) (q (q (q (ReplayFast.packedGroup 6 0xef212ec8111375096652d84f284af1d0c37f416d8dc605b436d42418ac619ec157423d80a626da11cc9bd097a0ef211bc4ab0fde03ca117c1dd080903ce2d2898901e508b63f8853484531314001814084231c8406440578572015a0c1c9890305082622f846b1391054e1458153066507fe3ca8d39022507e639781f7901235920f7c50903db0b1404d41e58e860faa0edc9bd05921a220ebc7d31126261441741d5800e26d204dc305013507460f181e50979072633789b483671f2c4df41478252051a0d8c205040e2f12068c0d1136d02563198094816f04a405b4197937222340cb419f82520afa04fc669013d06360c689b4824304844df419d90ae26f20c9c13305d5032645180c881ef1c8c07b418b924613820c4c7d50b3902161858084830b1b9437140658e9a01920c0c363137105f60ed87e0825b1f6422c40e9825a03a20a0c1411ab105e643e84fc82d70d7c32841658c4e0aba0b1c1c509890576395831880bb1e4c02e415192fa20ca0a6c033007d051e4dd8611016e22f428b41419ab611dc2f1408b8212022a091c28707b1047e0ee873703f1046e156822f0a6904664da872b0c5e114208ac1d70369021604284b08227354c2bb825f0afe14fc129854108e2376c6e586f5031e03f63d78d6881df1e5c25789b481db210c42589ca812304b40938129012103263b686ca80471abc4da862f0d32008c09881330e861c6a011c9b5004602944da8489094626ec044801f003a00643938743049e017c0fb823f0d01008e4da87eb0912128c4dd82b90ca2008c04780ef027e03b2011cd4518a22f140118bd9136a12bc317850908422d042938b55022219bc04f8cf3040e08145f087971842307461a846f0f320ea467f86670016132413d85670ade12242518d6f137234bc249814d12be195c2b98db1009a354412f86611ace34e40c78d4d0dea358c3978db51b9a188c2c380fd092635145ec84af022219bc04f86611a7235346b1872f19e626dc3c880c91bc6018c39e85390a6e337429940fd9bc611c41bc82530f16118c6eb858d0e7a14e408988850e8603f2089c9b719e605a429b8cdd0a6503f6340823b10a103e63538594813f027c3bd4023936a008c4dc8007136d008e04789b50fd6122425186af0e8603b434c85b3027e008c2e58935107a26ea07bc24f011e07ca077c08f004626d424484a301db029435e872681a30ba4171804f00a606e414b81b480eb09642c44023936a12242518075004626da03ac08f00e9008e4da81190a1203b425080f9011e12240898335111226d407786af022a03dc01187eb0b9603441c488770f420fdc2d786c881df26043578251137618bc30a83b301dd034604784a10912128c06880b5058e26ec25e84b10d9a0ed2068c0bf13021abc04787eb136a12242518727014a1d0c12785eb100a06e407e80030a520ed437085a701a1044e4da828d0225046635787430b65045607689b50942122419e828d02271abc4dd862f01de1c9434c813301ad03fe01b869e81f326d428487eb0c5e03e207ec2ad136a0b1c0dc81b5006e0394127872680eb18bc03a86c5049e1c8c0fb40f98b7e0ff421086b9090503de3f58509023903ce44a82ce81db1abc076812d026604dc3b580f281db26d407687430b6503ce06b89ba81e3001c4db40ed936a172c37785af0e49008e3a189b501da142401189b5000217342e586ef00020d7c2d78724804716cc35c802281db03b449c8001136a26ec3a185b30b9a172c05b86ee81df1c9434c87430e3503b6284828700021fac250848901da023c19a88890b5903b63f5894d12fa26ea05ac875067a02d405582e881cf0bb439b40db8596110a06bc7eb0d4503460c083f1037620b43bf89ba819b116c4dd40cb8d3e06e205dc2510c22146205bc6110be1018e6e08db71b8e018c6ee8390814f064c0cf851c80d3306c61a816480c301a403083368143132c0a0409f84da15145f08797183a118424e803c813b157448c865c81370da408c40998c7a0ef2049c5d31ba501f65aa81110d2501e61d1829080e32254203406f895e26d2032c5a70bba03ea02ec9bf0d5e189202bc9bf12fa06c2026cb4116aa04441fd40478d621ce201ec26d0a8a2f843cb84e707de1e6c609846504ce179429740358d6216ca004c55b0d19001e0528009000e1f4c0324007800e039c4dd83a10975001e00482c3059226ec16285cb0b9a00d415c85c90fbe0cac1c484bb0f261abc26d83ed00ae02fc165800708da16742d786ef03821b1c44784bd027e1f741ec848100f60ab406080ad05c100d600482c50b92001c2e685bf0fa60cac1c489bb0132309c6288e0f16aa03d40888b410dd621fc6b782cb1a8a124c35a8db11b82011c30487810ed60c4c2da8de3007a071400e868b006900f66e08cf31b62351416285c90b7e026461389bf0986314416182c90f26383c5aa80f516821514375820500ae02fc66e8d6f08da01c44df84c305860b243c98111007a024c0378440807b370466e8c1301ea15141028c1f183630d423787990732152c264855f19e633fc2b38db11a8a309c4df84c305860b243c98e0f058a35bc02282e100ba00f42558bc5085619bc1ed879b0a5a09246ea804c80bb0b0c25e809b026a027c1ec82ab00b901c606d810b02120ab43c88169008a0ac41708d2f015a) (ReplayFast.packedGroup 6 0x1bbc1fb878104c603a42fe89b9098226d4317862703be1b0409a840301ee10dc3da81ed10ed01762e585cd05721fac14689bd074226dc006897d017e0e2442c886100ba206c40f819b00ca02cc25e8a1d1372070426085a1062e14a40e8806d136a18bc260881b0742008c2228403026a0f6407b851f031a1de4481865880cb017440d85cb0b9a0ae44be806504a2185428c406580ba206c0328389103e0c5c43088590b96173415c828d137a0e8401180a90382078c37780e9137213044da83bd00d603dc39340a98b96173415c89bd0742008c00680bf00c606d411e89b505c60e7406780a9021e04341568447038a113c22580ef01d226e42608115067a125c253888501f21d342698629045a046c16e4115909a0fc420a855b0f7503be2e585cd057225f4377835f071e0054060c1dd110901962e585cd05721fac14689bd074225f400080170dde0d7c28f80b70ca200544608187027e1ff41ec89b9067a10941884063936e0b7c029811480bb21946b783890b96173415c87eb0b7e0a344de83a1136e00344be80bf00ca356c4328d6f0712172c2e682b90b7e2d043f589bd001a25f405f80010f02098c074882d1372018c4de800d098226dc16484bd136a172c2e682b90fd6017409a80f70e4d018e5aa80f50a8a0814088825501de30844db83a1137213045e281c9183a170c011819d17b2018c1f386150a310196377835f0382194400a84bd118a01941a08827016e184418b813f0a520f644da838f045e103421180c1013d01964db81c1097a356c3f583a1004620b405d83bd0b4e23144db81c1097a00544488893051a0e8403280170f8a048c4db80bb002a0e240ea895112ae02dc30886390a3e26d409f8519034a1d8c1ec82b7084a1d043a58152824726e41d080b70c2218e428f813f0a3206940d58123136a1d942128717055a068a032c8c5136e070425e801507122d5407a8545040a04445a0825501de30840da808d047a26d45ec821300ca18cc05b8611183a1c5c32086730b861cb438f892100c6254415b409f8c761062036c42f00d60f5a031ccdd16aa03d42a282050016044412a80ef184213242af85a71a6226e46d8828d1a8a26d45e28c51095e1e6404f8de305fe0bf41cd86570ae2354412f8d67031e1bd40368b55022212bc628809f0b4e34c46d88cf3136e351403581b5047a019408180f9021604241fd879102761984299858102d234e429b81f70a721cbc39e8db51b9a018a036c3d907ae10a403684250a3d01b64da89b702a6014c0da806d01ee1c9a0a9c1030fda0b7a08ac1b5002e0452045c9b90982093c391808f0116054c19a8033094e1452076c72d0e3e085c07689b906d20c14047833a81070eac360401589aa138c14a89b880271f5c1978466801b004c4dc87d712fa06fc2e682b90dce1abc36c84d5136a005430a800d027e06242f84015802626e44be85cd037e0ae43eb86d909aa1b9c4da86af0c2a003409f87a10be1003600a800d0f26020c35e8726810b15341144013810a003400982a1017e18d42d38316853f01ec20242938a7615b20a3c1370d6e051c4a640b3859612f40e08189036d025604a80b307ad064e09b82d90325099e44a8876847f1724149423588061f020fbcd310a7607da0f0c2d3011e1af439c41cb8cb633cc299419f811e180a0aac0010339032e0e589b503ba217443085cb02aa032c3ef89bd0d62001c3a1862f0e4e1c7c39689bb12fe0ae441e847d06b22544490876507ee181c0cf41cb8d6226d43a185b2833f18543af8217024a056c27e40cb8946129c252848d0d620b2c0ee81e103961e4c11a85cb136a18bc0528727049e0fdc2e587431372023c4dd897f08b6067c456813f06b207c412882f9047e08ec05a8027019508d63a180351369072e3a181dd0d62000411a80010d621a643a184a7094a123416588670b96218437785b10e2e26d430789b90e3e1cb414389bb053e072c19e847d0572147c0a88519034a03b211ac70f0b621f9c4dd41e1937207840ef89bd0946129c252848d0d620b2c236819d0562099c00089bb12fe1e8c11a82cb094612940f0819d136a1ac44dd800103be0ac43fa86ef0c3108d63f58287053e0cf418985cb10c21bbc15c81510bfa184c363834f046a1472189c6b10c3108d609f823486230fc4001862c860f04fc1ec425984b213d2181c5bf0a250c06047842685a7183c16942fd99e60bf217fc2c319ba0e6217ec3a919fe199a17dc749130a248c34a41078216013c08342ef85de039a17ac31106b90bb639589b485d72f6425782a285cb01a43cc42e18fa61fbc4dc84c705af10e451882fe85ab016417142c78f0214420b1c1630281084e5aa8111042509261248d588587159c6798cfe85830b0404d42bf8c1e0a9a158c9bd08da08e2155c26d09cd0a8e5f08796853731443cc40af89a2221201dc03b055a02bc1994297931a26ec2a98677055d09a609f8268852b25f43eb894c85271d241f5429193721f4c1f44203986631220d0c9bb0efe06540d08202846708cc4da4281841e2012108c1b707ee084213ecd59068a356a04ec5ff013909d6444827190e229dc437424981da356a11ac24907b108ce2ae84ee828b052c0a2814f13120aa20a1c7d70fb606ca097c12f028508260218235008608cc1044235841208d40dc42678bde)) (q (ReplayFast.packedGroup 6 0x86c0cac2410551064e0478506803b007c00e8019049e1c8c02f405580aa304c03440d399ca034a07dc21d044203ea027c9b50c4e06ec2ad804e8323339c2394187852607da03dc07b035105a60b489b682d705ac074418381460bac5e3417f895e20343c64179844a07d207bcbd901ed05ce037878c82df03d40b5ccf319f5059e1c1852882c31d24317817e82bf221c2e840a381461e5c32986a10555055e1cf840f01960556115810082a71cbc1148d6282a32f1404c4147978a02a2095c72b07d5039e07382f7081904963cc82fe81cf039c1e541238952189a08fc2ab0f19046e2d78302822b1bec27c4101984e1e3207cc00d0d5e1c3a04cc0990f2e194c350880c81ef01745f0865305d62f1c40640638a96018a07acd170cad03be68b87f881d3345c2b740e187520b0a06cc3a91a01035e1cc82c281a70e6468040cf988e0fe2065cc470ef503260d88c1e818f06c4610400b8362002a05dc205183d02de1028c208167081400540ad839214aa054c1c90a59029e0e48c1c814709b4122409f84da151204cc0f5048902560c189ba811b0b844df405780ae26fa045c2d7137d021e3ea832e80db1c8408e40678f421fa4064406582562d52031c4c905ca079a02ec0f50a89015661384950405013e12c89b48047001c4da4017874a26d200ac37301c100362e4800c802718bc4da400d801a26f44db801500ba25f403380170b9617343f582b9002626e426080230b6206dc1af80b7027e26d40ee81e080471e0436588610bf9004e4be89bd004626dc00a800d00ba005c05f80670fd601542e585cd0572070c41d829909860774442887f00ca26d4027806312b6004c40b88610145018e05f897d001a26f400a89b700ba005c2e585cd0572130c1d0887f00ca26d4317883b00461fac02a828b00c621842fe8161059a0d043c086b7016e18442d3813f012a0f6407b81d2809f18bc15c808f0fd60ab40dc8529009e0e2443b8161059a1e8435b80b70b4e04fc08280870f4d018e15c83a10d9621dc0db835f0712070405b8611027e0f6421180ad0c76018a032c0bf12fa00344de8015136e017403380170b96173415c829909860774442883b074207543f581c302e2143449c895712a2256c0b380a3105a075c1c4889110c226d41a087810a520df431781b7037202dc308813f0b2602543a08235056e01140d3809e80ab219442f809b137220ec025c0a30a19005e4da8015137a26dc011800d011a14f402a806d0b96012c317800d137a26dc3f585cd107a135415c86af0742008c05f81d500ca26e409b81c1016e0e3c3fa813f07b20f5c0f0808f002e100c39380cb0d4a19240cc4055937a02341d086150d5e00544be85cb0b9a1fac02a808b01ae20f415c877f050a029c0d08195016e135436b8306811b18bc3a18615002a25f404689bd074226dc011800d12fa172c2e682b904ba019402581c100da0ac2046c157115622b43774067802a26f41d089b7004600344be87e7062e18543a1859f0b9a0ae402e8067136a18bc045815708da01b41de408b801a26f44db805d0b9a0ae43f586150742008c4be82510a7a111c03680550efe029c0ca815110b2218411a406d83aa023414389b880cf26d44de801512fa1fac2e687e7107a135415c83170b3e012c06b877f0d5e0e8409b80b70fea04fc1ec89010a3d012e317800d137a26dc02e87eb0b9a20f426a82b90e86185435783a1004602fc02589b900aa019409b81c1016e0e3c30387f5027e06ec1ec83d703c2023c00b840301961a940af40658b9a1bbc16382cb02aa1bba02ec5cd059612f40c985ce80ab185431786270e8619cc00689bd136e1abc2e6804b13721fac41e84d505720e84011829d01ae04dc05b8607027e06ec0f0855b02b6032c3de404b8c4e18bc15c83a1004602cc0ea8673053a035c43f86070376156c0ad87b6802f26e404784bd002e129c150808d080a0404025805500ce0364342401592fa1fac02e81910b96173415c828d137a0e844db8023001a02fc0c58065097a031c032897d0fd606442e585cd057216fc4db89bd0046003405f808b002a1e043d080e90bfa26e44da8627058218bc43b87b300d900564de89b704a2003425e85cb0b9a0ae43f5828d074225f405f86ef06be02ec05b8611028e194400a8821027e18ec3fe831707b20f5c2118903084a26e42148311136a0cf41c782a10a9208ba045c0650b96173415c85bf137a00344be80bf019e04dc35b80b7002a04fc46483a1004626dc25e809903161fac0c8828d07b20f5c069844f080626d405489b90116189c33e86790bfa21340b78377067a0c5c0e6822f01de014c15040cf937a0e84011800d136e019425e809912fa1fac0c885cb0b9a0ae42df80bf0dde0fdc3c080e90bfa26e44da86270582033c0368876818f054416683410f02169c377835f0b6202dc3088651002a04fc46483d907ae034c22789b50c0e0e3c07b82e900c608e40638387045a1d4c3a681ad0e2e093c320811f0ce605cc22d8921037610540d78765024a05e207bc9b5089e034c128846d08d208b43a9874d0ce6190438b40ef868226dc2b082df018e0e4a054c76b0ffa05aa045c9b50fd62004160806d10ee032c3d680f7086d01b64da828d11121ed4045843680cb25f43f581910b96173415c828d137a0e844db80230382) (q (ReplayFast.packedGroup 6 0x21fc14840898fa6099a03fc1cb1a7101c6698880a80af1e54077403b877203d2016cce5005900be3c7839e805b03640b740278cf611fa00ec5090e6100464da80a518a226d40bd8bc5040e0bac05b81a90f322f6400584c904f618f407681a101c201fc698839b00ae01c46a289bb095e00b40138011001e06f4609808f01122d04057863d004e00ac016817b00ae31444da8bc5040e0bac05b81a90f3226ec5ec80ed034201c403f8d310016132413d80e10736022404784c11b6207740bc801d02d200bc2e48319112a1be406e880519ba22241b4836f06e2088c67288731ade1c5406c808d1c1e33cc4058de309be33ec6e083c703fd00be038808f0c7a009c0168089012e037c04b8071136a023c02b84c103ba05e431e8027005600b40bd8bd918a22f1410382eb016e06a43cc8db1137603b40d0807f1a62002c264827b01c20e6c0178d45011200740b480ab19ce03644058d510aee042c08782ad0282359c13c80e3136e1c2c01d847906e2035422e84690135038e03889b502f62f1410382eb0c7a2f6407681a118a202dc0d4879919ce036403f8d311a8a0e546f18d6f1c1e148a06fc43d01c902be613874301f2383c6f180e30b922d54055811119ce036406f8db106d235bc66e87ff08e634e40778d5301fa35342bb8279031e066c37a827f0b0a08c42a680ae81bf037406f82a5008e04241ca8d6f19ba1ffc23980ef1b621e443ff8d3902263702071c743011e00d41308257072a03743d08274815f054c6da409b860207a204bc071136a023c02b84c103ba05e431e8027005600b40bd8bd918a22f1410382eb016e06a43cc8db1137603b40d0807f1a62002c264827b01c20e6c6a28089003a05a40558ce701b2202c0068de31b6235442bb81dd072a35bc12f8e0f0ffe34e404d819a803b26d404784c103ba05e400c801f0386007411386a9039e02ac00b82db055a025c673867708a6038c08280d90d9e0da43a6880b1ade1ffc3898d391b8200347078de30225022618189b480ff26d431e830318a226d40bd8bc5040e0bac05b81a90f3218f45ec80ed0342015c044807f0a1233cc1dc83bf16aa378c6b78e0f0926351400584c904f603846d884af168202ac0888ce70cc205ac67d857101de097c6a88d67031e1bd42c28db50e5e358c6a68d3b01f626d40bd8bc5040e0bac31e8bd901da068402b808900fe14241df80ab0cc235142498d6f1b62383c62880b703521e6400584c904f6038467983b919ce05ac2b8825f1bc633ec0778d511ace063c37a85851b6a1cbc6b18d4d1a7601c40168027014a023c0ee80af0136142c084832701c503ee61380a51826143c343854d013733cc0b48cdd0e6502264dd8057001a156203fc05700e2351462889b502f62f1410382eb016e06a43cc8bd90016132413d863d01da0684070802d004e00bc18183a1178a26d403f8089015501fe67383a1011204445aa8b411c1e124c6d884af18a226dc67983b9013619846b7816b19f615c4077825f1aa2359c0c786f51bc616146da872f1ac6353469d80a5182603ec70783a109ae0cb418e832301be370426f807f049a043c1e385e081f7309c28782310a9a1bc440740898b9206941df40719a8a26d40bd8bc5040e0bac31e8bd901da06844dd8db1016e06a400584c918a21e6413d8057037a26e469787d3092633cc17f839b0ae20ee407a8d511ace09e40448db11372124c6a28d2f18a226d40bd8bc5040e0bac05b81a90f322f6400584c904f618f402b82ff073615c467980ed03420ee407a8d511ace09e40388057137600342ac40719c1e01c42848d6f077e378c2918303015501c63a180708113309c3a183030c2a262407c8de31c1e03ec284808901e60a9a044cde3168226d40528c13136e36c42578c51178a2d5405581110cc234e46a68d6305121bd42c28db5050614e428782310a9a1bc404440fb892635146b783bf0156148a038c63d037a05ec02b89bb13721f4c6978db1136a00b4015802708aa03ec2e482fb0292378c03840fb936a18f422a8db11372124c6a28d2f18a205ec5e2820705d602dc0d4879917b2002c264827b05fe0e6c2b88cf301da06841dc80f51aa2359c13c802d005602ac6f180fa807f130c01f40fb9b6233cc4db80f51aa2359c3308d391a9a358c14486f51c1e148c6b7838302ce0e7408487910bc23702076c2ab101a2d040ae8b548113198469c81aa80e3124c62889b5178a081c17580b703521e645ec800b099209ec17f839b1a8a15c41d0831d131a370426f81dd098612cc3e98cf31c1e2d0415581a1077203d46a88d6704f202246b18d4d1a721984055824103320ec449085e10dea03ec0c787191ade03b403840899b820a2437a83a70bc21cbc6e9841b02ea35bc044803906a608b407141ab99e6378c6d88d4d1ac60a2437a82770b5236d207dc5250366383c6e085e10dea063c6b783570c1208dc07d41a980d2029460940f58cca03d20d0c4af0f1e06820d3c9210ce506962bd83690d621d0c38c808f01b906862578c51014a06820d1c22b081d06866098156830f061c39740ab936a12bc6288bc5014a0132004c9b5123215943138009037500ee4dc808f09a202bc01d82ad05161a1405582e680af015c35789be833736c40c3853b0e5e35a46da87a480af18f40de89bb00ae04cc2e582568333) (ReplayFast.packedGroup 6 0x4860538120848f029c25b4233814e0e52109c0a7096507ae05383e483b3029c2ec41c3814e07aa0ddc0a70959069e0538524831b0a444df417d830603dc5a08b5505da0c6207ccd4509261df2067c603108102c60588338814f26ec07c4087861e05f2025c9b50e5608ca00fc4b9091500360d386af137e00340dd89b6801b219443481a7001a309c2df870d014a1abc2e48b5518a21ac41ca85cd0c1226fc1d089b9098612b45ec87091a8a34bc0558b410222055c1418d4d0926304c5e280ad040e02ec04c8055028e033c14785ed00c603841ee801f10d626e4249898d136a1dac4dd8dc1010e0acc3658db10ce609e44668dd4803f18544dd400d8b9202fc4328869034e1ac42df80a503b2130c0608d45074214246288bc5040e2d5404c80b702222d040538799027209ec0ab80e10e1a1c14384886b10be26d44db8cf303de06ec0b38383137234bc5ec8141051e0f7405585ed050635344128457038633744dc8d45136a007c002802113761e44399800d131205cc0b78dc1042636c448c8777031a159402541c3881a0ab40dc805b039e0e740e182db00b2014c14b824683b3069c35789be834f069c4c489ba80b7076402d41a790d2069c4df84dd0b96173415c89ba842f188416141a7937626dc0f78383058a21a44328743136a26dc4dc800708fa18bc38b871f0e5a0afa091c8370246069c10b42bf8c2a0acc339859312420afa159c67b0cee1d7a0eac10b0da905ce4dc8d2f092605ca0ddc1ef03aa26e20b0c3cf02c1012e159804b037506665aa8198816302c407342cd8fd626fa161cc1305850b261b5840e858f00b440582590f610afe1a083e2826f04dc15f42c38f06035414142c193120b4415341158b36189c0dd860b02290ade017806e854b26244dd417782ee0f5214fc24f053d09de04c8bd9095e09da14fc739136901be609806f02a90886609805d017603dc0348bd9136a2f14257880d044102ce0598139092a304c05d429d82222d540ab80a485331c5c2d9824f0d3d01de03b829e85230e840d941b7898606da109c56b042508f640587830521087611e821c81f31d0c00980f8852303a40f68290852b1e2414a428f99e600ea13cc279051d0a5666e80ee839719940e542858bda063c2b5820501da094c07d857f04be199407442358a0a11a41ad417f97b205fa109c0fb0c3e084a0c9c583050a064a109c21304690a2601686210bda1e0c0c78d4d05110a4e4128d451a990a2639d8288851f15fc412828e850b03f40d1828480ff01fc0cdc64f031e115c0cd81a302950a2622b879f02de0a22148c25f031e15fc147c56b051303f4142c205046b03b4129419b8bda063c2b5858301fa094c07687730409064e11a856b1ba6064c0cd428399ba09120cac62f0e9206520bfc9b5178a05fa13fc7d3029109de40680ca84eb26d42ad832884cf060c13380f684db0bcc1cb41078416041a133cb4102be2d5206ac25901a909963c182590a61098e102821d0346187a0a5cd4d0296063c22b873b02de1e7c0cd425d80de032a0d1c7591b61002e064800a82a3031c005410182a2031a065c02f0346040406542598042006433142318bda07b424982308317224c0c542558a62073639981cc848b064403f423d9b82187a11bc44d147e086a11ac56b0b0603f412980ed040a37542e3419b840a03ec0cd42319a621e0a116c61f0439084e6eb821281d335140744221805e05520cbc609032d04c64df8129026108766ee86dc8427377423d41099bb6042207dcddb01f508166ed86dc81b3339c06c40fd9bc603f2089cde3022504f6383813c81d303a409e4203873604f20ffc7070ae1072e0748570814f029c2e140ef839603ba0fcc1cb1a7507363ca8d3a823716e408d41b7839a26fa0d7c1af1371065e0fc81b6813b26e44da81190e5618bc04e8196824719e433e812283f3183c1e240438042010a0fbc2f5137d07d629d81f883db1ebc0a541e3841e309a0f0c6fb051d027633b809c83af2f14287806e83a72f1403783fa83a311dc0b440438032010c3ab41cd8a120e8425941c9836e1824307818482370eec08d415798262f140518c1b04ca304c0ab806e81bb006406e4153937e36c44de8de30a12054c6b7840a826304c4359835c838b374c6ea87c3120623fc46782b70649070637e837c837f1ac40ee86e8836b33cc28041b1901603d401080190cc6103a08fcbd9023d06be20881ba82ab21140aa80ce835718bc22a411f936a2f14257811e832f0acc0cb41a58c5e0c0a0b5cdb702d5064e0ae85830812370a042c0af0109060e04f8182815b2d5408880ac81e71fa407941738a7205ca0a9cdb102a5059e05e8166814b02944da415382a6188c23880ed0326094a0cdc0ed04a5066604c8bc483270de40bdc5831b8105e66da815282e7358c141416f86ca16020b5c3651b99057637a858082a71bd46e6414b9aa635a209ecd510ae902ce059854e827302cc264400b80161322089ce0d0a7d04267068542820b38342a040fd9c1e14fa07dce0f0a8503b67078540812f025c4dc40e7832626e2071c2ef01cd02363f5808c803b00744df40ad815a029e05180a681bf0e6c2b9408990fe022206ec09b02c503560b98530815f30f437d8c3a8043008400f8168813704e409e86ce8037052c0a786ce8033006400d8168812f)))) (q (q (ReplayFast.packedGroup 6 0xbac0518b55033a2d04165815e805733cc00f8d311b8200246a28cdd18a236c46b7802300560f7412f857f01fa08142b5818f0bda009c0d8402b98a2009c042840e804f02944de83a10366007c4dc830b06122f146288c13005626ec4da824f047e09cc013402b96aa0264058859103b601e2013c0f30c11008e0048d6f0c4203d411e80dd0509007e00489b5049e007c04482bd047d007e00489bd014a33cc66e8c5118262f1410380bb136a001c17580690f3214044dd84af00c62f642498dc11a8a36c46b78b55016220340e5802f04be007c00489bd074202946798cdd18a226d40038c1316aa02c43108bc5040e02ec17580690f3214040d98063092637046a28243049a130c6d88d6f063e0c6c01180c1046a029c0f4850b00ae0a141e3879106fe09b2011cdb1001235bc4de80a519e633746288c13178a081c05d89b5000e0bac03487990a02351403184930162072c12f862117b220344dd8dc10986309c0bf801d05020a140c78dd31baa031c03b89031202108c07c86f106d6095200fcd2f03620a040c7813d0ad6006404d80fa803b304c02b80d501dd002600489bc80272f1405189b50556004c24a840f095e13da009cc1304b5003e609814702ae18841328282801326dc00489ba801b081c1518c51025a032a004c00d003a002426a800d014a07740098059017a021c1c18027070600340528087137200ac13f89b50026008c31e87490482002426a87d303ba0b140078011003e08bc11382250072065428d898d008a06ec21980d0804f0edc01381bb00d608bc2068201020d00e60a785ff0229007e00689b90026002400884d5058a14241d081eb00720f4400f844680570294006800909aa004c0ee805902ce02f40438383081a08bc035802700560e7406082ac804f142415a81c2803f004c01580c3001a137c4c687d3004607744da863d0a12094422e843304260d5c00f827f046e0652004c0131372008c00680a503ba26d416280590a12130c0f58039036e137c187836106ae002414687710eee0044090805b0106038c105840d0852075416a81608013029400680130c7a26e401181b706ae0d4c1b0830f0a1207ac26f80390986262443f87d303ba26d41628059012e165c0b888370c4e009c04e81130011009e008812100b6038c105840d03aa1d240b08195043e0b52009c9bb074226dc01382c50a120ef40098383017a00340b3846908ba10fc02c844f036e07ac00f8053056a04bc27d81b904321622013c1dd0019004e1628509077a009c02689b904a211b43a48509002626240a189b50482086c0a482a8809b07740064027803a003615289b51376185407880df0a1218bc00685a50e9e009c0df86750742130c0a1818d028a07842028135056a06f41538895059d00360068bc50c5e1d0c38980f1092604146978d4518a2037c5ec8b55020203dc02a8799184e0174059827b101a068407083dd014a304c4dd818b136e0b141c187d3022218bc25786151b821d0c396872b0e3e2d0402682bf024616cc448828f012617b414182931a9a115c2bf81510da630f428781730f3e081407641518c5e18543a18675105a0d043bf85930382189a095c18f027904160f789b681e326dc0f789b881bf26dc06f89b7000e26d206fc1ef137101966098bc50e86314412e825b00ca04ac5a040b1820a26d202cc9b5016203c44dd89b50c5e037c05887d3001a00140a887e7131218543a189b7058a0e0c23c8059055e189c159868302da218c3c086ab0b82191413041618c5e1d2413f816482a3054416289b682a302940ee80df016200142848039074208cc26183c3031a091c0f58447061e0d5c225815109be0294261818b136a18bc0c083d1045e080439b820b038e1a3c13f8161001105460088121026a085206fc9b704a226d4058800713760b14006862f0fa600144c486150e8619ac33980590c4e0acc341838910c6216c1a0826105ce191432382f10f75031e6d8817902f6087407e40919b6235bc66e8c51095e26f40038bd9040e0a8c06381a90f3205441b680d7092633cc2808c13184e16440d880df04be1f4c43f8d450bda063c4dd815d0fce03f4102817901f20a244068b55012203cc16042899826032c10b41fd90fe1ddc48c87f503fa08420cfc4c7033d0a0624987c884f300b406f42779a8a01c20f4c7550eb609ac4f281e882430ad4090426f8926037a116cbd9015507fe0ee87d3011a0a044dc41a383361e0c0108019007d04f631087831a9a1cec1e4879f04f2160c0d1822d01f903ee229817b01f501c60ff813d092601c2101cd311a8a080a032c2ab00ca203212dcbc501460aac12e42538de208a413741af815e155a0cbc743039102c64dc808f098e0c141b480b0825b0aac0968b40829b31442074119823206ba01fc1dd007d044e127814c807b2d54088803c821334c411e407980f2309a07dc20501f903b607680fb021103f607680fd022504de3178196825304a409b423584b608d2053c1dd014e12e2092cc13056d018e0348063024904165e2827681db094c08280a701d90636053818c803f029c00f41b7814e06da0c9c0a70325066e053819a80ff029c03f4285814e0a1213cc0a7051108f6053823c8297029c0a540fd814e03f207dc0a701f5054e0538152803b029c00e408b814e022a0d9c0a70365) (q (ReplayFast.packedGroup 6 0x337406b8d3102222d5405f862f03ba1d0c0ab802d0406097c01186b1011e007c01280e70052000c07f810b053200c43c980010dde183c4dd8989069a05b42d3876102060d446a288191ab617b40c7815d01fa08142b58dc0805336c40048d6f18a2004c2df8b41013e17240cc80b70272029460980690536079c66e80d71a6204445aa8157005a080c12f81411a8a17b40c78009014a07746138c511ade031c39d8d4d19e6003a012cdb1001235bc62880130b7e2d0404f85c9033202dc09c80a5182601a414d81e719ba035c698811116aa055c016820304be07746138bc50152008c05f89bd011e007c146828b050e0ab43c980e5002200dc014824b0282198c3dc8531068609140f6818f02a635146a6402398a2002400985bf1682027c2e48199016e04e40528c1300d20a6c0f38cdd01ae077461385910d62172c2e680bf1a62023c00f84c31b6235bc3d083f719e614040d8820304be1d0c0cb849b001233cc4db82cb014a33746138111168206645aa89bd074234c400f84c31ade2f140ab883f0c4201540f6818f0046031c4dd8bd9069a11b42d380b508da0ab40728753049606b46a2804107c2094a009c0130e8600d2011c009014a35bc67980c7004e061a009c009014a130c4de801318a2010c3958b41013e304c05d813919ba0db45e280a300d21e6406b8d3114b6007c04781fb011600ac016820301a6180c6d88d6f004a0a1c03081691a8a33cc6e08621004626ec1188dd31baa063c48182290279009600480a5137a004c62880430e562d0404f8c13017604e466e836d178a028c034879901ae06346988db11ade00b4101825f004a07b40c789bb1a8a35340a98d591ab611dc426817502ba03f4102856b1b8100ae5e280a3131a314400480a51826083c6138591081e097461e85470a4e1b4408e82730fd20a9a012c9bd014a004c00f808f0986180c0628cdd00861cac5a08d31048a00940158d3119ba00643c18cf30c4100ae0dc802b00220202015c9bd001202940c684ff003e023c261860303e607ec1d08c51182610340dc80cf0cc6309c030833b0dda14c41e6836f04e2047c10480da804b00843c18cf30c41004e00480a51826010c3958b41013e02ec4de8d31011e007c2618db11ade1fbc184830b1a8a004c24f802518a203143018169178a0a8466e80a3007204740088799136e33cc0318b55015a12f428081110172055c02481b104ee18840a085ed04be1e0c0c78d4d02a5004e052808f003e130c01e86b103ba004c09d81f1047626ec4c4845a802700f402189b718a21cac5a0809f0012029460980bb0272077c18589bd07420c243c9801119ba0db40ee8c270d621fbc52d872d0e3e36c46b7802b04722f64175801304a226ec6e084af0e86104c055807d00d2056410d80951312049406c81910de2071406b8108807b0c2c18489bd07420294047801f098607ec0f980c50c06069c0ec8cdd037a00444db84bd017201240a089bd07420ac401e40438c5e098201ec98d1a8a2f141038009014a304c05d813905d601a42af862f095e2f6409f89bd074234c46d88d6f097a10041a183c1137637040258dd316820aac09280d707ba097c2bf80fd040a15ac0c785ed005a00f4107861501e60a9a015c1df093e076c150401f936a007c1278046803f26dc6288009014a2f141038c13017604e466e836d137a26d42618db11ade007c2828cf3005634c401c87990a02035c02b804d00a62d5402281110132309c2c881b1040607b412f818f00b216fc5a080a902ae188406380170e6614c4057854d1a8a094a00bc9b50c5e090c126824f008610140e7813b002e19dc3784027984e009a02cc9b50c5e10f2013c1d3004d014e0048052808b26d402c811116aa33cc66e8c51014a16fc5a081570c4200246b78057005626e46988cf319ba314405289b5178a007c01c87990a02011440581ed031e36c44de8207182602ec09c836d01ae09dc12f8d451a9a1414121824d02a609f41e381091b810166317843c80af00ac6988cf319ba02945e289b518a2130c60980570c5e26d202bc303087a2d0405f85c90146151c12e80550c420a0c6138783045a030403a8168808b029426180c1005626e44de801f0a0a093402240559826097410b404d801226d4029804d184e00ac0048d6f1a6207d462880a5178a081c60980bb027233741b689b500721e6406b8cf30a0236c45aa80990b2206c410181ed04be063c06340538b9204741dd843d0fd216ba026c02b1a6226e467989bd003e1414052824d098603040228009014a35bc0fa8cdd18a226d45e280390f3214041038c13017604e41b68db10ad2202c13b81ed04be063c063404582d207a41a5850a807300240528c13040e02ec034809901462d545a0811d0fd2046a015cdb1001235bc62880a5178a081c4da89bd000e0bac60980bb00c633cc66e83bf16aa02c411080d317b20694055829510fe0a7c15e86ab0c5e10f4377876b0b6a1f4c3a18493137626240c4861502b61eac6e08d450509009e66e8c130e6609640eb401f801202944de83a10366007c4dc830b061234c46e089bb0fde35146288bc5040e304c05d813919ba0db44da84c31ade00e4034879901ae01140158dd31baa01dc481890108461bc41148277101617b40c78cf3027a009c164404599ba06d201cc2070132) (ReplayFast.packedGroup 6 0x2f142df883f184e3374609820701762d5404c8069095e0494679850102222d040ab8621003a015409c855f01ae03a40008d45001a004400c809b1b86058c03f401b814a2f145aa80990b7e20fc6798cdd184e015460980d51a8a0032007c001136a001400487e90e8602944de800f011a00d437787f51b86304c5e28207017604e466e801716aa0264034855f0536035c3e98d31002a00b4101801f0d620aec0e481ab107e314414f89b9011e131c6138d6f19e601546a2800d0336126c0e8400f801202943e989b9011e131c3f789b50e860004317800f0b9a1e8c21e803504e207cc1e986a4801f263400487d31a621fa40528c13178a081c05d813919ba26d4002801716aa0264034855f02221d0c613801f0002246431784af1ade1c8409b86090bf2183c3fa8177009609d40b68dc310322d0441f864d18a200546a28d5b024a00b406b8203029633cc00740178e8600244de85c9023a09cc0368035011a26340944005801202944da862f137a001408e86f903fd001600a8cf3000900566288bc516aa02644da84af014a304c06581a5107d001666e8621014a26f4002801b1a62131c0ee80150f06008400c840d136e201411a8016802b00246b780a518262f1410380bb027233745aa809900d2157c0028c510f32035c00d8d31005a080c4da81a516823514263801f000226ec6e080670fea066c06086ef042211dc0b480148037007c4da800103fa26ea002cb55045626e400289b5095e2f1404c80a5182626f44db800717b22034017814c800b02946098bc5040e02ec09c8cdd16aa0264034855f136a26e44de89b7000e088406b8cf30002124c697801f0c42001413c8d45003607f46e1401b936a26e400489bd136e001c43f87d3092634bc00089190c5e33740528d6f00fe066c0d18783049e006c2b281190459007e4da862f0005005600480a518262f1410380bb0272337405180690abe1e6406b8001136a24643178d6f04e61e8c075855519e60a743b485010076131403881ed0255004e3cf858304c603f2006c01118a2370c679800c8023172c2e6800104221fd44da400d801235bc0528c130b7e2d0404f80bb0b920664034879919ba2d540888157005a07b40c781390abe035c006820308ae309c5e280a91372000409e81931ab2356c3cf8349108e133c0c3400d99ba00244de80a5182635bc4db8cf3002226d45e28007040e02ec09c82eb00d2157c2b48c510f32140440581ed04de063c0098c51136a26dc4de8007178a081c1758bd9095e00043bb887f014a304c032800d04b61aac2eb8b40802700246e18cf3092633746b78d450279004600087e703fa26d2005c66d04ad0016679803a8007049c09985cb04ad00064da800b1682027c00480a5182602ec09c89bd000633740008d2f1372007c6d88d6f092626dc67980070c422f640c184af00d2157c002802f02aa035c01682790502097c0c780c701f21e0c00c8021007e309c62882c2800b001403e400b801226f400089b9136e001c0528c13001616fc395800319ba33cc31087d3092634bc00f8db11ade31441b680110012029460980c900d2099c15e81e480231e6406b802d04f20a0412f89bb031e031c07c87830042006404d803f08a602445e24003800600160048001077e26e2001cb55022202946288157034a2d02000c9b7000200244de800717b20efc00181a50155000e004800119e631444de8007014a304c1df8b5501620324317817d00c63374110850119ba00240008cf30c4203bc2498d45014a023c00f84c31b6235bc4dd8dc1050a374c03d8db1001235bc6a284930396097c31082950bda0a140c78dd5018e240c07c86f10399000600985bf1682027c2e48199016e04e40528c1300d204445aa89bd011e007c261800103f62f1441f80ad00de09ec001808b18a233740f1815701ae02a40048db11ade34c466e802d0406097c00480a5003e023c0fd89bd0986022c0f18117031a13fc2828cdd18a2180c6988d6f136e33cc135862100aa07b40c780c71a8a061c0d782528007007c00480a5011e130c00086030026031415080ff028235bc6a280031a9a1cec6d885bf1682027c2e48199016e04e46098069178a20fc056806f04f6337406b8d3107ba097c0888b5518a2055c01685ed031e031a001cc51002617242df80a5011e0c2c00f8cdd018a0a8407f89bd00222f1426181f3027e180c0fd811116aa2d0405f83a11a62304c0ab82450006141427f822d00a200141158c2719e6003a002c5310152309c1118427041a017c1d7828b021e01cc31483de800702940ab8245178a304c0d381e30152003c2988cf1015e186c33184bd000a0d0c02740018012004c2df8b41013e17240cc80b702720294609806902222d544de83a11a62023c00f8db11ade07740ef829b18a2309c0f381570002038424f82a11a8a03fc66e802d0406097c00180a503ba1ac4047801f0986126c4dd898908b5000e0a085ed031e000c122800f045a076c6784003801235bc6a6873b018d000600985bf014a07744de80bf0d620e84047801f098600041b9860d002a00cc087810d055a04ec03d849b01420cc431485050c7e0332000c0a503ba1ac4047801f09861d0c000849b030a18544dd40019b6200246b78c51002616fc5a0809f0b92066405b8139014a304c034829b03ce))) (q (ReplayFast.packedGroup 3 0x157c257862f00022464003843d1372131c3a18035011e07cc09f804b107e049406b8c2702222d040548d310b22003c25a8cf30a020b1c101819f136e22444498d6f1a8a314400a85b304c2015431082bd0e3e1cb40f686310ce2063c22b838d049609a43b48249090a1bc4129853102de1ccc29c873d02d60814076400798a226d400480a518262f1410380bb000a005c5aa809900d212bc2df883f024a337467985010272157c06b81111682055c3108c27003a03a44db801f137a00046b7800d000e07f45ec8dc3004e074c0fc81ed031e115c07c8012801b26d400280171a62006c69880091ade02944da8005002e) (q (ReplayFast.packedGroup 1 0x4c2003c001059900161868001801226d4317800f000e000443f82710f42002a000c009014a304c5e28207017604e466e89b5000a005c5aa809900d2) (ReplayFast.packedGroup 0 0x26d44dd80070c5e001400480030d3200040fb40098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088060000880800000000000000000600040100004201000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088060000880800000000000000000600040100004201000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088060000880800000000000000000600040100004201000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 58, 76, 86, 101, 102, 175, 183, 187, 205, 206, 215, 219, 234, 250] 0x4000400088060000880800000000000000000600040100004201000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
