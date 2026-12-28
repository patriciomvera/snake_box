import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d452895)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc29833) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f87d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43a839) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5563234)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc53837)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c71867)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1a433827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c678cb)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b21642b849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11d80a)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xba1642a815) (leaf 0x120890))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xfa1d432855) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc70881)) (.fork (leaf 0x16224446889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ae1642b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x17e2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43a83d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b435863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea15429815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be36c4f89b)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1d239464869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x12223c46889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b806)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c145) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x10c17b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b235c2c857)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5d03a)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2b81f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1a626c49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c437869) (leaf 0x126e46274))) (.fork (.fork (leaf 0x104151) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x107131) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2444688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10f1e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2d452895)) (.fork (leaf 0xaa14c22815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439865) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f861) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee35c5b897)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e434839) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4b837)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xd219c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x103145) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15226444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x104a07) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x1101a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbf57723a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0xee1a433863) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14622c41803) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x1da2f4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1c61ac32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f478881)) (.fork (leaf 0x1a22c448889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1642b817) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1962ac45883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043e841) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822e45a899)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x108133) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xce19431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1a224447889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc33857) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21642a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021f43d85d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc53897)) (.fork (leaf 0x1aa1d42a845) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1d1)) (.fork (leaf 0xde1a433827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be35c678c7)) (leaf 0x1622b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b21842c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x116a2b)) (.fork (leaf 0x1021c434851) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbd5732e4)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4888f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10d197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e61cc31853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x101153) (leaf 0xc4d82302)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2d45683d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043f879) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a895)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434859) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5d64234)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x102145) (leaf 0xee15c1b817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102a03) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x10d1a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b232462889)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11d88a)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xb215422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de39c578a7)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc60881)) (.fork (leaf 0x1a224446889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0xde19c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c629c51883) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1181f7)) (.fork (leaf 0x15626c45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x17e2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de344678cb)) (.fork (leaf 0xea1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x105133) (leaf 0x1d239454869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16224447889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021f43d875) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a432829) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca19431825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6704e)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2e45b837)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc21642b819) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x13b846))) (.fork (.fork (leaf 0x107151) (leaf 0xbcd722e2)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ae15c29847) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e2444788b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1de2bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de33c6384f)) (.fork (leaf 0xda19422825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0xe618c29833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xc4581300)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1aa15429845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec4f89b)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e42c839) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10617b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5b036)) (.fork (leaf 0x10e195) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b897)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x108175) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c31847) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ba1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f22e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f470881)) (.fork (leaf 0x13625449883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbbd702de)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c29847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba1542681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10a133) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc78881)) (.fork (leaf 0x14224446889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b42682d) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d83d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1a432825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de39c678c7)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21642b849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0xd619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021c434831) (leaf 0x128649276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbdd742e6)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61bc3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2bc4f88f)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x117197) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x11f80e)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x5da137c26f1ea10a561378f4e85230a4457642938efe1d64122429188522d4c215428f8fba1f8457e4287831e0a1a144cef70aa23be2143c5950a9216ec2f142819e76184c79e427d920e2e04482426f9e9606647a6426995d208fc12a42678f9a2e543e7425b919223f212cc50d16a6143a12bc1950b92083a111c22315d9095614f8ae884a715045ac854284a3224c434424f927a05ca126c2a915d1022e04586e315d9092e57785090a2201dc2a68174843f0d8c10f4249810a021c5458aec848b060c39e8734846f065429d4233951629d2118c45708a605d2117c901173e2412116ca8b151e1092115c9f313ea05ca114cae90cba09140ea829e844f1324301422193060882112c9c9138e2bf2111c16712c608864c38176843f0d7c0b84087810e202a10ecae70c52029412e42198eb227d439a4217827604f40ba421587ea0fcc0b8421395ce099c59b82628423240c575416795da257c0b38962841b0fa41f38170840f0efc1e28174840b3db47be41ab83563722101c1ab1b8d08060d58dc483ff06ac6e141fd8356370208dc11b19bd07ee08d8cdc83f3046c66d41f7823633620fac11b19ad067e0cf8cd083e7067c66741f1833e33320f7c19f199507b60cf8cc88343068465941eb834232c20f4c1a1195d079e0d08cac83cb068465541e3836a31520f0c1b518a5077e0da8c5083b306d462741cd823230ca0d7c1af184507260d78c20836306c460a41b78362304a0d2cc05036e06945fb41c7836e2fca0e2cadf0ec105f656c817c83870c7c57741c193762e844df41bf815612a409641bd86b216420ddc935139e26e20dcc7d717021f520d9c3ef02e106b60bd86df12561b6a0d5cdbd000236fa0d3ccb50e9632da015c12d005604ca0d1c08500fd00d61c480350721068665381831951067e6628cc7032f065c573419d99c2338c090c78515c5046e669818719a904360868c7e8017002c6478c7f0242002c0d481b5191e046c6228c5518ce002c6488c6f18f1048662c8b2b18b5046e63f8c3b164230f2005c1b9023606d462b81a9189206cc61c81af185204840cf81a10346069c0ce800b1ef63de45dc400b80162f1a0cec19d17a9069e0d58bde8347069c5f641a183462ff20cfc19f181904860d68c1a823706d40d48119035e06c46358c6d18b2316c62a8c45188e30ec61a8c23182a04840d281a117ea2fdc5f88be502362f8a090cc0502422ffa0dccc6f18f906de0db8be102f22f8a0dbc1a117c906d66258185189906a608c81b3186d04660da81b7035206940d08c07181230045fa8bf717e22f9408c8be2836f06c460b41b5835e30920d9c1b3036206b460c41b3835e309a0d8cc0f000630420d7cc1d02f6307a0d6c19f0352302a0cfc1a3033e2fea0d1c1a703462faa0d3c1ab034e2f720d5c1ab035a3de47bb8bb6835b002c5e241ab833a2f4a0d4c19f034a2fe20cfc1a3033e2fa20d1c1a703462f6a0d3c1a703523ddc7ba8bb48353002c5e141a7833a2f420d2c19f03422f9a0cfc1a3033e2f620d1c1a3034a3dd47b98bb2834b002c5e041a3833a2f3a0d0c19f17ae06840d18f711ede2eba0d1c00b177906860ce8bca833f067c0d08f731ee22ec20d0c00b177d067e5e6819d95ba2f22005cad9177500260048b7d0015066e0048b7b001506660048b790015063e0048b77001506260048b6b0015001e0048b4d001500160028b0d000d061e0028b0b000d06160028b09000d000e0028b07000d00060008b050005060e0008b03000505ee0008b01000505e60008aff000505de56f8adb15f105d656e8ad915ed05ce56d8adf15e905c656c8add15e505be474800682db239c003416991ca001a0b3c8e3000d0596470800682c72374003416191b6001a0afc8d9000d0576452800282b71dec00341598eea001a0a4c773000d051e3b68006828b1dac003412b8e66000a094c70b000d049e3838006824b1b5400341238da6001a08fc6cd000d0476358800282371ab400141198d56000a08bc0070d52001208ac0070d4e0012089c0070d4a0012088c0070d460012087c0070d42001207fc0070d3e001207ec0030d3a0002078c0030d360002075c0030d2e0002073c0030d2a0002071c0030d26000206fc6790011037633b800881b319c400440d78cde002206ac6470011034632080088183177400440bf8982002205ec4b7001102ee1a8800481730d3c00240b7869a001205ac349000902ce1a3800481630d1400240af8686001204dc3410009025e17e8000812b0bcc004409385de0022047c2ed0011020e174800880fb0b9c004407b835e001203cc1ad000901de0d4800480eb069c0024073834a0012038c1a3000901be0d0800480db0674002406b82c20002034c15d0001019e060800480cb02fc0024063817a0012030c0bb0009017e05c800480bb02dc002405b816a001202cc0b30009014e0588004809b02bc002404780fa0002020c06f000100fe0358004807701a4002403980ce001201ac065000900be02f8004805b0174002402b80b60012014c0590009009e0178000804b00b4000402380520002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x1e20081fd000e36541a48da4800f001c6d944019afe0ffe6b483fd9aa60fee69e83f99a5a0fde68c81f59a0a07b60ce8cf283cb32640db419d863e06740fa81ed1972325c0f2419d833a339218fcc8105af317463840ad97e202b2102cbef0159078e10281e3063e3d8a0f1c1e31ed5081610282d7063e3d8216bc1e31ed1063e0c78f2505ae3c6a0c7c18f1e5d0c9e1938f2305ae3c62193c18f1e590c7618e8f2105ae3c5a18ec18f1e55080e10183211d75080e0c48ec6840308041908eb88403062476241ff83fe0c8475a41ff83123b020fcc1f903fe0c346f341ff864a37d20fcc3231c0507de0fb81f9061a37920fcc3251be507de1918e0083e307c40fb830d1bc507de1928df083e30c8c6ff41ef83de07c41868de083e30c946f741ef864637f20d5c1ab03de0d246d641ef800e36ea0f3c20303ce0d246d541e7800e36e20ecc20103b20d246d441d9800e36da0e4c1ff03920d246d341c9800e36d20e3c1c703f206c465e81f0838f067467441b7836e07dc0f781e7197506de0ce8ce6815b0764056831d039206dc0e3832687e3010c57043ef9e3a172c78f43eb9d4e3a941f58ea509223a9a1f5c9cb15d90fa600088ed119622c217fc7db05fd0d0e574889306850f9e31383368603000418043db82f60314052807e87b305ec054807e8617000418884cb06150f5e0bd808507c601fa1b2caa3155208dc573425d95ce14c429b825c83770d841ac836503762baa10cc183043107860f08af0807311245ac844a805b00e4016813687a326ec5c489c2879f2b944098b8310210aa6154813484b30964577429393ea0a4a13ec27d15d5030e0c280c2879b203c57243c9901a2b921ddc7af15c50ee62128aec876f0004458419983322af21dac8fd15d5066e0cd86728207040c57043b390ce2ba21d8c1850e190eae4b08aec8753000418543a792c62bb2117c22f15d50e964838aea874723fc57543a192022baa1cfc50915dd05ae0c1816a873b108c576439b884e2bb21ccc42915d90e562168aec870b061c3be438382f601fa080c10115c104160828ae0806305e4018437f8a222bba1bec50715dd0dee2868aee86f3142c57743778a1e2bba1bac58f15e10dce2c48af086e31634578436f8b162bc21b6c1830e6909861308ae684c7098c573425f84be2b9a132c26515cd0dae2c88af086d30eec575436790da2ba21aec80b15c90a961528ae8854f0a9c57441e982f61b6a004c0090cfd077e2a9855915f506c60f481b1193a3254649814315c106c60ef8ae118de31cc0d88c59019a316a1adcae910ce2e6443541198c66065408c433f95e2163c2c68b61067d0d5e68a87e31a2d0d56269817084af002432c867e807f00fc017825686a72bc42c78b610b190c9e1938c0285030a047a0435185023cfa0efc1df19110c7618e8c2e815b02b461f434f95ce02ac16e8308869b38bc1e38e3086973a044c48e8281670e24059838a800b00140ba43499b46067c6d043479aea35646a84345912621921a1c71710c90d0643b8866867f0ba44dc433786761512196c1950a850cae1c88b1107190ca657382650612150c02c82ea85eb064c57342db950a2a0c57e41e18b1e2d742c341cd95de0c5c2a6850c836b1b8c083cae1020e2c4408141a995de0c6c306850883432b9c05586330611067e44b82db15d1046e57784cf0b3a142208cc5d505e904360bc86b6821704c458f813681d326f45d189b880170ca4195811b033e06bc66181a103c207340058119035206d46518c93194a3164637810b18b2324c61580e915c1042e6198c47021a3164649810b1875043662a8c4318a631a463c810d191507360e68c6318de31da0f0cc6f03c231e4646800b19490cae0ce8cec865333fc67741eb833a33aa0d7c1eb0652077c64681af03c231ea194cca103be321c63f8c9f192a2cb464941df835e31bc63b41b1834a317a0d7c1a5039a31920d2c1df06520cac0d781b1064e0692195c31d18610ca60568c40864f2ffc02b8c00800f36bc0038db0864b37a40028dea864737dc1748df886433acc2568eb085af2bbc78982d71e290a061408aee863f3d740cd8f5e83c73d940048f6683c3073463481e3015a06a462241cd83c20c7c18e81cc863f02b4621431d98562b94616808b15c10c366ee833d1bb50c2612e8ae6860f093c0b988ed137102b661d80ad18790c167148e3d1c7e38bc7188e2316c63862181c177030a05d2180c33506d20c2a17fc7530fa50bf64088ae4828b2b94545880c824b1f440a2812502ed0bee4ae8aec85f3202457241458f9a05143e842f787aa0f2c0ba41c58f9a1f440cb8145038906ce1f581b2837b2bc42e381bc815f110c057844885eb0cec29d42f3872200d457785110a1202e403b817485e3165c2d18afa85df21dc57142ed83260972175c54d0a9e05d2069c0cf01a605c2174caf111e20dbc57542e792be2bb2172c60d099e180a171c997133a05da16bc5a115e10b3e199854d0a8a2cd429f405780ae1b1c57542c9927e1c644dc424f927e093a163cae90f0e219a140cf3b1e7a0a045468aec85771f545bf87d28573346c69742b792ce2bb2150c2a115d10ac616a8136831f3c9c0c78f28855b0b4409b42ab9d02116474142a9963a04c2151ce531cd1062675e81891d7d0a567a38294853f0b540984299918e) (ReplayFast.packedGroup 6 0x1e04128457381560c222b8c13d15c115be38d824e8acf158401580af02e9159670c8e3b1c0a0fe22b1c1330552027c02582ea896f1c4425b45618276028409944f9911613e22afc4a90156110a116c22d0abb0c6c5774559863616741c4447d827e050457d446f87be0ce423e4425912612ca0f2c50303c910360cf8264871f0e1c5ae838e88072bb41ce8b6507710fbe4eb871713710fae22e84ad08de270a128c71704a1061e0c38176840b0814201431f87d610920ffc3ef07d607fa18ec205063906261f58188834f069c20641fd898a07f20f8c4c503e102b60d380ad063e361a0fbc4c503ed105626284148363069c0d8419d815a069c0ce41af834e06ba003c1a7098a02b400341c9815a069c26281c91c950c3605681a706190d060d380ad0681155e05681a7063e36020fac1a7015a07d20f6c1a7015a07b20f2c1a7015a07920d2c1a7015a0692181c1a7015a0c0c6ad41fb801607ea21ac2050869063e102818e881308142044327840a0c9a190c205064110a61f78428884f0fbc213420187d60802101c3eb1d46080a2a9c3ef1d9d14f61f78ed08a6b1c4449f89b8868b0d14574453395de05d4175831706f114c60ea81d702e114be1b88b4106d514b61a38d391a8514ae42a885102ed149e71782811c61148657586c514ae0ed2231c19f04c5116e22d846315f514760458ae489e32bb472c82ab09e1146e5738633032a097a28ccae905a203241524517815a069c0f6835705710dbe1b98b7306dd14561e083c315f5144e35d86b902191446575834d1c79143e1378405052a1432285c87715c9002e0d38cef0a16002a1f7caf11d92138476541a795c6069c572420587de2bc2056c0ad07e20812286cf5b03c5142e0d881ae8a130d5c67845078b8e14ea282c7150d820432281cc950286324a280c7110e2a05ca1e6c16d02ca0eaa0a4c35d02920f32129c2eb04a5027604e84cc89ff181430144fd95160f3227dc7db02ed13e63ee87d089ef22cc1db44f59dd63bea279c18b0a9e094a278ce611cea3a221e4cae507922e2c1e641a598de0692277ce0d1c4513b6576808908ae0a42233ce8108ce3a0a275c53f16ae150a273cedb1dd50b8e055812c82533a041718e82824f04a409383a6847b08ec11e817089cb027c06144e395d60e845ce8210897f152c25f42b59aca21446b3415795ca0ad417e874315c5054664a8c9302a2055c0ba44d586da05ca0acc15905f9134e73c8e8c899b02041c144cb9d1a3a72262cdcb03863732261c2d104d1130646283a4897f152457d44bd8efe1e0c0b944bb9a86356223fc47f15e112e62a485c30a8512de37981e8855f2ba415782c505490d3e5738633032a0d3a235ca9508d62bb225ac35d024e0bf2259c8770f0221c2240c60d090112c6576831908a60e52253c5cb0b8e0ed20d9c1d503ae06ca252c78f0f1a05ca241c4a10196120a251ca530fc21f42092c3b507420584092449d8f121e1c0b94191899a132c0b8416b832205aa24dc38b16a20e3a24bc59d08fd1246235860d14f1122e2638aee890311ac53a447f86e62cfc1b5435589a20d5223ec30f075111d619c83a888e7090c120817081cb0394250848288e31364236c60d0c0511ae3098aee88d300dc0e8803088cb1c3c0f4445d9396124457644599d1a3a3c1558e751cae398222acae90f0221dc1b344518b3a2bc426381bc889b16741ac8370889718cc0c9853a8207022408144479db23bb221dced91dd107fe7668ea903fd10067428e9687ff397473b43fd9cba39c21fdce351c950fe67048e1e8647382471241fd83fa0c8a1fbcd6b1b010f2e69f8d54869334fc6ad41f583ea34ba0cec19d1a190c9667a8d0c861b067468341ef99ea341a0e4c007069238da003c007064a3882003c30d039207bc0038dd2861b0c3470541c9868207242008d9886830c7c1ff8d82863f0c7c1fe8d6c863f0c0c1fd8d5686070c0c1fc8d40860707d41fb8d3083eb07b40fa8d1c83db06740f68d08834705ec008820d034506760f2819d19ed0b5e0e78ae903a60d04571407f82f6033c042823d00fd0a061ea890f12320f2c1814239957e24720dbc5d7047106062eb818082ff18ec0bf40918c7602420d2c1a5190606dc18f8c9a83cb06940f282d71909063e0c782808807100c1404409831e102221ac403081110ce77a8f0488633bcc782442d9dea3c0a215cef31e0510a67698ee4884f3b4c77144259d42080a211ce7f1d25108673e8e92883f39fc748441d9cfa3a4220dce531cd510667168e40882f38b4721441583f238520d5cd8d035510466c781aa881f358c6bc41fb9a6e352a005c00b1a5106960fd81a518c107ee62e8c7483c73d540f141f39ea6078a0f5cf551eb1071e7a98f58835f06bc688400b835e002c68941b1838e33e20d7c40f03d607ec0f981b1035e3302207c1c719f910360e38cfa83c73d5c0f1426f9e9209ba140cf390501102679b828086a33cd41a844059e660d420c7cf11031d100e787818e864f3c3419343219e160c9a18ecf090639080e757820284033ab410041899d5606241908eb68313062476143499c3a0c961868e0683f337640fc41f79bae07da0f8cdd503e10c8e6e881ee861b001c19183251b9e0c346ef4325864a37b2191c3231bf506ae6cf81aa83cf36740f341d99b3607620fecd970391))) (q (q (ReplayFast.packedGroup 6 0x85a341cd650cca359a309c61315cd1a0646184f68cff0fb4244848280730dfc1bd846b007119f657187db0e860eea33dc47d021519e6332817488c33a042308e828b1f3a0474184670b1e04a233bc4a105c5059e0b3812702ed187630e84fe806300cc0184667921e05da324c2ab1cad101620282948bfb18143048afa8a1b199c28645179a56192428b43fb8bfa0fea056c6491a5602b220dc5fd08350a8e2fe82a2833b19240ce430d8c920c321a0c6491a560d022abc6491a56155a0fac6491a5607d20f6c64903d9069632481a4857334ac15c43039a56192418141fb9a5607ea005cd2b001634dc6a6426f8cce09ba14ac667052919d62fe8e4e8ce734ac69a46719a5634ca337c5fd1ca100c60228030807316d41ae40079a5617f4324800707f619a401c450f8cce1024287466d85ea15ca05bc6330b49019605d807b02e900ee032803b016d19ae49485e28cd338642008e1a8ccf3d0c31a8f448903357c1a3415b8c1a11ac2408bad14f105660ad81588ccb09d4573452d9aa2357429646638b563bba330c8ed11de05ca32cc48f0b8516f657482d101b60a921c9c48f07251456577831b02350fde1fb81fc80ff02a41f1807e87b305c4069821507b10da61ac851515f616f41b4439186360e421c9c03d072519566b282711acd0bc617885928ca3192463f850303d9125e57884cf0cb6125a0f2c1e50c9331640668c5a8c4735146ac86228c2702ac30946478be6389a1c6c0a908850bee57682fb17460eaa017caeb050209f2014c02f00520e320c3c461132e061a18ccaef02ea0c641254645867618cc2af46439c5e0bdc71844d183b235bc6c244c59c5e134471843df87be05c2208c44316ca11121cac3b900c20e520ecc4c503b107f626281fc83cf13140f341c9898a10420d5c4c50355001e2628006807313140e4402b89420f740558039005608c2320c5b904762b9a0c3c18702e918fe2ce8af08c7b2bac4eb81248c7702ac288463995e2136c1b84547832a151a182ce29060918de49482328c6324d4539450d9cc239ec21181dd085610d4137850d052a10141908eff1dde16ac2ed8e8d08b218be1a58e6c89c3138457844d98d7e1362316c52b15c90ad615a8ae48c4b38bc48c8e308c4735c469c83ca8c431e04571461f91de1b0c1da461b8d7e24641d145b58b6a2b9230ccae50dbe0d7230bcae705a2098c03783088a0f141c2e380710a891856577811b0b3a01de03b837e8c270b44184461195ce027c16882ad00c6098a2d2c1950b49183e04f85d68b5b12542d6460b8156128422144c59b2617c46c841af898a06bc3038d0a835f06bc69146079a2a345c5a28d028bfb391c1f28e448bf716741888388846f18a411b41a38b5e068a29ec485063600d21d3caed13960e9a261c4c315d114667448e8b069639b41fe43e587ca24a457642a7926a274c4dc42a195d20a8459482a6881f103c6ae8d50885308fc28c4427819a0eca18fc31f0851080e101842883e3080c21341d983b207c2262c1af1a4910a629e842883f314f477041f783ee13140fc8e168beb07dc70945f383ee3842100ce9f040117c6571888315c9139600e84e48bd32b8409e85af020912de48f86df096d164649485908b4f169c578459b88d6166a26fcaf114b6131c1b544658dbe1192226c44d15e111a61b18468892f2bc41b08496865b18a419641a3801a068a237c35f09ba11ba268c90f05ee24640c3430189a20f7c189830084ab0954574416b89be05aa297c52f15e111462288af0811b147456c808c864b069c192410382062b822f2c09f0265135e26b8ae68bc72a2c53c45e189ba137c0b845df951629ea2eecaf1043e0dce2ce83728bb73a7410045d98d8a1f3226cc7df0fa5135e168821288e3135c26c817088db11b423884d702e1036e06d80e102e103360668ae0826b04cc58a813483bb0c7c213417f82fe07722ebc133162e04da2a9ce890313154c74c81888bab027c573429f80aa0a7a21fc43f1cd913ee3ef84fa8997007400d815115c1037e265820081bb037c06e8132880338bc5b18e3083ff10040ff4439887239b2260caeb139e13020a1c14315c111ae2358ae48ba7153c0c684ea8a230b440994155897e053c0aa82ea87a329c41e840b7816e05d20f2cae118de0792182c3050a21139610b84e48b9f14ec05885428b9b167418b83630b8700dc1c441df827e05040ef82168b830f8431582e484ab0a9c59382548b7f08fc539447589ba11d22dccae70c660bb2128c25115d116de6b2852b1acd0c1e18389b88b6b1d2c57145b3814e0e0a2d7c0c5018e05c22d6c48d15f5166e545859a8b5714f476f45a9969e0e622d3c5d1089916962e4853a8b4717242a145a18e361c640b9412f825a2c94097416b839605aa2cacae90e3616522cfcaed072a2c6c1cd459b95da166c18d8aee8b372bb424783948b2b03ac071859515d1166602582a88a3b1474570459590ee12741d94591951629fa2c7c00308c205d22c6c1c30235162e32e85ef0bf20bd45728ae30ae611522c4ca8b06b9161e0558ae68b07000c0bb457f816a02dc19542f395de0c6c179430791de0c1a164c2c9060d15c638e85710af909865738265163a0982206c40d08a915f6570803d091e04122bdc48f0ab115e609083708aef2ba443b835a8ae7067c2b98ae68aeb) (ReplayFast.packedGroup 6 0xdb4208849d076e12ba208c65d15c62ba4575841110ee2b92208c65d15c62b84574878106860a741b3819f15ce162c2fc84f102e201440df43b7848a23b42f7895712b61a8c1db841101562b9a257c58915c9127632e8ae90a162b8a1b6cae30cba0db45748781076621dc572436d95c617bc2fc865d15d21c642d0849d06da065c572887706ce067c57380ab0611129632e8ae915c61e042af80010bde17e41b383b30e361c6425784a48abf2b8c32e8ae910ee2b92122cae30cba2ba4122887715c9091632e893d127e2ba4571849d14e217bc2fc8367076615cc2b78197048a2b922abc0570769143e38d871904d513362fc827302e2162a135c22b02e6093c1f4409981321332053c0a704d513c6053801289bb029c1c14411867a23242084273814e004a135c58b02e1006e00d826b04e62bea257c1970ae51216332801a878718ac2af439b95da16a41cd40c3832e0c22050c457014204ec06143c180e62b8a1cbc31b085d0dee32e8a7883b307940d38d0b0d52076205bc33909ba02da1bcceff0642143a1b5cd510aad0b6e63f850306190b3657884c70b920dd214fc35715c501c603d807104bd0a56242855884372a8c318420f8d722bc20ccc2db033107060e089c3026323b42d0407386b201ca03cc35900e701cc572807909c218da03cc07315ca01e449486cc80f32b9457785d100f20b5c226411985d60cc42a2407995c203340398ae510ee2bbc08c85d10b3a15e419583bf0e2e19ac31a8295042e12a4098407395c201cc57784cf0ba21132039c07303a2072c10a407395ca21dc57784cf0ba216742bc8073053a0daa039c11915de167419583c5077e1744267857907862b9443b829f00e60464577859d06561744267857907862b9443b829f0d92067c27883c1078a0efc26784af072e0ea436083790c2a181430482cd014a2b9a039c5930ca619741b3819f00e60f0402a85fd0ad6081c03c821b041e0dea2b5c4eb15cd01ce02a85d100e605d42758ae686f3085c0ba80990bad01ce03c837900e6083e036820e89e301542b586a480ef01dc1cf407980f201c4107429f95de133c38b8ae505ae169a098c055053e1ac4098441d854610721e1c59707860caa1c0c1e509e104661c0811909c218dc572411987022b9c08c892915ca1b3654586ba8b4706542d146cb833e175a1c0c35907011a9636486c1033e029c0974381895201543658b750ba21a942bc833b07020ef2352c6cd00aa1b2c5728877053a1a9457346cd8d962dd457786cd0242169a366c6cb0cba2b9443b842681d3275c33080e88d97136c57785d116a20daa364c1cf06cd13d6773828909e906660cc8afc8d83074436042cd88fa2bec16685d68c1f2b9c16e860e8d8f3c1c190418b8316168a289c51302e5183e5738629032a0c22278c32506ae1aa2275c13b0c1d0a560c5854f09d5080673684f108b2062410082948d83072c0b846bf899e0daa35ec877084d1aee53c8bad14e9179609d85e4884f0ecc5c38366853b0a7421345cb8b962bc2328cae118de19422b4ce3d0835132e26585688d73133c2ee46b786c219fa356c0ff025107ae5758e1b069a1ab20f1c1eb03c51ad612182410bb902b66a880ac828b14740a246b39d120802339c5f51c4d138e745820087b7090c1ed44d5842a16ca252c4a509a907ce57586bf1232138a0e3c1c703e50e36315838c8ce306940f7466f9c7a13f2312c6a70cea18941fc85b707ed192673d8e8c8c4701241754135815604d22b1c1830b410ec61218ae705ba08720fbc1df0ac5068e0bb82210761004e0088013034507260e481f6835706ac0fb441583921052137c1ab082907ae13781ea838f09bc0e3441b8cde106a30fc66f1ccd13f63378e64835f06bc33941e79b16079a1ebcd210ce1022e572838307ae022c27e8aec8077275c01d436986d22baa1ecc23d07b1049e0938aec8c37186c57544e58c3e2baa212c717084910a62148ae88037006c27242bd8be20af215fc5f1057d05f62da817c89e31924278406580ce01920fec6b303f90dee1bd8aee8b3304f42cc45578aae07f22b4c5691ded0996184805904c9037e73d80de83b3354431140ad815a076215cc2b906911ace69c8556852b16ac76d8eef1dd63bfc77d8321052919d671d86748d63067c1b346af842e04d233ccd3915ca0fec0038e2f1c62189448785b686a30ccc0ba414b992a052c6494295831e0c74137835103d60a540f1427584e219e2002cd651ace16dc13a827100090df60fc8eee86f70dec5b8837c8ccf38bc71886250ccd15964658520880319d420085648d5b388c353415382a60552355cd8903cd1aa668f86708d430fd4350438d87ea0e32353ce390ce91a9616e81be8d4712b423d89c28d43029c22145698ad23be234fc2b91a891a7615c83ca830f3a047418467030d1a6e1a882948d330fe426283fa8d2f383c7114187933a061a34ace750d2738e433a8e608d2336140ec468f857235146ac468d8156185a2b5c33507510d061a081fc8ad315a42b5817489831304575447587e611d2260c90f098119267318e750a3219247444469809e031c234468b8002168204dc0ab025d00ee25689cf0266085c01d809a8d13015c085409b81361112343c2170bad119637984648d0b0fe41fd412795ca1b8409383c881732b8419581070172)) (q (ReplayFast.packedGroup 6 0x67c2b980ab0b3213ac0998263028204fc0378175065e113c22f83688027197457180130aee2b92009c65d15d2004c0308ae30f0200cc10c87190cc20914014871b045616843408a570bde17e42c3806d0cba2b8c2f785f9032e15cc22a8ae480db13645728877082214ac1e740338cba2ba42f38ae3002616d4019873d15c900ce2c6850e80531974574871b0e32004c115806d15d9004e009802915da123c5704029805200cc2c585f915da19745748ae104e61c5c0668ae30bee179c2f7851d0a1601b45358ae515de2b9c1ae82c30e7a0c52019cae70052162c5768ae10bee179c2f785f916ea0ee403e8033031a098403d85430ada02d203ec31315dd00a65768ae10bee179c044839900ce0602009c65d15d22b840668ae30bee179c2f785f900260264572887708aa12743328ae7033e016418483cf032616d43a18319023605c2009c65d1af633bc0308d0315c60d5c574865b18de1c5c63f8ae10a06145c03c8e051c1a2dd42f385f7048a06c40d78d0b0d5235246a28d5f068e1aac2fa83050016103c0e48e29082e106c03e80b10b1617e42f7801315ce35440fe8323139e0d2c77380cd1d2a192c3298aef1dae167414480b5029204f4014865d15d2196c5708b750bce2bbc2ce85f90bde2b8c122806100fa162c05a8149027a273c0078037023601140b585e915ca14743a180c4805300f40b8857b0bf60c2c1888e57091a0dfc01484fd0a4a12fc20f8f0704c2020c0b581dd0856029a0b5c7db0e2e03343c0845d03821d3c0dc819f021505265778175062e092a08dcee715de0a2476b865b1d2a01f41a5865d1af633bc0d881af15c601841ab8d031a161aa46a48ae915c2140c637871718fe145c6a28d5f068e1aac03c85f51c0a3834182800b081e07247148417083602c401b857b1cae13f420f81dd08562dd42fc85ef0bce167405a8ae71aa207f419180cd0c96194c5728455033e3c1c05340b595de2b9c2a7818d06ee01d413040a795de0a2476b8ee70a4e1a9c7308e7b1d1a176c2d58eef1dfe0c840c781e30d360c7427a8edb03123a241ff83fb07f2386425485c703ee0f9a009cae115ce2ba405283db15ca004c208851d10ee2a2c0628149079216d413880a6816319745748ae1019a091457185f70bce17bc2fc8b7515ca21dc545845515ce067c058819f15ce026404f821f05ea0c22058c58b043e029410e83db0026063428e8249029216d4053c11b0a66070c0018221075501f632e8d7b19de01846818ae306ae2ba432d8c6f0e2e31fc57085030a2e01e47028e0d014e12a470c8e231cda06c40d78d0b0d5235246a28d5f068e1aac2fa83050016103c0e48e29082e106c74a8d5103fa0fe433c86750c3e39e421184590bb6080c32d8e951e0e01f2053c65d15c617dc2f785f915ca2ba45708717019a1154573819f0ae602ac0c6856680fb39b422c85db1dce3b5c2d58eef15de10cc144820080f30764348406180fa2bb4571865d0162179c163865b048a2b8c32e8ae900fa2bb403c8aeb016a02c428e806115c211a42fb85ef014e05ac1738183060e1b7c57242e7895a273c224416b8bee17e40b880a70b5e0e0a058c65d016a1474030807d15da2dd457084690bee179c57383db0b1605c4000831915d216840c18ae115ce0f6c10f846902e216d416e8ae90e2e0334577859d06220dfc1d486150162085c08385f1079e12140ba8049021502d632e807d15da2b8c2f3830f0cba2ba403e8aed15c6179c173865d15d201f45768ae315c211a42fb85f9016a2b9443b8a8b06ba16d40b581710b5e0262173c11b0b6a03165728877095d02d60e1865d15d201f45768b7515c601e45758ae108d2018412285f70bde17e42c5817102f602d40628ae10b362b92062cae510ee16541ae873d04d502d65708aef062e062c01e846902e2070c05a859b15c902d6173845d0bd2010430740618cba2ba403e8aed16ea2b8c03c8aeb15c211a412285e70bde031428e80610b1602d4062851d0cba01f45768ae30bce0c3a05ac17102f62b9443b82490b2a2a2c57781490b6a1cf408d81c3016a0eac135899d132e160c0c5430f80022ba457282c710ee168439e84ae818b197403e8aed15c62b842fb85e70bf20c3c06282c715c211a40b8858a858f00045748ae510ee165454582c702e618642da831995de0c4408d40c5818a16ca187c5f90bee03342d98ae108d2162c0b8821f08ea0c44577407d80da29ac57185e70cba2ba403e830f0b162b8424785e716ea2bbc1db859d06da0c641af803d0bd101f603e85b50a290c3e570808908d2115c24785f70bce10bc18784cc86db1674179418b82ea0bac0c543158d1605c2161c455033e12c42b980ab082201bc0ba8217008a042a12dc9cf04b50afe745818880db01b42da85e70a29060632e8ae30bde17e4572841101562b9a03ec51d0a160d72036c5e70a2a2b841cd806d0bce17dc571836d15ca1974574831502ea085c252858b0b5e05f40c082c3081a21dc325848f007a15f40808249057e05c403e84f0862b0c54229859e89e305d410b8045021500ce1ed8399077205c405a8175006617a21cdc5e70bee0db4278806700be0e6a278cae30cba2b942f785f9093b1754208c455033e098a206cae9084a2b92036c5ef00da19745718ae50bf201d420643b795de0c6c30a436d894a) (ReplayFast.packedGroup 6 0x3e38b8ae7007603340078af10e321c6c49a822b008a1c6c38c822b00761644572404595da2b9457783af060216fc23980c0801f033401d871b0e322b84115800f07ca0f8453f8aed15162b92007c05915ce12a4055862b15ca01a400782cb08e500ee57080b5008a2bc438b80cd00de0aa405a804515e21c5c06681310076143a037caeb06b22a8c573859915ca02ac31a8aef0b3a01bc062832f0afe1112037c63506d22b8c05c845500de15ca062c0e302ea13ac0cf845515c502e657380ab07861042034c38315c500ee5728aa315ce02ac31a83c715de16742678a6f00262b9c0a481c315ca18d4076845d13860b842f5858d0c2a0dfc2da8ae3018a147401d8069038100ee1fa80ab043e0cac05c803b05060e22170cae715462b94055863505c20e0c57140ed95ce2a8c0558635079e2bbc2ce81c30c6a17ac2c680ed00d2070457143cf85c20e0c57143c795da0f84170838315c50e260cf845487071154208819f0ae601bc2b342e195ce02ac16883690acd07062b9838308a903b61fa83c7042902d657882a914de12b425084a915d6143c0e080b507c217ac576858d12a616d40628ae2816b1c5c15484a915d6143c0e181310b42232c0228af100262b9431a80cd016a2b9457380ab0b72067c168845515c502d605a84dd15de133c27f86030c1229bc1f584a915d612ac2568ae70156295c13e83b500ae03b40cf82d108aa2b8a076c1370cf603b41e9838e816b29bc15485a100022bc405a8170808b2bc40098149055203345518ae70e2e2b9457885a1000211cc53785ff0bda1804120824305962bac28781310c6a02d40578044859708fc060c05115c606fc22a40af8b3a2bba022c1c3015602bc224821f006e02ac195838908ba12544e1861506fe00ec02280c105960b8422d40b589522bac098850f07d6070c05a83c7843e170a154cae305262b92022c175042e011415443c395ce0b442c382628783004c36642739cb22bb41ff8272823f047c1da41eb83d6100435343af80261702161c5c905850eb635386750cd20fe21d4c637175a19aa1d3c18d0a9e14fa1c9c5f110ee0a920a1cc950286324a103caef0636167426380770496081c1c943a5822e18b2176c9230bc50b062d582c082732b9c31482ec80b3032457382d1047e0f0c055862b09520cbc30b805902ea04f402581388737340c1ab836c873314b43554149829219fa1c8c54d0a9e085c250810b0ac2188a1c5c5bb0b8a2bea097c4ad13ae04ba0f4c93f03d1016657380a300b2098a1c1c6350c250cc6198854d02310de620b84190cd2389a19acaeb13ae232c33083b4801f12a40558335001d07be0f281ee86ef0fb430543738aca2baa1b6cd0b0d510da63468ae686a70d7c1d443478aea2ba219cc14909050c661b18658858b0b141698afa862b1e0457140678b46046429f81970b96171c2ec8aea80b30164033844886272b9c3158612861f0324570411f823e0e92056cd3901590c2e2e58374844f18341134179845605e2183c37315e1077e0ef85550ab611f2130c01304c10c16576846b0aba100a17ac18d0a850b9e1ac82e715d503de71186a701ee38c20cdc68303350b1e1638ae885cf0ba41b083ee858f18841a142c3898e0d4a160ceef085a0de215ec5bb0a9204620dfc893033e06fc57342278c4e089a12dcaf10b3a1afa0cdc5b715ce000c32a817481eb03d4076840280c71674578405380a6018c12f40d984b62baa068c2b30335023e04780d101b22bea10dc22b0435095e26385c909e60b3c0c5821704a70124085411d8c6a1242086c4ab04ad039e263825281c70b4434340b58b3a2bba04bc8ef139e025c49a89c501c61b0c05a8aee81c7038c07584bd15c502d604b88ef15e206ec22e88d3139e167452b83b5121204341e380b4812f23bc46989cf126a03ac07380cd0e36140408e8ae915e2025c5a0865d15ce02ac1688aef02f2138415e8a570769025e57888d3139e295c2728359012e2b9a15ec2bd089905e65518a7281ef1a9c312890f1c5d03ce2e583b4812f2bc446989cf01560b0407380eb0a021c6c57482d115c2047406688ef02f2295c2728909078e175c15e8ae9065614bc04b823d054a03dc079838a8583167457742bd875e0eb40964295831209ce1558e8884e30cec254844e80f7087c03d426195e2172426d8374849301cc57140098cae0022123c3610a7909161b082948013127c00441e98dba1ba40f442358a2e2b8a10cc3a703860e22104caed01fe044c1108923075507de02b86c505a204b20fac1af036233ba0edcae30fc608d20ecc12103b506060fa81d880f307d403c416b87822bc2067c6bd15d1028604480a0813b0fd412380cf0139058e2138ae882ab249423241538c6611120a6c19704121f4a0a4c36115e1050631982ce806b167401a413f8b3a14ba08dc2e90c7e11fa08cc545166e1502026c05f009a097a081c06700b6097a05ac3f1071502c6577851d011200e61758038814f05540a9814d05d5026609d810281230ce41854083857a0244160407d95e2072c27481e080f72bc42ce84cf08fd01b62ce8390802b058c0b683a2801f005400782150c56110a030c6a906ae2b8a019c141093204ca014c11902e9004e32e8ae915c61e04570834300262bac2fb85ef0bf2192c32984a915ca21dc22a829d15ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3a5472b8e6d19de06c41cd830306ae340c63781ef0d3e1204005840f1af61aac0e482891dce3b5c1a18c7f0186140c03c832f0ce6383c1518e23069239e421181dd0856074468181d715ce030c6778c7f15c60d5c6378d7b15c2140c03c8e0f1aa200ec577804b1c320484011802501263a541448ee71dae2b9469c8455016a067c085813b1c0a3c1c1008685012a1954321409395ce02f4572403b95ce33bc0d88ae303a20e6c18183571a0607bc34f84810016103c0eb8d7b0d560724570809b0042009c090811f0076033c572403b98fe140c6378ae915de2b8c1ab8d7b19de01e419781391126030c70783250126012c6778ae315d2224c061835718de35ec03c8e0f1c32388c5758ae91aa23a5449a8ae100262bbc1448ee71dae38142bd859d03d62bb472b84df067239841a58e7b083e3a340ee85db085616ac7778eff15ca34e443b835b1516050c22e89a50b9a126c260819b000e00ec0c48edb09ea0c9c0c781e30d363c1c18e41439a72395c70c8aeb1d2a3b5c57781271e0e0c840c781e30d360c7427a8edb031200ec3428095056a199a09cc45515c9047e0eb812115c6009401180bd15c9026e04d8e9503ae2ba4090811f076604e42d08d7b15c6074467781b107360c0c29686ab04de340c1288c7f06ae31bc570850300f20cbc0618e0f064a024c7988021004e2bbc76b8e050af60c8c1d6833902860a4c572414385123c1c1d2409b83ae048408f825115c22b9c1b3819f0046026a09cc1d71af62b8c0e88cef03620e6c181811f0a5a1aac1378d030242094463f835718de2b842818079065e2b9c0618e0f064a024c1b3819f1e62008c0108027027227cc5778ed71e0e0a24702857b06460eb419c83a501363a5209cc027127a29d4010813915162b9204dc4a1013504e65778aed0af62b8208fc1d715d22b8c43b8ae482332ba438b834481fb067c13140eb84620f7422740db801e1aea06ac2e9095a11e44dc40c59c1a0c2a061cae10a0631bc63f8d7b15c60d5c67781fd1aa102fe17581750666046205ecae910ee0d9c067819f0ced02560a1800680d307045704063853e07f202cce0f064500b6573802d015600041c1846915c100b60168ae9001e2b942bb8ae2805b2b9c168823f0c5209ac0ae84db00262bac000802d1546184c16180ab0b7214e429b80db06ee031402c84ad13ae14440a986a1017e025406a8531043e0bc202cc00101b602ac168823f15d6295c465801301d603f41b983b50592015c150826915c20ab40778252805b2b9c31482d1047e09ac57580ab04c6000409c80db02ba136c06183090a72018c1b988cb14ae0ed402b82ad012a07dc05e827d0c2e184417b89f3146e05a408f862d04ba070c5778059018a17f4302828704f200b413d81b703b5018e4f98013000212b44e784430d4217ac298806880b32bbc031805880d3070c4658aef00c601a2135caeb01d603c407e826a821b123c086403b807609ca1d7c3e307bd0a9632d89b8849b2ba41268b4105490a8657485bd03aa0a821c2c5c90a8d0d36576808507390c56333834d15d5024e2b4809306690a9e0f2839b19e109c6055827083f7340c0fd40e3853e1a72051c66f0692024e3348e22811b1c5c1534083877e038a02ec05d0126020c046404b8676131c1c280a305d6171c254804b06b20f141de40a3814604fc5748717062a0d1209fc4c70b8e0d6409f40a386b2028a177c0cd0ac22b82051c5c7098e16742978ae115d20c5405184a902762b9417780cd0aee2b8a177cae902660bbc358425383ae0f6209ec13d04a507960f286a907ae181c0f743a59cae2bb4773850c860b34e41828d510d390e66007835a871333bc0d242f599de0bd21c2c5c702310e0e57384730c1d01f657885c900f90926578824886f3090409c430181820e12164caeb001e0b220d2c1a50d520f5c303867083f7042468583d7073633c433841ab83f606aa137c3010606103c296826e869338fc27e43399c7e187a19ace3f08350cbe2fa8378864b17d471443178be60de2185c5f31c51079e6b881e6860b35c434841f583ea3522005c1f5001506be0d78d46860706bc6a44301835e002a11ac23506910bd611a83ca840f08d46a241e583ca0c920d3c1e5034d06960d2832483030d6410340ad830202b2170c1d30d910b6607e833485972b9c03882f480f701ec57840b981722ba2161cae70156135a130c2c315e107a638881e8808b0f74022422784c22bc2086ca8b060903861f082268133026457040c585b20432018c0e106c6075c01840c1821e0e92030cd7b03ca069c0d780c100c203120cecc7f0a060c0a062c0c50339070632d86b6829338140a441ab881e07020cec1ab033a1aaa154c36305070d7c11e426f8d5606aa0e0c399035506766a4852c82932b8c0a481af03ca069a0a4c00b1a72351c207826f082a14b46be8ae5029235f4572842518fd05260d281a700c2109463780c0821306940d340ed8276022408440e3862e0caa062c00b1a92103a060cc7f0a06067205cc78d068902d670c8e2303d502be52b84d880df0c6c32c406995de0c2c51b80598aa20dfa01dc3ff0a31003e01d800f15da1c6438d822b0b222b92007cae515ce2bc457087190e3608ac0078aeb15de0ebc02c8001127a0fa423981c3015e0c6202cc5a105262b8a022c4870671) (ReplayFast.packedGroup 6 0x33419f403f95de00fc2638af0807f00fc5778af10c7e172443b81630012274c38b8935067d00fe004893510ee2bb4577803f02b601145758af115de131c57783590b3a020c2e8805515da0c6c247807705e615e410b8089036e016a022c93515da2bbc0ad831b091e2bc404b84c70b3a05e40dd82f30112100a01fcaed091e2bbc18d804505aa2bc40e78ae7007e06542e484c70b3a18cc194829b06e901165778aed0636123c004893510ee2bc426385c915ce0b74022835906620d6c01a8099030204740c5404595ce065416e8af10b922bbc2ce8009098e24d45768aeb139e01147838e1915d62b9c0ca887705ba2bc42e4846915de167400484c71af60a247738aed063605242478e0518fe042428189351cb23b5c0e5812119de07dc0db8c6f034a1944065830309021aac18b82a3008e11ac319813d1a72050c6a885a305ea028c706854f01ee085c730810b00920bac05885e502060a4411a8477040d011e57882d715ce0b74577859d098e2bb418d837f008e02dc3604045867e089c1b880cd05d201942358633027a168c2a782170089019617482dd15de167400484c715da0c6c1bf84550f921f2c02380d90ac6087a023caed091e02141a685710772019402341f795da004c10681f682f324d438c8178840f3a541034179801e05e211ac43f087210f416784f30d5d00fe01e803f071d016e02d839c846339d4131869284570694677405b80b6175c158819f06cd077e76d81de82c7073c09081628427381418b4207832239d40ee81890856176c0a8866303c63bfc190813e840310ec77e41f983f210b20f5c1f91de1079e2d5842c83bf16ac77841d39cf63a3a0c8ce790841062673c8e8e82a33cc421a41419e62102209fcf31080904f635d8252814b13ac052400d801a1352023c04715cd04e60c48aec826f079c572409f813e2b9a099c13915e103be38b82ee80bb03bc02e40f181e20b62079c36f15e103761bc8ae681af04fc57840cb83ca081a052c5e5013612b42ab40a18546107a023c0a5008e084a04cc717019a13aa04acae7032a0ec2012ce1915d631fc04c809480132b840128af109b61384004863715da11a42f0807f15cd018618d8318804b2bc42e480250012073c0f0404f95d60e8c5d08210804b002414d834e8037056c179400995e200242638aee80132b8401280f315ce065457885c90c66173c57784f3042e02ac5718877016e00240e581d30b5e082c100400995de2bc42ce82cd15e2122c0128ae70c6606540798aef09722bc42e484f30b9e2b8410b800915c22bc42e480f315de13cc57381950c66173c10b85a515c610dc09a80cd0aed00260048ae315ce0b74079863315e22b8400d80cd0aed00962128ae2803702ac57682570066037427684570112124c00d400995ce00242128ae2801302ac578892901e6065454580130b92094c24582dd016e18cc5708aef09e612e40048217039616bc12b803301ba0134081801b01ae041a004c0f315ce06545788a8b00261724494825315c2122c57784f302a23b5c7838f31042e16741b88ae318de00241748af115ce2b8c245807305ba03cc2e48045019a15da004ce57001203342bb4009834e31fc570800907120c0c573806105120b7474a80f31dce18cc6bd8af11cda095c23386831a7214b46a186ab004a134411a8cee808b1a24027400995c20284576804515e2122c578864f15c22b9c2e4863300122b8c07985a301961e0406740cb85ba02ac065813281432bc405084e109b618da099c4a103be04ca050cae315c22b9c0798af10c66168c57780cb026e033c09080a080130b7c004413785ba0e42086c3190bc103ce571887715e22b9c5778141098e2b840798aed0b3a04dc2ca82dd0aee033438c822b0e2e2bbc18d80ab0a3604f40588275021a0bf453a873d049d03ce57883a90026003c0794141898e18cc199854d070904de5738af1001e0b5c009813681e7172416b848b03c1038e70284ee81ab038c1fb40a18b3a098204cc685003e19542934025865e09441518024811f03541c6404f95c2123c16e80ab006604f431981950972150c27980f305d608c402780990bca028404484ab0282023c1cb414187c60ebc21b8191089504be11e834e81e70b7409e8141015618cc575809b025e05d41d384f3067a03ca060ce0f1c4607aa00fcd670182359200ec01f003a190a131c0ff021e0c5200cc115022e0c5200bc0170032190a129ca79091618d42e742519c0a028a100c2b10d62042a0fbc0bd00f5079e428874305f1076e1d68e60804f354401341d1895a275c17141538d3e054a0e4c6a7067106de066830f0765054e6a88d5902a6079a0c4c31b0c1a0e5205ecaed091e021405e4169853e0c120a1cd510285028e70680a2804f1a7c013415d8d3e0ae2051c3250145050e69c84bb0285054e69c869c82870c1414f413b86be11ca09cc5c90c7104de26786b50b81047e34d8f07063902f6576831b0c1a0ee205ac54f09920634314853e813f08fc30b409b813e04ec09b400b83ae2b8c04d8ae900162b9443b807881271a1432a86830c8501e61cc8ae880770d5c34f83571af63544013cd590609009673c841f1d1a07742ed82c080431a144ce84c480172bbc0058ae1004e00842bd400b95de00ec573804b1c32048401181d103ae00945718ae10126)) (q (ReplayFast.packedGroup 6 0x38643238e5715da09442778044800f001c06b8aee800f2b8c016805518fe07ec68181a51afa2b9c69c852d02662bb4003834b0a06395c74a81ab1c0a3b9c6a884bb013202840d785db0c920074637830c805b35f45788ae705a2001c064822915e21974168823f1a722bbc76b8d51005a3b9c6378aed0696015463f81fb1a06069429681331cae1aac1ab8cef0ce2057412880a11d2a0774144842b0a060dac04a86490bb6198c0c5816303c6047c77d84e70aa602141ff402d95d62bc4149802d0156025c12e8173039e096a02ec08902f210c40ca816303c606d408f400795c631bc6a88ed715de001c02a83571afa340c63f81a503f634e429686ab026639b42818e5715da3a5416d815d04a2052c0ee8cef06d6025473a81d30336176c04640579dce06ba003cae701920b445788d7d0cba130c11f8429045204840eb82af1cda015463f81fb1a06069469c852d0266395c355835715e233bc338815d04a2052c26d823f0cba085415982d101920e4c05580330c662bac2818aed12522a2c74a8aef1dae0a24048861d03ba0f641c5851d00ba096c637863b055a0ba41b584ad00ae025473a81d30bb6079c6a8809f06260b0c0cd8197026e077c2c7818b02c6078c08f8efb09ce05ac77381ff045e02bc1fe83cd0b6e001a06ec0dd02e1019624a85b10c9a0192037caef0c1a0bcc037847080e735446818cef00e619c40b4410995d609f40848210813739b472b8aed09a6062404d818683cb35f41fb8d390d3907466a88d390975073e0bd821e81230d7c0484045808a098c08541c99cae028c2778e5715da134c0c48231025100a62e9802881ab01f4681830d01a9071e2ed81af95de3b5c144807481ab0354284868e82bf171c19b4045828639b40858075002e0112085ce6d0392057c03a85db01ee062472b869481b33b5c577828903ba079c7368d7d1a0633bc0d88ae306ae0db4331818b02c6078c08f8efb09ce154c73a869309de134469c84ba80e707ec6818ae319de0d5c338868e80ab2bc402a846900e5015602a810b03562bb200fc01f0caa03642ed407583ba01d2046c1df051202320d5c9290d99042e578846908de042a074c50101d101ce0398ae6834f02e406040d1833a077434980d100e9050657382d101560c2200ece1902d213bc00e4077862e0a7c0a940758cc6079c03b401d812a1a4c00e801900e902360fc80778316050403b40859c0a06aa031cd5115ce018c0498084809339647368aed0556069c0d780490a5a04cc20e81dd0d5631fc0f7815d04a203dc2ed8663018210c42a981511cea078c04a813f011a0dac265818a8207176c08140c186fa10c40a880c103c5026635580988207040c0e341cb831604fa060c13f0316065406084e68207040c09f40839cae025473a8082833734e40cd8ae4836b3bec06082008207198c0c5409984a2040c04c419b853e066a0d6c04903e906961c481f482bb057418240839cae020a08dcd51023606920d5c093053d055602c81da8287050c3178154804338645758e5715da1acc2718e8108ce00841fe419b9cda154c15f8e811d0611841fe89970336001a041c1ab0226020a04ace19012906ae72b8aed0aa61ab4041ce1901062baa004c1ed0456009c0568d7d0012340a0d2ce05026902167028084833b0aac0a1409187e602420c7cf01031d065678086c682833bfc0a041919dfe063a0c5ceff0d8d05e676e8eea82d73b6c22341519e0e05420b1cf070409057e2b4819082ab0cd40c8414b854606420a1c335083d04f634f8480826b0eb419c4085875a398a008c51d010a12bc576400d80220032065c19d18fe140c06541338d5606ac10940eb86a203aa097c531041d002e57882430482087c26d8aef0d6a002c23982150121046e14f81fc812738640fe8093000d02de10c83aa80e702dc085407195ce0634038807304bd042e0978ae68213015c0e841038caa1342027c15f009d03de73682ab09a503662c784d2811b31fc14f808c81ab032c6ac40d18162176a060c2891da902e61ff829481630aac324409b9cea005c3494045808a176a04cce1915d61aac32382510cde134400f8526812b0304730408d82960daa044cedd03d5001e70280068107154c15f84670d320ff203ec1a7054d01ee0fa852c80ef04fc0f1407583360352039c07504b1019630480d080b71c440d6405580aa136c5784055801e2ba457881cf0cba17240f0404999de0792023c5010a2501160c384d2807f06d41e4400f807e003c575816a801f00fc004800f0e2e2bc448f8aef008a00fc004800f02aa274c38b8af1123e011c152865d01721982023caef15e2133c08d8009001e125c04640458c6e138416b859d05ce17241b8400f95e200fc0078aeb00e62b8a007c009007e247c02286cd15e200fc0078009123e0f04022400f801200fc02289cf15de125c48f8af1099e046c00789b8808b002401f8af115de131c57380490b9216740228a8b0c66065448f813d05da0d942d1854f042e011a024cae310ee2bc457784c70b3a2b9c2e48469008a0124577809500aa2bc426385c9046e0cf4196854f05ba167401f824905c21614360820b0f921f2c188809b009e0bdc195404982660d7c024405580fa01ea022c009139e2bc401f891f019a0b5c022404981560e0a023c441026900fe01f8ae2808b) (ReplayFast.packedGroup 6 0x7440f781e509a2026404a80a10c92176c0178ee7035d00fe57686e1024e0f244e389c910a608cc147812b057500be57589d706e603a200cc003002a067c5738aed15162bc411f825503aa006439e801080332b9c5788aed000e000c00a819f047e09540eb81d50c523a5472b8d7d00aa340c575807d00f61aac08a80ff0b6e07442688251022604a41ab8d5119de07bc0f280950c92176c0a482131c3219cc34b8143099e1b8400089d70d8a2a2c702801904aa075457589d71516015452b83730a4202440b98a3501a6141415d83930f3612d200ccee700320cf4253809107b214c40698041049a0b2c07d80f9005e149c1c781c30412036200ccee71d2a395c6be80551a0601f403d86ab022a03fc2db801515ce08fc0e884d104a205241098e190ce62bb41ab8d5119de07bc08981e50d2e050c09480950c92176c18f86e115d6001c05a85270d0a0ffc2a9805d03fe0ff473687210e3e0b0c42a81a28023024406983930969000e00a819f00022bc42ce800715d6015470c8ae715da395c6be81491d2a340c01f8ee7098e01140ea8cef002206c417486610736137c702807b03a20264355821300061cf40ea81d7151608fc04883d90a62034c1c980868007011c70c8aeb1c0a01546818af119de06c41cd807b0d56191c0a482130cc20ba40eb803f098e3b9c2ce835715da3a5414b8285047a0c4419581ef004e13bc0a180030032176c0d74047808e045c0888129014206bc2ed801903de05a2023caeb00aa137c4eb84fb008e0aec31a812b0bbd004602a8007000200fc67782891dce354470c835715da395c6be81491d2a340c03e807b0d56084c00881d103de009c12886731a723b5c702802d09de00741a581430c92071a001caeb13ae1b1427d82bb029a1d3c09581770bbe000c30d8635067a14fc1758053009a041a023c73d15d6015426f86c509f60aec0a6874f04ca05dc00182eb0a7e0cf430d83a30656048c18883bb01a60e4a022caf1060e0aa412a4011800e2bac02a8001007e00540cf8af10b3a275c3628ae7047e09540ea80450b96294c26f835f01a60e4c57881d5043e0d7c0eb800715ce18a40088111022e034c11f888b113e2bb44948a8b042a0f64054808b0a3a039c231401195ce2bc40cf81d5043e075c023821f06be1d0c00883d8808f01540038af1007e2b9c314823f098e05dc0018329031a027405f4045847e09540ea862900ca131c1d083b5067a058415e84fb029a14fc13283090a76152c17585c5007a029c022853101a6010415785ad020901161f9831106a500fe57589d70d8a0a4c52b82ff0cc203c41da8047053100560008af10b3a001c57589d700aa1b145768929151600fc0bd81e90dbe131c04f81d5043e137c3e884fb002a0f3402782fa807f05246be80551a062bb4003807d00f61aac1098ae7008a0204773811301fe04a408a85b7007e35441ab8e571d2a381467781d103de134404c81e50142025432485db035d020657586c515da0a4c52b80f101d1011672b8d7d00aa340c578800715d61b144eb8001008a131c04f8cef03620e6c03d86ab06ae2bb4494859d007e020426f81ef004e094457381d706be08f40a482131dce021427d87d7032e18cc309408595da386472b8e95022e044409480a10032176c0d7401995da045c08881290032395c32480e30d25020657589d70d8a2bb42ec81250cc204ac119406782ca0e8a022caeb0526295c3308124807f01540038aeb0d8a000457889d7099e00fc0bd81e9013e0244298403f95e22bb40038ae70002015457586c5094616744eb8929007e060c39e8045011a075c033819704ce06e452c84df0fba0ba41af89c307b20894429814480cf18a411f8612808b01545788ae7000e2bac000859d008a0ba426f80af0bb101165788055000e2bac36289d70002133c04f81d703061cf4573859d0c7a137c1af821f01a608fc1688393010900fe5788aed000e2b9c000828900aa2bac36284a31aa2275c1ab89291516395c6be81491d2a340c330807d00f61aac10980451dce00fc08980ff030a045437081290b6e38140468cef03a207bc0f284d10132025405086490bb6080c21580670b96025c1be818b02c6078c08f8efb09ce3b5a033c115030a03fc08980450c52133c2ce8aeb0d8a2bb42ec81c507420ed40cb8763067a08e4033853b016a0bac2c08281007a246c4c980b6807f01540038aeb13ae00045788ae70cc201143148065099e08fc362859d0c7a172c26f81e106be075429880d301022bc45768a8b15ce001c02a8aeb0d8a000433089d7008a18f42e584cf03c2167426f835f0a620754069803f06c62964044817681cf059c42b8224815f065c11f8312813f078418385cb05d2049204bce57012a3864575855307fe1a1400b8527031a039a046c23f05a20952040c0030fbe1f5c0cb8543065215242a582eb04fe0b14040814f020d02260698aeb0cc22bb411f80550d8a128c4eb892915160b441c9821d032e06e43ee80850f3614140b988bf04fa13dc1e6816d02de242c53683d1100227240cc408580220f6201fc62900ca133c11f80550fb61f5c0cb81470a86055c12682d3014e00fa022caeb14ae148451a85d8800300040bd812115e22b9c26386330bba08ec0c9861280030484578859d15ce12f400080f306c608f41688254805b))) (q (q (ReplayFast.packedGroup 6 0x139c2a981c11d2900260048af08033067c055802901b90026004801100022ba45718877002d00260048ae30c8a007c00e4009801200045748ae310ee004400bc0790355002657880111c0a000457481491af6003c5718d0319de06c41cd807b0d560c5c70c86470f02046463f807309de140c637811b028611540cf8577019a18cc577859d00c2131c1448ed71dce00840088e0500022ba40a48d7b001e2b8c6818cef03620e6c03d86ab062e38643238781023231fc03984ef0a0631bc08d814306ae11540cf8577019a18cc57782891dae3b9c1a580091c0a192469c8062801307c42158009002605440f1813f0316198c2ed8e9508f6179400b400995de167403082891dae3b9c008800115d2003c00c802b15de131c2ce831b00022ba457188770f022bac2478361136e0914123806d09be13040f98043001219f40bb402b82a23a54081402181ee02ac0f88071085600ac74a85db0cc6062c0c881e3027e004c00ccaef098e167430681a905ca0edc12086b502fa05fc0ec401195e22b8c0008ae910ee008400c835915da123c22a8577084a01e42ca819f019a0044055846b045a166c57785d7082603d42ac402980022ba402880c7037d008601086450031008600c8aed0042007c57140218032007200fc00115d224d424585c706b2123c3c0887708aa109414e819f09d62bbc0c0831b006a00a200ec45115dd0066578801915da2bbc2ce84c7003a2b8c002caef063600045748aeb14ae123c14984550aee067c06685a1026215bc465815b014a0424002824a80332bc400c801d80022ba42128ae280332bbc00e8ed7003234e474a8ee7002b140c0008ae9001e340c63782db18fe38647028d7b035a01f429686ab0c8e04cc72c8aed15c633bc06183570076025434b8d51002a02c40ce809303e2176c0d3401d95da1674030848f0c52004c05e813908da04ec037401995da123c57784ed15e2005e31980010b3a131c1238ae308aa067c25080ab01d601c200ace0500fa01ec6a88ae70132140c06a400d92462a2c3708209016e070c01e800995de06143708038800b00f41ea838680032bc400083610912197c00280f30b3a2bba002c65f03660392001c0211d0500065778af10b3a00140008ae70156000c2638009151624a40d580db15c62b9c11f863315e212cc0cf866d0ae6097429c852f011e087a004caf10b3a2bb45738633002a0002002c00100062bc4577859d098e24d457382d10156001454581ab01b608fc0dd825d0a5d00160018af115de16742638aa3126a2bb418d8491005e0dfc5738af10a3e148c294852f05060502001cae700022b8c21282d1000618a411f8af115de1674032800512522a2c26d865d019221dc1b482c3003e002428e805f06ba0f242da826d04ee07341c5821702ea14bc0f0863b007a0ba4145803e80130b4411f8af10cba02ac2dc8091001a04ba002c00315da2b9c578865d047e038457740038006035c577400395de0a2476b800300aa000457184250292340c67781b106ae0db40fa8c7f0ce204f400e8c6f02a6084c49485e30c6a140c7738e95001200145788aef0b3a0052002ce050059000e0a480551a0633bc0d88ae306ae0db40fa8001084a31fc338813d003a31bc0a982131c32140c7738e95069638145738d510c8e02b42778aef1dae0a240018af100020074577859d1252178c31a80148007395c0018251002e098c050800500ae176c32481db1a720d0200acae700fe0b4457880ab0032005200ec01d01ae2bba00acaf108de123c06480150c8203cc0b8829b051a00dc018836901da02cc0ba401d9c0a2b9c02a800115c6109416881491a0633bc0d8835706da07d463f8671027a31bc0a9821315e22bbc2ce82891dae2bac2458e191cb22bb428188770f023b9c74a8647003a2bb400a8af0803b02b400e825109de19f406880ab0c6601c4293403f87d60402019c1c9021e026a014c11d005100be2ce806080032bbc0008ae700fe2bc4237859d05a202ac320806102e1007e0558032803b010c2bd401980fe11bc298401595ce0b4403f80ab0c82087a008c293049e1aea000cae30001001e4b98e6c8007395c3378aed02861a4c08580750696037a000c00101ae2bba000c00715d6275c576800115e2004c02a86c512522a2c6be8aef0b3a000c17488ed0c6e13840d5837b0a5e172c00884b715322a7c33084bd025613e426c82bb0fc21f6c112822104460adc37084fb118a019a008c14900aa01f4681807b0d56084c57782891dce381476b83571d2a00b401381ef19dd000e57880551a06001c5768001035a01f40098ae71cae35f474a8e0500063b9c69c852d0d5604cc6a884bb013200441a580a1035e176c324801d03de33ba008caef05123b5c72b8aed1cda00b40a584d1003e06ba001caeb13ae14d4149837301d10006577800715da0054000872100b5000602a8007002a227c0cf800115e216745758ae715da24a4545800300320ba433084df03061cf401f8a8b047e004200cc003022a03fc2db8aed022604a46a880551c320d5c72b8d7d02923a54681807d00f61aac1098019005e0a4c7738cef03a207bc0f284d1012a1a5c12886730c92050c2ed81ae805f00640a48d7d00aa340c576800700fa01ec35582130006045407f85b7022604a46a88ae706ae395c74a8e0519de) (ReplayFast.packedGroup 5 0x35445738c7f07c62bc42ce806106aa024c05c8005018100460048aed07c62bc4577859d0636004c008800115d2003c004800d15e22bb41ee83e315de16740308355058e34e476b8c6f1d2a340c6bd8ae319de0d5c0248ae7000b0014773401195da2bbc18d8af10b3a00241f18013001200040068aed07ba0b1c69c8ed71d2a2b8c0088ae71dce0052009caf1021a06f2008cae90b2a004410d40079cae0004574800f1a0633bc0d88ae306ae0db443b8781001a2bc47028d7b002e1094061836706b631bc328819f019600ec04c8095000d004638c8576801b00241f983f500022ba457188770f022b9c006800100320d9a006c00115d22b8c43b8021002e38140008ae9029235ec0078d0319de06c4571835706da01ec3558317004a00840048ee715de3b5c144801100420d2c57386291dce386470280011af62ba40078d0319de06c4571835706da01ec355864702920c5c0128e570012004c63f800d00e613bc12881431c3213bc57782891dae2bc426d8ae31cae17dc1f9860108aa030c0cf81db0c9207c421580291d2a176c331818b02c6078c08f8efb09ce020c21f843907ea19b4096817100461772008c3ed1d2a39b470c8d7b1a0633bc0d88ae306ae0db403d86ab0c8e2ba43c0811918fe00440618073026a050c005808303ba176c1be84e703f2007a014c06915e100961f08008804300241f08aec80130024573401d8856007200fc18b031e3bec08f81e2803b054433181cb03c5004663f8d031af601cc00e4009801200440008ae9002e21dc571400995e2002200ec0c300b10026000848b0c660024055833b02be09c428380bb042e2b8c574878110ee033c22a81b70d9500260048af080272ba43108118801b000457488770f0206da005c4ef1cda00ca004c00115d2003c68181ad00fa004470c8ee70012395c0a48e051af62b8c677835710ee0d1c22a85770a5a194401380c3033e1aac03b80c509de09440aa814315de3b5c144800d15de0a2476b801100022ba40078ae318de01f468181ad0a5a38140a48e1910ee0d1c677865100ee35ec3558357004e031427780091cae09440a180c302aa35447738d39004a0ffc0e981f10856004c57782891dae00045748455033e21dc54586331dce00747408e83133a265c27d80ab0016068407e8197031a163c3a18159060100360038e6d1cea074c0f8842b02a2078c09f818b0cc6000e00186b2800f2a2c0008ae9125229e457782890b3a3b5c2458e1915d63b9c72b8e05069619240f8842b02a2078c09f818b0cc6176c3598e951cea0ffc1b080070d0a003425080ef0989007635986630316058c0f1811f1df6)) (q (ReplayFast.packedGroup 3 0x2ba40078d03001a2b8c677838103ea21dc3c0800515e205247028d7b075218dc335852d084a0d9c77384e10c6a2bbc76b86ab18fe030c573807305120c5c02c804b018a04d470c814300062bc4577859d000a0024205840700c20e7c1d7806b0cd9000e72b800702aa39b40058e7503e2000c00e400580122bb41f18af115de1674030835500220004574848f07ca2b8c3c0887708aa033c14e819f15ce00141ac804b09d6006a002c00915da0f7474a8e59000235ec574800f1a06003463781ad00fa2bbc69c852d0d5638145718cef03de0d5c01380a30f02033c06181550162176c76b8149062e0aac05081dd0a06) (ReplayFast.packedGroup 0 0x5728ae10002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408041008001000004480001000000000000080008020000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408041008001000004480001000000000000080008020000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408041008001000004480001000000000000080008020000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 77, 87, 103, 156, 175, 178, 182, 204, 219, 228, 234, 243, 250] 0x408041008001000004480001000000000000080008020000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
