import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x148689510)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da394668ad)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x148860)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f87d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca334628c3)) (.fork (leaf 0x102169) (leaf 0x11b806))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1d239c63867)) (.fork (leaf 0x1822844f821) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 43 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14d693524)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x168eca592)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14a8e4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14b68f28a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394718c5)) (.fork (leaf 0x17e2844f89b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1656c3298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x5a034))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c63857)) (.fork (leaf 0x20220438861) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x150e9a28c)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21642a849) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c71867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14f86e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15eeb6294)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15687c)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1422644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14968b514)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc6b877))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10d1e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c8e8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10a16d) (leaf 0x120890))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345686d)) (.fork (leaf 0x1722a453889) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1141a1) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xca18c22825) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 43 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba3544a855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c631461883)) (.fork (leaf 0xe21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14e8ec)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a224446889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4294)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c691520)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14d8ea)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f851) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x15a6ad292)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 48 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152e9e28e)) (leaf 0x16e2d459893)) (.fork (leaf 0xf61742d853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227c4c821) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x160eba296)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2d81f) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148e8a512)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2b5)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1181d9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1942682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3945686d)) (.fork (leaf 0x15229c52889) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x155ea4290)) (leaf 0x1762d459833)) (.fork (leaf 0x1b617c2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043f861) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 43 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1468dc)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x18e31461883)) (.fork (leaf 0xd219c32829) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1696cb594)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f636c698cb)) (.fork (leaf 0x14224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2b452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x181efc2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14be9051e)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea394718c5)) (.fork (leaf 0x14227c4b81f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x165ec4298)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c4b857)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17aeee2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 44 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1478de)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1822844f899) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16f6d729e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xe61ac33863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14b8e6)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x109145) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622a452889) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x1762dc59893)) (.fork (leaf 0xb614c2581b) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043c861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1662ac51883) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1ca19431825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14fe9828c)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642a849) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16c6d129c)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc5582b) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5294)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21742681d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1857032aa)) (leaf 0x17a2d45683d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ce92522)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1686c9590)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e859) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xae15429843) (leaf 0x114a27)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e31c61847)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17e6f52a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x102175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153ea028e)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a432829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1508f0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16626c49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc217c2b81f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e29c4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x148e8a288)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1626bd296)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2d857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3946686d)) (.fork (leaf 0x1131a7) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1488e0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x104169) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x173ee02a0)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14685c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b23544a855)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1696cb29a)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15ceb2294)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19422825) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 49 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14be9028a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4d81f) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10815f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae31c4b857)) (.fork (leaf 0x20220430841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee39c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc558a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14785e)) (leaf 0x1622b448831)) (.fork (leaf 0xf21642a819) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10c17b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21e434867) (leaf 0x11a804))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14f8ee)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15eeb656a)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ba1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 49 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x149e8c288)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1646c1580)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x87))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043e841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c629c51883) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14f69752c)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16bed029c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15deb4566)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1111a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14ce9228a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1686c929a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f821) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104139) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5582f) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15369f28e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a432849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x150870)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x160eba572)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc217c2b84f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14968b288)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x14c868)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3746d8d3)) (.fork (leaf 0x11218d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120810))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1566a5290)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x85))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1121a1) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14ee9628c)) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14e86c)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x16224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da374668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15d6b3564)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646b859)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x15587a)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14c69128a)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8bd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x165ec4586)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842f859) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x159eac556)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x153876)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5588f) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15269d28e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f899) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16fed829e)) (leaf 0x1171b9)) (.fork (leaf 0xd619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2b45582d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1606b9296)) (leaf 0x1722dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c23646a859)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x10c145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0x12781e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 46 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14585a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239471865)) (.fork (leaf 0x14227c4d897) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x164ec2582)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xea1b434865) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15069928c)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642a819) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c631c61883)) (.fork (leaf 0xf21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x16ced229c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15e6b5568)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2fc578ab) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d69328a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239452865)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x168eca29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14a864)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235c6a899)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1546a128e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c63857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c48821) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x10813f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x161ebc296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c62b436998b213bc27b80730a46084a190c33306410d8e2cc859b10090d8611188470eae1d421aec84706af2f745e343558ef220121a5c34b12450d4e20c841504250d4620b85e908110d3e0048c2517222ff461d434d97aa2fcc196434b914e0cde4528326866b273468889d0865b2f3468f8bc886572c0c5828204864f27744eb821c864b12942e34321865e07da18fc779160a1d4218ec80f19ea202218dc1170232084a18cc9fb13fe0812122cc53049232541224317989a11bc18ac07d01d90c4e626846f010603b2188c3ad075607da187d1012221095e12b8f44860f095c7a142f784ae3d0217ac2571e7d08d611a8e5885e708d472b42f1846a3952177c2351ca50bb611a8e50847308e472542e584723922170c2391c8d0b7611c8e4485ab08e47214243848638b2169c2431c550b461218e28859f090c71342cd84863892164c2611b990b1e1308dca858b09846e442c184c2371a15fc24f1b55096612c8d9a857b09646cc425b84b63632135c25b1b15092e6be826b049635ba15ac26b1ad50ace62589628557311c3b4429598961b8a143cc470d0905466228150850b2ae468b8abc8507283c56f8ab68503203c66e880c84ff1c1c61588de84fb0ecc0fb42738e761cf4632425d84421b1c50286c084af3ce40008f3a84a708845018a1b18ae093603e8078812f1b8404b8c52848738841118e22847338fc720816d8efe05b462942379c5e324471842359c9a089c72740f981f237da005c00b1c0e37dc11b800b04be098470382351b7a37346ef800b1c12379c6f842379ba2322c6e942359bee36cc63f8db4801709cc11c82611b9e097c6e0825d1b6209646d08257046e090c1268253046a002c887910d1a61002e0058d3e846b08d46a6425384a6355a126c24d1ac9090e1218d74846f08dc6c2425784ae364a11cc26104be093c12c825b1bc637946e98dcd1b7a36fc6da8dad1b36363413e824b047235b46b78d691aba04fc6ad427d9afa1c5c6bc42739bce37d2135c26b1ab2087c6ad426b84723572130cdc3044a371212fc24f04ba36ba127c25f04c2093c12582391afe36046bc8d6d1ade35a46ae813d1ab5098612d8d8e84bf09646ce425d84ba096c12b8d9084bb09646cf425b9b0e000c6c442599b2a08846cb4257846e093c6c14237848608dc6b94243849a090c6b1424d84a609346aa425384a6095c886910b1a5d095e0058d3c84a708d46a5424f846e092c6b84237848608dc6b04243849a090c6a9424d849a093c88591091a59093e0058d3a849b08d46a4424b846e08e46af4237848608dc6a842438486092c88491071a55092e0058d38848708d46a34239846e353c11c8243220a440c6934243801634d211cc2351a8508de11b8239220e44146944239801634da11bcd45046b31246a0400b988a34ca004c00919aa002a119c00919a6002a118c00919a2002a117c009199e002a114c009198a002a003c009195e002a002c00518ea001a113c00518e6001a112c00518e2001a001c00518de001a000c00118da000a111c00118d6000a110c00118d2000a10fc00118ce000a10ecc4b188e3182109cc49188a317a102cc47189631720fbcc451892316a0facc370015079e61a800a83cb30cc00541e3973e002a0f0caf10015077e4bb800683bb25d400341db92da001a0ecc96b000d075e4b4800683ab24d400141c79266000a0e2c9310005070e4978002838324b400141bf9252000a0dec927000506ee48f800a8367247400541b18f2e001a0d7c793000d06a63c7800683331e3400341878f16001a0c2c789000d060e3c3800683031e14003417f8dea001a0bec6f3000d05ee378800682f31bbc00341778dd6001a0bac6e9000d05ce35f800282e31aec001416f8d66000a0afc6af000d056e356800682b31aac00341558d52001a0a9c6a5000d053e350800682931a7c00341458ce2000a09fc66f000504f633680028277001c33580048273001c3348004826f001c3338004826b001c33280048267001c33180048243001c3308004822b000c32f80008227000c32e80008223000c32d8000821f000c32c80008217000c32b80008213000c32a8000820f0024329800a81ff0024327800a81f70024326800a81d30024325800a81cf0024324800a81cb0024323800a81c70024322800a81c30024321800a81bb0024320800a81b718dc00440d98c6a0022068c6050011033e3018008818716bc00440ad893e0022055c499001102a61908004814f0c7c00240a5863a0012051c31b0009028618c8004813f0c5c002409d862a001204dc31300090266187800481130b4c0004085859a000203fc187000901de0c2800480eb060c002407383020012038c17f000901be0be800480db05ec002406b82f20012034c1770009019e0ba800480cb04ec000406382720002030c1350001017e099800080bb02ac002405b8152001202cc0a70009015e052800480ab02840024053813e0012024c09b0009011e04c8004807301cc000403580e20002015c069000900a60338004804f018c002402580c20012011c05d000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8a457b44ef89de3162329c22302810f6e1ed8c5687bf0f7c62b43e187c2315a1f2c3e518ad128611484a087c70f8c62b4651844201e2075c0eb189903d607a8c4c81db03b462640ef81de3132079c0f3189900b610f802c8647001419144f789ee3162276c4ed18b1193e2798c5889e313c462c44f589ea3162326c2230ea109061208c528597001c1654247848e314a325cb2718b119265948c588c8f2cac62c4645846630e2321c009187518fe4328c508c2b2c8462c452f84421b02168c0090c7d0b16294852f18c5096e6298897074902de16880b71c2a385c7068e0b1bce313408f8df71bf637ac12d8dd10e12374a05bc2c51bee18546268de71bd6096c6e880b71ba51906153828883f7235467e88d883f3102c1a98417082607e40fd8c6284c30ce419f81f6819717f40b58260818f032c06381f68c7b2adc68a8abc8b7315942b18c2f197a16e231dce8f10363a421c1c38318b118de573897f13a112be25781f68c6b002430d863e8c63313405a811d01dd18ae2b28cbd0ac5164e2c98d7a858b0b146ff43c7878e4352311c3c721a518561628e008ad715ac6d345558aaa36da306c193033609f2304cc5712962b54517460798a21b24302cc51113221a22c8c5a30b22318a301cee1113a3b8a2fdc5750b36128c2b245f3937a00fc62645e98d362e3c40245e393160cec55c45e1904a082410e80050425174e78f89051e3917367778ef11dc23b8c76a8cab1d9917267d489df1f5517164438c528b8731340768c8301d5170648188d28b7f1c1c46945b993162ada2dac30b0a3516c60b488fd18a516be5eb8bd518c916b61d68c6517aa2f2a2d5c565197215722d2c5fd047d13ae2d0818f0ad10ef610d821903ed0b1e36f8726841715bc10581ca857f1df440242618b4e13aa12fc21f0cf1093e6288bdb0eb62192121cc530eea225c4454239877a314a11bca051402081211ac4170826318a07ccabb1a322ada005c2370b4a08d411c82591c7a090c16382bf0016093c12f82611c3a382c70f8dd11bce03e46e88e0b1b46034c62640f99b5636fc07c8dd31c1a1c3c6da40f99b9a36ec6e58de11be203e470142bf857e376c6f38dee858f379c1638df11c0a002c70f45a5833a399a11bce7b1cf2169411b8e6a8b4b096471c82e505e60b4e0ce8e6484b30b4c2d282c51c0a09641638df28b4b386c1628dff1bee38647068c8d1c150b1612c8de71bdd096e1258dd684b3092c15f8ddc84970b142d285ab04b2096c2c9824a8b5715ac6d445a58aaa36e22c9cd770d3a35e22c7cf2b000e3cb22c4cf65000a3d9a2c3cf7313163dd22c0d03315de40d22bcc57918b242a45c190a68af3429c2bb90a8878f0f1c86884e5219d0f1e1e38c588adb43c411990f2859343e400490fa858f0afc6f082c90aaa097c6de42bf858e15b42b582be8adb15546dd456b9b4631446d280831899067672d819d1cb9156e7ac830d1ead08fe11f8c528aaf0df41028987156d15566d980971b69154e629877d11fa0dfa2a8cbdb10762f322a7c30506720b5a2a5cad315a231922a1c899112e0c9a2a0c86b18a114fe0b68097110208fa296d0870a5a42220afc8090306057c10e45338732229c1c7450f945a315a285c86318a1060e402818310110e6645588af064d0e561cc83950425140e4848777100913f60468212875f2f1468d8bcc84fb0ebc13e42498492314a27dc70712061c9a275c30b0a2106060c08199100d13965f78c5089c7239c626803d01dd13860b4823e89bb31642ba84ad09dd134e2918525042507860f081bb03ea3192261c0b9017a07da260c4c3098207da268c56f0af6318a267c72b02ee1c9a266c06b00fe145a265ca2f18ad131e2e884ab0b8d12ce5918c5889632afc6758ac0893f052c1c343418682158a24ecc590a4a052c279449b8aca32ec2af44998606148c24bc51b1926145224acad915ca3192249cc2b14321c2c55b437d94320df2248c983040900be0178c4c891f285c4c18ab8878f433c86883c717be315a23fc8ff109e236223ec5970ac511e674a8eaa88eb2b9c561446d8da62232233c79d11b9117e25a845b8b2e157221bca3718ad10ce25a84318b3215721dbcc5312121b6442983b6885f1ddc44343ad97ee0eb2216c55d199215821f3c59707cd109e85d822f2179107e6138c3a883725fc55f44039ff2106c7fd440197ee30041c743fd9f9a3f821fdd0410452410a1f7d0db07dd0fe64a58c5887ef224462943f1985625fc55d43bf877e43921f7c3bf21c50f4e1e98c5687db2d745ad8c6486c31e6c3bc836087af2ff45f98c6485d70bac1eb43e9912e22421f3c4a30ab90f666138bfd120e30ea1ebc94f18b10ede1db8c5287ab20fc3a843d387c232c41f143d193b60e2a1e5c22f07950f3e843852721110f2e2b5851f0b1616c21e3d0cf0bb243421e2cb9b0ab90f0e4e98cdd13a10f064db8d1313690efe86f823121c10ef648483b68777215c42a8204876f30143be8886875728541d543ad980231921d5ca1304090e9662988911a0a22221cbcae715750e4e4028cf9100d0e3e4ec89db18c90e2e5fa8bff18c90e264ac89c8870f13cc65884f4870b272c68989c88707252c5ec8b228703145c65b851886ff314c4278c05110d0df650b820486f308c430443738946158a1b6c21d064e25544e840838106)) (q (ReplayFast.packedGroup 6 0x237a3dec2050f1a097a3ddc217042a1c6a3dccc530ce2199c3b886d3064d1ede2f785ff17891dd63ba8670874b1444202816d012e0e923dac09701221c9a3d9c30d14a210123d8c8e30f5f1e7446f47a7989a00dc09680ee8ea717443a947a38396323c0e847a198ae0b9c20a83e48f33025c07e87268863063c21847978b36165c4e4479589761e2a3c9c131025e318a3c8c7ad032e234a3c7c8d319f623623c6c7ab0f5208123c5c7ad0abd1e260c981f68f0f025c04a872683af121405a845882bf27244e681d702bd1e163d287a3040919fe33f825e8f0712a425381f68b5305ac2fe80cb13a2273418685a90a211e0662b86c717da315c4a586fc87d3314c3ba83e88eff0874193895713a51de662c86470c92251c3b0821c8ee72b1c56683ec8edf150c193876b8ec219aa3b4cafb15fa08123b3c9410cc512be2b984ae8ecb1b4c44c83f719ee199a3afc4e50ba22f2a300c5f50c022f120a0c20d02811d765af8b6104391d5e25d84a3096a3164124cbdb178d091e6298247190209223a9c4e5178d12be2af8c9f0acd0ade25684ae85470a8c15b8c6285b70b6c16b4751806202fc0c6802c8e9f0b7c16b474d91ea238446c474b83d607bc1a9473d851e0a6c46c416582ca194a25ec4bf097a07da39dc1eb03de084a066c0cd090a1162396c5d10b8d1c8e4d589b109651766152828f03160a22272c4e50bb23162390c6ff0a5d1c762398ad518ad1c6e1a1834503ed1c5e57f8b0104091c4e57f871192b2198a387d0072012100c7f68fcf1fb11bf662b8ac909951bee3ce88e311b51be63d5870d11a51bde62680f518f603ba37ac5fd02d21442379cc4d024e1bc604080f08ddf3f547f446ed9f5e3f12375cf851f310b867c28f9e85830b0417046e59dce3bf2317cee71e050c461888ed08c473aec768458f9d763b5a176c2ed1d5516267378e86833b067474045879cde3a022bcc5790b1e3ba22bcc3110b123b4a188c3110b0e3af2188c2ed0af23ab2176c2d505da3a5a16ac19d05aa3a0a126c22100260c44126419d859a06747384079844202e403e820f00f1178641082010bc117763d589030e06234a1eac7a915fa088c3bc875b07a916065ce89648adb30443b5456b98221b92161cc3111e1055e1618156856b18bc2ee424b849637ec15a856d1c250b3612582cd0ad637f21e3c581078d109e21386228dd3160431146e7a10a425a371d083212d1b8684290948dab420c84a46cba0ba41ca362d05d20e11b0680f83068d7f3fd480646bd9fee402a35dcff520151ae67e68fe28d6f3e947dd46b59f4e3eea359cfa71f791ac617a8f9084af3c2412b46af9e16095a356cedf1de51aae76e8ef28d533b7c77a46a79d663b1a005c00b1d451a960058ea084971a941258dd88d4b37546f642c9a1d20b22179d0e705910b9687490ec85a7439c87640b7816e3a2a15ec0b71d11002e05b800b1d19096615e8e72816f1a9416982f305ca02dc12c8e3a8d4b0af473b46a3857a39d2164d0eb05910efe86e83be878f43341e34623a1960f1a2e9d0c90c45164e8638622884f42942134581a146109a2add09f0ab5155684d8554860f40c418342f7a05e0bda1fdd02d07f6160481d43fb87f6412217acf5505e90bc67a982f085df3d4417742e19e9a0b8212bcf1b04ad0b7678c82dc859f3c5c16742c19e260b022c7cecf0b133ae42c3cea90af33a4c176ce7f05ab067473642cd9c220ad20cec56d033a0bb416a8e331c1e0b320cec19d1cbd15b66fc856b9baa37a2135cd6904d50c3e6b3826a85930c3c164856d21ed0b2616490fe861f0c3c2b5856d21e915ae16490fc884f109c85c8579215d109e21390c28ab7156c85b85792159156e21390c08aab155485a85792155155621390be860f0c1c2c0903e860f0fec82642f785ee160481e42f787f6412a17ac2f505ee156c7b142f78b123dc217ac5871efd0bc617882f50ab63d8217ac5891edd0bc62c38f7c85df0bbc178855b1ebd0bc62c48f6c85df161c7bd42e185c20bbc2ad8f5c85df16247b542e18b0e3de212bc25705c2174c79442e18b1e3cda16ec30705ba174c79342dd8b1e3cd2167c2f7059e174c79242cf8b1e3cca160c2f50582174c79142c18b1e3cc215ec2bd05e202dc71b82e0857b067473142b5856a0bbc16e82cf1c690ad60ce8e6084d70b042aa856b057a09ac15a85928d431d9c628469fa162166c859434b96021d6c423864c800f001c470834a8283088c0d08165028116fe48185be8b6b17bc2da454f8002153a347c2230952051c0a0468d985616fa342c0cd041a0a9c31281ab0511127e62c8525093d1a0e110807d074201e220fc223033e059c0a040098012107a1ecc00907b11a065ed8aff178d0c7e111831e8cf7102c65b840c84bb1c2c420825c8cf3015c02384088cef012402d84088ceb103c63e840889e72ae46748ac0814f31444368cdf10d5027e62c809f014e13ca339c91100122e645768c3a870f0e1c62c4361960a0d82338c88f18a519be4458c528cdb21a4628466b90ce3142334c86d18a1199e4468c528ccb222462943dd87ba315a331c001126d19861178ba08cbf2c9462c465d8462307231cc00512f508ce119863881e303c4626465b946a315a32cca3118ad0d3e572834e85af000416b4295812e0a5232bca3318ad195600186b08453) (q (ReplayFast.packedGroup 6 0x269632f8cef0c8d268e4278c0517a1268601e81c89057194c49e816d0b62141c415499b82ba194c039851493332f6c5e8428385062b7c4cac9890aad264e57f898293232ce4596498393061d9a4c7c84311c607ea4c6c203040e08d2453cc59040a1c5c453497b852e08d24bcc8fd0df100960148025039925de47e86fa91cf3134473803701dd25d60a681cc92e7238c47381ca92e305740c9865289f3052c29284f8829b05343508c5892df17247d941dd937e05540ee821c80ab03b402a80ee92db0e6c0608481115108067478e9104020824109496b891a25a604a840480df072403781ca8e5f1cac670872e92cf1e4c4b1870712cb1a6c39549638236047463142db873a0c2416d495f8152084a4aac9030f61254e0498682929f18a430f8bc6915706540e442cd84960b344558df6929b1c0c3d286970cfd22465ca835511220e12486cc5707b633041ee483195ce1c1c55b482f844e08723fcc7170ecd1b0617589110cc51a7e34f87f8878f1a7c1e346b1905e1b022aac69f0aa90fee41783fa8d4720c435142c18a420b02177c52105dd0bc629082f08623148435842bd90620af212cc83104b102de41880b684d720c41358310833b09ac418819c8af309ac41885791df90bb6418826b05d90b56418826b05a90b36418826b0599092e418826b04951a9e00586a68dd31a7c37444278d3e109a2adc69f0ab51b2e48686ca8d8b243436242f7905e0bda183c82f20420c1a4a4c90d20b117e6486905a88bb313405a845d01e10bae4a682eb18ad0ae62fc859509120ae430c82d0928b313408c803701e924f60b4865283471c0450c8ab6804f072401381ce833f067c0d181f69277315c102892f127e132a0d5c1ab035a07da49bc5631942159a49ac5cd1d6a3afa456c8b1115a0872499c28f032e0722079c0f318ee03c2498c95b10b1195e32c8d090cad24be5048a0b040902860508212925b315c1cd835307a524ae34d8b951391020e0418c509253213c6038bc4924f213c629492598a630143be86709247315c23183d290f3315c7e8840310f1248662985fd02d6090248fc903101d247684388c32111246e2be81971233157c6668560922f261448acac91571244e2be818f0ac523ee1df859307de23ea332c66519fe1712488c97d13020812487c8990da619ba352c48107361012005c8310d4a002c73e81f280170af4005490da09e12ec82848319c5e20c47178e31029920c662c86a11c6109ae1358c4c8a4314844188c56905f20bc62648fba1de0b2247cc7010db214ba023c049008e03c247bc1970b2e15a2478c7050d2a19fa476cc4d017a0a3c01880ec91d718ec73548e98616232e2cb851082e70654450417182e605c43934045808a00bc01648c396ea2dcc10e487598a2314c44c88c310e923266288c5311321814461c1750ccd11ae235847118c52306567846309e522fe43587a1042522ee4e78183064d22de04b86df081122d65778ae3081d22ce382869504bd22be18184150ce922ae706811f1c15077e62c8947137e077c30a48a988c61162453c941096522961858481081d228e380870504091f7e3ef8c52809f013c450c0310059227e626846b026203c209fc13f027a1c9a44dcc070bfe103a3f1cc530da61f8a44ac5990ad11dae62888970ed519b662888970ec215022bbcb830aee31620d4c63f035219b2448c95b040906160c288069023134c1c04087810e204239bc7370e6a3192447c197111b15d42af488b913a0b2a444c0630e351ff619387fd0439204e03b82128503204c3b88280910f0c9c10e8947137d220e6298c0503c922062cd89cc8be317c42e3408f811e01e20bdc17b02ea1ca243ec1610a4a0e021bcc51f0baa0de243dc5d7046521e67ec88779fda400a43acc510cd633b4336446d98a60c9c2a1846c8497379c125430f81021cea135c30f007e09aa439cf891f3921c636c820490df062c433486da10e2dd4844486b98ae020420c83d283e73a3c0f98e9090d33fe42158ffa90cf084c39d80370f45219628a8cb50a31218e834907c90c33a3c4128e9090b73adc75f425b84b6314a406cc530ee219c40d7880c82ff10dc0bf84ca84b71dc412d4859927e198a428c20d041e07da41ecb170c7d20de4e68d0f139d20ce34889cc90433a3c4108e9090633d1c1758f48905f408c38e90248a433d1c4a68f488a3f148428f482d9dc222b4771428d85260a34631482b8b8a20a604b8404902f225440b47758a861ee20f2cc53112e1dd20ddc1bb03ca3192411c0370425207e096872a903b38347058127025a084a40dc64d040920661848496902f226c63248159fe2401a408c07b0ca1202e2cb8566900701443a8414982a605243944801864e08744aa89d28ffb251c4dd47fba0fe42423fcc6e90ab60efc2c982d307de0bca28fc51f18c51fde44c821c8fe30abc63147ef9d7e3b523f6c9b91a1226ea3f3c6c70a5d1f1e2cc87c68fc7226433347e18d9228e23efc8990dae199a3ebcaeb0dbe1a6c39347d58646084a3e9c67d04bd1f466298771112e19c23e7c1b1030e19c20aac9b702aa26fa3e6c1970f9715d424d47c98db614ba3e3c1a50ab913965f884e518ad1f1662c875d0ef116a619a85a88ecb1d94629460998ae2fb4304446791c6119a3e1c99d132e191a3e0c0bb017e07da3dfc8e30f0a) (ReplayFast.packedGroup 6 0x1e22372c6e5058101e604983a100f12d1e2068c81081d2d1677082511dc527de12a8eb51dc63afc4fb4b3f854e065c14780b30c3e0a2259dca3508192cd62bb8560849b12ac30e824c859b0b34598cdd10e12374a597cec11daa29fa596c9311f412cae48883c2965307dc593c09308092c963d382129647315c56484368f3f26143cf4b0b8afa158225ec4bd083d29ee0458b0a915700c4455482f884a29ec4174b2198b2084c17383689637313408c8aa892d317f44b449af935e0d4c58d821292d70c2c2fe896a963b1064045867a9637134c1914b17908607ea588c09515e92c3e1678eeb1e012c2e215867a95fb0e740fb4af7873e2bca57ac4051982101a579c353115e102c0458212835318140d44af1828e13ba2fcc1690d1d0b3e2fc82ce858317e416042dd8bf20b72357c5f90d5d095e2fc825695cb0c2c1e14ad798ae2f742654ad587361014204848304692b4e0608a3685c7315c109835305c60f8a568c4e1041a314a565cc5903ee051c562482f905e084a562cc590f06134c1c348ad810614bc4248c509103165c4404247958a22b444b8246958b08744568899048d2afe1ce82fb05ad2ae60348067039d0c3e1f283e105c60c3a55acae702bd2ace01b820913292ac62e78232955f314c484877d0da61992554cc4d006e1bda552c77706950e8e1d18a0718ad2a863d485be953f128c54dc5750ac52a660b5851c952b1a5c4bf8ae7146d014e207805308092a4e2f785ff17990d5e5018356952330ac5078bc4951b00f4499485b9dde1734301885a95132f6c62845358a6a14dc1094a858afa065c2af4a239312288a541cc5311fa212c102877707ed20b64168c5083071a6c481818293d73ea44f58faa94ff3bb475a862294fb15f43c549ab8a6e26aa3ebc9090fad12c6564897f0961202e41a88fd12ee33ac233445f9016326c22f4a6d863e29b432649559856210c4aa4a7991861a824d5c535135529de465859714eb01b428d4a738b2e1472538c6db0e4d29be14d863e94db05b44654a6b9856268a534c16b13c127be61589ee88372b7c20d4a67908e21241024a65946a2f12531c095090a10122fccf0f05363c3205bc5f9016e298474240b7816e3a72530ce8f1d22329473e4a5d9f823efc1d18a0718ad296e38b881a8e731ce439f821c813713942d98bcc8133026404d83e294b302a405183e2862b31340fb87c106290bf617e82d694af26143e9480b896a202a027c19b009d2946626846f007a170a006c0af0019211662c865f1a161922381c84518a107c637f8703040907b60f881ed18c5292631281a50511290673585891d323a6c0f98e7d0b0d28e66058642835306a410e4a378e120df455b4a338d3628ca51ac3a31406315a519c909057d28c65078ae3156d284e5778ae306a619ea356cbe50cb91aa635686a91dc23b8c76c8ecd19563b2a4b8cc5917b612ca3b7c3a3073618f2365cac914062b0a362cbc71a0a2f3a290c76f18a10c1e183852085df0c1c36242cf859e0bba15ec2bd1d3917e605b8e9e8a4317e436543fb8bf241ba17ac3fb1ffe4062178c2f10a420bd47c9494985e23e3a498c2f11f190fee1fd894885ef407417b429b853631323aec1330eb91fe608987f8860b09840fb82b70609243e421868091e3050c4b8479f8f3e23c2058c90f18a5013e058804e8f672e6c25185668e9f25f449847138bfe1eca2edca130e2512be42086c70e41129e4218c50865f129c184874e849b0cc4257400d801a09320c6c4e50bb50136026818c85b70cbc25b82da872b27941ca89eb105d264e50b8992895b12b41ce82df0a9d195e32b8c5682e702f40b946cf90721b0c367852e8d9b210436686c30e41162635185888de31bc462648a587362292332c66518a528be5ee8bca945b301c5e54a2b896e12e40fb4a2990862f1a513d01b05ed1d763ae8c5880a301440164a2591fa057a511c69902bd1d763ae87610cbd19165f58644901f05640a7880e944308442f8412b98a204ac31f4487890e1162358c6b10d890636058818d11410bb616a82ed08f207cc73e4a1fa006252480b83fa909b2dac84445e39592178a425c84d1096081250ec01f003a20746264a1b9f5232fc7d54a0d873e315a248c9850921282e5738a098d362732337cae70e4d142e3338cf30cdd13962728c50832b06440ca81f681e703cc626412b99fe142a092c51f024a04ac26940a5814a084a500cc531d96180c4fbced51dd514662cc8517196e271a166cc4d1bce0b3204ec511013a14624faca0d142208124f9ca110dba14ba081cc4d0166040c37b42c582360474162831a93df1c1c4f745cd9de217347658ed493e32b245018917091e0812263c39f0bea131a4f7ca0f15c618f2182c305073a1d3a48aca03122927b60fb84c30059138662985fd09c10316062865093d33b844568ee2932b0a3c0e54207932a2ada101c203040e318a328c0910ca102be05780b103ed279e2fc906c93c723945be864493c3166428849c78b3214624e2c70d0e1608124e1cc5705ce26c24d3c70d134d1a8662c86a10c292706186867492bb261c331895912ba19d24dac40b196610224d9c987106126c662b83e518f60f7a4d7c2e70425269e0878109134d26b647f85c4934b269462c4083810631324d0c57d134126ae46180030425269e471878511a9)))) (q (q (ReplayFast.packedGroup 6 0x29cc26a823117b6314209fc8e913361bd40b681670b62017c62988310746286450b837d0f1a1e7c4598695007e247c0e8820906a622d445b813e8507251c350424584120742118ca730ca62d8c0fac14d108907862cb830b15f22f045d988e90a362adc02f8aef105507261cf8a648333314c5018bb518ae19941a988b682bf0d4c62b4127883a084a042cb67010902f62fe8a68810b1c2413c827b018202cc61580bd15ce036c0938a19142e07244bf83f103ea042c11188551602130c184815f03ea088c26183090e1209e413d80c11856215406d80bd024e2b9c1f88a1714321f1c2cc85650aee0914481869b1602088c26180850746280c62b847307ba139454983e3083202cc573897f099e3144580875b12e219244cb89ab066a20620afc9030f52029434d8b59099e22440af859b17322e3c2b281e10aee2f4c1188a930a2205b448f8a5b101e06643fe424596022154085808318a2093c5ed875b117a2a4c52d864902da2d0c4f04231960226a462882078eb625c20fac709018202cc615802901b6049c57383f11432285c5078a9503ea2b1c566897f15ce240c3de899f141616a45cc8b8f0ffe314c628884f102e2d6433888e1075907d61028ae707e22b1c566897f12060fac05284fb0f7a133c52b899f14460f0c19a8b99171e0c346288bdb10862d6447081e10e8a1d243a385810ad60acc14a81d903b607d467083ad10fe17a20fac8170cb90726384827904f603040598c2b024e280c62b8a1915ce16ac16d8b9b0b32130c111890307d61a6c5a581c8824f2b9c384863c817b30ac05c80bd0f0602cc0608ae704f609e4384812712fe15d42b28b9b0b32240c3d4869b0393133c0af40f98bde1cb206dc0b9017a31643c180b3018209ec13c870901b61c2413c827b018202cc05c80bd0f06088c07c857481b730ac0e4812715ce25fc2fd85750aca166448187a901b5072613083e682131a243e940f981f2126c084418d8c5e0b3a097cae70961049e3c1827b04f21c242ba810995ce15942af8b9b0b32262c41889030d3628641be84cf07d6288a056c03d015903e646288cf093615942af8b9b0b32262c57380db8d3601a206bcbdb1451034e6158927152502b60a380898b0a0722014c0c104f609e45b380ad0052233c3d587a90aba262c1be883080d72f2c6918a64805302b45b380b3120600a406b80d3018209d4136827b04f21c24573869b014a1c9c3cc8127025a036c0858111022a088c2618c2b07760c2403587d710e2207a035c30918a609142fe853f047e01ac0b58213100a2e541e2851b1316022407c8a5881b7030457380ad16ce09ec13c80db021230ac51b898b0ab9036e48180c115ce1c2434d8799005209d41368c2b040e0e8c14180c10e1202cc573827904f62d9c0568c2b040e0e8c01489030d361e643eb80db061610341b5855c81b703045a587090166240c0528131025e1d043a18ae70d36133c39380ad16ce00a406b80d3017a02e413a827b04f230ac427827f146e081c07c8abb03ea22cc1d183e307a60f8417584e509c224341e280db0aca02145e08577098612cc0a684bc81b72d9c06080bd17322e3c1e285650b56319404280db068e08c41a482b5031924364cf8a0a89c32d2c459869b15ce057c5cc8b8f0aca3194118899f1656134418685f7116d0a0e1418c5309c217f41f984c290e3262c2ae481f98562b9c41880f907460f4c1f0840918b217fc38b809a87e70c2420440ad8166240c0608709173616642cb8ae70d361c9c26780ad0bfa314c36c83eb07e62892056c90315ce1c2413a826d015a233c3d587a912fe28da056c69b06c605b405643f38a062d2a1f5cc2b0f561ea42ab40ad973616642cb8ae70d361c9c267879914462ad411f898701590296573896480ff02a403f82128057016c01580a481ab122c1684029805231443848954815b140c43840678db22d2a014c0290bfe17bc4938c2b00ce00a41f580ad18a1019e5b08c5080532d9c38480c1017202cc06a827904ca09ec1368275017a00a462c8c2b121a016c03383f30612130c573822309c207fc54a88ff103e084a033c05b00ce2d94109890315ce2d7a033cae7185618f450c8a1700ce16642cb8b9b12061e3434d897f00d1019e02d851d12062d7c033821296cf12e425b84c296cb01dc03981d080d3133c55a406780d2019c0e84b5f825a1a6c3954967922a262c22d490d882a109462b8bd9140615464a58b2283ff05740a186528053016c3c187a3005207fc20a8c57185624544c5888e83ff084c2ba806e815b315c20a805b01ae034c13a826504f217fc2f785fd124e314c61585510bde30ac2fe8c53124e17dc2ff8c57082a105c06a80b304ca09e43848ae7015a2b9c2fe8c5311fe17dc62b8415082e016c06b80d501a609d413282790f462d7c014890d0426175c0ff8966815b31645ed8b01015a2f2c084837c815b016c05687170d2e1cbc096812f16ca084a2a8c09b0aa20f745af8c5896cb13440374b61940628ba5afc0d50f460b7c01484c3042601a434749278bfa249a50dca1b1f292d7686b85ff21b1173676d85cc96b31e3448188de913b174427287531a4a2f2a12ac89d04aa314a0b2c14702c92d5e75287031d4d24d66298ecd1db224d25aac02904252d3e4f3907e9697261c4c4820487bf0d4c1ef47898336) (ReplayFast.packedGroup 6 0x174c15a41af835e0872493c3f719ca1f4248fca01059d243670687391c151fde147818b0fed23ee0f0858691e33e843ffcfb705791d0670687931c151bae135900308571d0484840f98b6203e44f586eb13d21b92210c42b08421ffa304c39f046a102a07ac0f501de1bdc0418608900b1c2c4e2878d15491abe57c8a6a8cb70c3424b464f95922c8c66f865a8ba73b34629864f100a29fa188c5d31d1d0c3e84389ab2111005662b846f061d0036009801500190bc635782f084af095c17842e58d5e0c42169c257062105760ae82e48497057416940d381a6092a477c0d31fbd0af60698fdc81d70af407540b7816e03aa16ecf0705b9036e74d80da8c8302cc32046a792fe1a9a3fdc7fb18ad0ff61fe8c56869327ec1a448eb84222cfa1fccc4d006e04b407a43c18afa15dc2ba83f90781231638389548ebb04dc3ae46c18226045436047f9821e1fe244ac4a3031e15d444a4877853623ba40ec4bb160d14fe502853e8fa70b6455f439d93022532197c4b911e10aae1ce832e82a30534155407f829a054202ec05d00fd19262fc864912790b0643b82c08a7b23841c7453b8a7614f418d477b899e0c9a276c4ed18b11906147864085f31dec17c468b8d161f4a3a2ce0d1c161d1440e42f998a61b7c4d642d785f20b5a118c2310581224641a88de911723f441a88d2831b3bac0c647478e8e2cba23cc6d508f121fe0ef858e90ef3ad4118423f84de09dc11f487190ee0bda434cb1b06a507360e78c770399218652080da81f33ed407c482f98a21d8430a81b10cd519060ca864083230a3c0c880ac8e8f1d1c77540d181b20344631482b812e19ea40fc28f0316126624c8866901f0c0c1094809864e282a402c1df000a27dc10045939c1a382c2c9881c8c93053432444f198b213dc64784f08fff080c10947fb8d922a0432b44cb89ca174426547f7855a0a220b2c18902c91e0e040821284871d940f2821c82b33384121414f82b2053c4034749818619c23a3c6031d99194603e86508e8b001439c43479dc23b8c128c251068d193e7668eeb14fe1d144f443fb87f641fa145c28b051113b63278ccb09d91d1643081de8e8341fc17b89e68e5b25bc07c471f80623132388cf9d0b611bb614d81fa824f2d1c02981268d731c2413d88d28d4f2b9c45186ca8d4310842148c628d3f0e6c11a867a811300f404446898252049227fc50109fe149424946659e0a0b72329d0870a6a4222273c42b09cd18be74c80da8bd306442fc453384fa2ca21dcc3b90a65174e2f08e908b9f0ee4593453f8d8e14fa2d8cfb301f1164e11387388b032b244e282848af32b24279456b807e00f44db453f907223e2299c0910809143e0ef8ec089fb077c31144b387360d4c259413f8ba604fa273ca81105d13867d980f91fb112f61eb8bd08967103c20582ff09f90b3e78082ce8963077c7608ed48927103c029895e88f31fec1354473861a1012140c8fd05010ff64a58bd902fd0e6684380852111097e0f882050d2e097a020c39900810fc63458a5687df07c41f343eb840a0fa636d84ae87cf240c2e08d0111ad0996375826487c72f7451442559dc2095477143bf876211940eb42d59296143a0cece7d033a0b521a4c9430e210d1e12a8212866f2bb456e83ec85db21a41098ff9084a3fea16ac1df11d609b215acee11dd506be0a78159101106160d78184805f0234203402d805e00b2159c14712650a5636c83e88507273c66d89d284f3164c09f427592b20f0a136cb5716620bb2135cb5d0d3d099652e86ec8497297435c424794ba0ff2122cb3116ae09aa0cecb31033908c65988b570af1082659882d483c32cc412541df96ae11e20cccb570d4d002e5ab800b1d663b220aecb5d077d04fe5ae83ee81f329747e440eb96ae3ac206dcb571d5d034e52e8fca808314cc19b838e805b010401640c3912e1fda058cb5d084e23ea042c535044a230a02fc16d11d100a613c827b010a2d9c014898b08b500a66158b67010a036c01480c1017209d4136827b04ca09e4384849b0b2e16ac2ae826112ce315c0588a89124e17f42f785ff044615dc2cb80d317962bfc57c8a1906fa017c0b6865307021a542738c5311fe1e343b88a5718a21f8c46182830439017e111837d14320e8c62988ff0aee165c2e28671012e1b4c061822306fa286456780f902ce017c3c6879f0d2a1ef448f803f03a203ac04085e081f3088c2bb85970ca60e0434a84e70f1a1ef452b89a914f1030e55d871f0186088c0ae816700be284c3c6879f0f7a247c01f82448187194c1c0814d09ce01cc0ef8a130006091c62840b18e1209e413d80c1010a2d9c2cb8275017202cc4b38c570aba0984111849b0616036c132813f0e1209e413d80c1010a2d9c2cb82750172259c62b8a310aba098424d85770616036c1cf80f90b8e1394628884303c2030c118816904122ed4421816d02ba05a42d881990162000c3e242099346314a061c70904f209d406080db010a2d9c05c827b0b2e15741308a3112ce315c1cf85c718a2210c0f085cf09ca03e413680d50446126c2bb830b00520994474899b0a361bd40b685b1018608246298aef116a0e941a98235131a222a104cab709262b4c50b8bb503321e3434a8a570162005c4d58778827f04fc1858af904122be40b48c53109e3014544832c8413)) (q (ReplayFast.packedGroup 6 0x315c1a98b3106061e0c04c43c986062cc21ddc8430bfa30ac222898b0442024c5ae8a1715fe0da43b3434f98560d3c58183bb079228645ae43c98e0e30ac1a78b03077607ec14d8af918b22c1425d8345068610f42278c51131e31342ba83c9069e30ac5818b050d4d0f2662b886b113a1e8425383c90f5a0fba253cc4d028e052c4118314879313d41e481ce869f0d3c253884318a1129e50b8a7d18ae262c5918c5912b61b046158345089e1d4c2ba8c4d094e0f74578871a869f30ac1a78a1916ba0eee4218c50869f1c1c6158813077607ec4b08cfd069e31442278445185618043aa88e111ca30ac19d898b15ce2b0c1e18ac713b612f24b0cc2b10260eec2df4755861a25843aa48139856042c3d583ef18a112f62d784bc894f2c8c53e86c118b2315c15b84a70ea60f7203dcc4d022e01ec079476d8b5e2f2a3aac40514c6025c4818b3e8acf157464d85668d13316457c8bdb0f89116e5e384bb08b5147e3b687551035145e28d8c950a2d13de17384f0879b210c5ed8bcc8793009c40941b9989a00f45ba412587920f3427b4123824a1a2409184d2836f06e40db80ec87c33164251851f070d028662b846300fa0f7407983e100b602825d0c1170de10f7662b846300fa0f7217ec2d905f9235e46b8d0111a52e7e20c83e0818b01f40624b9d8e4e047c3994a2d95de120431e49299856283c5168d2312512e6e4218bdb17912cae5ec8b2a972f07c4397480992fe202253aca750a2123e62c5859512c5026662680f101320c6a429c85311f12e26186896108112e1e41d8c0506590c061808212863f215418f4b8590861bea5c1caef15be102a31fc0830c7d2dfe56f838896fb2d2c4184999908626625bdca0318ae0b9c5744b7996f231425b9cb730b7d2de630f861d185e210c4bf8831142e2d825bacc4d00de0c6c37b4429810203ca210c429084100563a5801492271684194891296e71eb42b14b6d98b215d4578caf118b12dae5ed871717a1194604e821286d30c344ac8af4812331642ba8368801b024400640af815e013432881f696cf05343b181ce96c32b9c0d18b5c95b32b6455d43eb8b420faa5afc843040a1c5c3ad881a91e7238447988d896bb1e342df4b578b32244a5aac97f0d951e4e3c989630e5d2d0e2388582856715d4159419f989a11bc02a4051833e014242dcebf126a3b6c42d4b3f8d3619ba598c5fd082101ce0b081cd00e6144a3e0c4b9096e1f02597c309096e02f21c1c577070525a618489688ab74244058c55b01612cae6158a03178d121e2318486908321042974b29812e025427d4b278b3212d431545618ade1582502c4a30b321592132cf8104c902c621380b104f230bc125478198ae28143c0446988d23132591c95b0ecd278625a89e09617213c5e243a387460e6c2794b078f4601bc5aa4a9198062a42574ca35082a26c243dc40b15de27222c1c58310f5224e60286d311252b866288bdb0cd50c662d7831891231c1c448430189a60c0428d4add97b22b722d2cc5302d6169256ec717178d224647f889095a71c5c1dd8bc68f6b1ed434149439406250a168c2470d7504c609884a085770aec16845e78bce258a3e7c18f0e7607a20d8c1b1128e1f3a3f8c29f0fe12afe1808212851b0a341444ab5908630ac1ab4a3990862f7453c438d97b228e21bdc04b071a0dea516c84f1459271e0b589c6945f210c5174a9b831e2a7a1f5c18f15350c6632e8c6483bb12440ee41a786320faa0d0c1a703412aae47988da952b04742504a89a132156a426c84d210d17b62f788e881ab17b406a4a85831e2c2a540c793059513ae2be84ea858f23fc16341a1834207da53fc4ab0acd235642188e311a9163e75a8ebf0b1e314253ecb030e9d29e65e58d25178d235646a8ce711b529c677582dc94df1e3444542f998a6303c17c48f1926223c2535c03d08ca03ba3bfc97f18a620d43bf4a6598562d8252ec14d1265006600c80170036219a069cfb701a5296618689c892eb1e8c4ba8a6e949312ac3e54503955a2aac46942659f2a1724132406791fa1c1c34d850300ce01a22e9cc4d11fa0a6c2e98ceb11b5290619883be94030c84542490b859e3afc500464395c230344858642947f1a6c3374a398e2e1b1251bc0910cf528a61988a7c87ef308447288da85931b4c1fb415d82ba0b224fdc3bd0fed27de615847493d70d0c22a83bd149127a64bf8ac9185611d24b3c32712cd26de10a85f8935b240c4d646eb85de3fb436a86ea935b25fc3838ae714161a6c3bd49a998a623f441a892693471b64393492b92c22bac495499b8d36133a212c9030f521e340f88a70881f0c3451f840e88431094210477f95ce23fc3b2877e88eb1c1c23a477f864e1dfc34883349307400c17b47f781661fda4c0cb7716b6191a034c90315ce01a2243c0b5090d25c64a48fa092df0a6c4a249678d26273a4afc2991561249e6298771112e249a4aac38f07851f8652f87e090030c9c4008693106d0afe47e87ab0d2a0afa40dc78d103525366148ae91471251e67283f68ed31da44c1820492872f64357493d8eb621123b5c3bd051e0a223a3c8350186029a2c7c58f0e8d170e336876b0536020c2e142f38f1a0bcc10245d385360a3c2e942f38d3223f415f424b84960bca2e9c83511fa2372033c0670cdd173e2fa85ce856b) (q (ReplayFast.packedGroup 6 0xaac62b84470f161a32223c84312061c246178447077617743d4878d034e24bc41487e6834302ec59784a30b3206842ba862a96d33b647774abd96d22dbc63247119f2a17243884a3195ea315a4c4c0291899261e23d8413168d24ae51a839f00d5123e5678abd091e286457441438736050a391c9a1029a1c8a3e2c08d02bd09fe470827e89bb238463244a188ee1282212c69109b9072e6158a3080eb2b8c481892b147e1a6c4c489870db610941aa82048097012c0f781e8807700ec0f781ca80e301c403a81ce8c97165c3254135827204d43e285770935192e19d855c85af0b6416b46478c8e33c43254b839856283c3ab44b3890212ca04dc5ff01352d165a2874480d31a6c0344b438b36159259fc02918991f262e883248a6328543e4452b8ba20e7c2fa85c6872f25fc1cb427f91ea09fa162c2c50a5614c44b141af830606ba598c097012a22c64818707147d09567488e8f1dc23b8c12a88b10bc12ca662b8081173d2c8e109873b006e26524dccd0b13712c5618686368cb7274419a865a960b133c395815b0439005600a81ca81f33e742d880f91f552c0e4c5833110612bc6251862a8ab741fc370855a86e715cc1b941e39392078c4e8447d897611f2574c8a309222aea572cc4d002e006c01b8b07155126ce0e089b295bb127c27b801f08510d8e2cb859b06c61e34562c98716fd2a6e57582c68b6b165c25a85b4864b17bc1924a7f8e0e2b9c2674a7d832e17ea535c167070116462b98a7e84832be406b41e598a61dfc47f81e480b309842ae404980920164120453b877a171a06ac61701a9038e07280e30b220352149c53b12c508ce149823293ff314c3bb88fd01860f224fdc303082a1022496cc5708c624b24f5c71701ad27962bb849a907b2c5441e49b78e1a1c2c38b8805142e035a4c0c5ef073e22ba4b3c39f178d258619383c292bf118c21444f7893e13da4a9c5430ce101364fd8345009925364c58432928f15dc593491594ea084a17ec2fd085124462ba8a0489bb277419a42ad82c21f3a028c2ad073e187c24280511151074e0f5814b03a50b7e62c82df09b924365018adc906727744194907861a2b92408c4a3102123e619d845e913b196404180ec90b3244442c40f98b6203e44f28fa890c3254c182485389762be43e68c58905f0e6c45447a59086314233fc7a50cfd208e62c84a509ef316410984d309ed204e0b6816b0b89200e2cc84b50ac91e0e2fe8532890f0e9c24343558d362e541aa437f968e1034629809711fe0dfa1eccb9107b11d9e5738b548eab31642ba849e8853313418d842904251d1e61588310d972a841be43d995da0f6235cc37d0c011a9e0a581eb0399194649783e28c9f0c2c37a4215842a085c130415f803a005c51a8a0302be26d2320c139026e2432316c2050d2a1ef21bacaef06ea0e12075c0eb1d1e02dc12c8e6b19463a422dfcc2b0c590a1e626803f050d02860508c4c80a30d144f54011802201422c7ca0315d1154609989668a8f1d1c62843838aea0e0a0d8cc2b1229061e0c381b08a17166454d44fb94d63132275c32909d512f6238895e8817241c4a64407930231621fac55118ad0fbe5e68d1d178d0fa62858c52863f1ea418f429985322d0a1e8ca1910a50f2662989470ce10cf619e8802809f0cfc02743bb985e1ae21a7c9ff07d10cbe00d801704010086010801d040109ae2fe840684532b1c11441df807e03b2009cc4d12061c1c19d8ae70d36077c615898b15ce1c1c3658c57068a0d0c009885108a6313403c864083bf133c05284fb1856262c3658c57068a0d0c0098851088a10f4227845500f21c6c1478c51108630ac57387070d96315c34d8b290f4e1bcc0ef8a0f0cf60cbc1a941df83be166c5ca85fd0eae05a4197865083bf20241c28227061a294c0a1c353168d02663278c568027262c615801314062b2423a40138e0e30ac009898f18a1004e62b834f0bfa41d43838c2b21320cc47c083430676111421e8453089e11544c58e6b18a22c5c47088e501321c1c61580130f5a0f9a009cc2b0e0e2c5c14d845318ae31345a1843d089e21ac47288e1108615d41a784a30bfa0cec222898b0bf615942c5859500262f6c0a189b7028e05a40e7802709a6145418683030426089c0fe89ad046a02542058b83141e2b0c1e18bcb158e0f420a1c45318ae31345a1834506860cec21e844f08aa1c6c18a807d006e0f4c078892d082e089c47c89ac802731342ba84a318ae0d141a1849f0286004c0a380271589050e38d831500fa00dc49640998536316482f82cd17b621841dd871b0f1212e40b483c9012a2c6c04c801d00420cbc0a1865304021eec25e90c51fa23e542e48ef704b202dc0058eb51d861aa416986b7048e315c201885b0cca24c47d08fb7057a1af462882cd108630ac18683ef07ea3f947f8900705de1b54135909120fe279c17b88790b623e747c482cf0b1e077c2c38e7d0b7e1a6c57384a687df102c5c18a0f07860fbc5e544bd8dea14542a38077039d0f2622a8c5118b20eec38d822317b630ac3838b170536210c19d8445087a113c4c585bf0d362b9c48185dd0f0e1cac33784cf06fa1e9c3798475097a1eec197821306a60f2225ec69b18b231445e586810e261e3431b816f132e0c9c4ce882e894f1fcc1c243ef93b20f4204cc095189a) (ReplayFast.packedGroup 6 0x7860f0862f01b6298447d45bd90ae3a1406d85e11cd623ea0ccc1990b79095e31180b70d5220b412b41bd85d606f2135c26b18a104a60948c4c857b3ee415e48ef9f7223ba286c9490a19254e4a48fa2926324c428648dd92623e8a16eceed05b90b3e77682ce81d703ac76146b381d63b12005c0eb001502de05b8ec48c4702dc005426d84da188a2c4c26d1d810b3616685888d470b3435141e183c216222f8ccbd0be117ce5a385f2891f118c247465983162c8a0cac1950cb111ce359884481c7045423940dd81ba038a42cc11510b120fe41f89fe8c5b07c431642d585aa315a323c33b0c8d0eae1cd83aa8f8b283c3e247c9873e1f22347cba1189915465f489e2818b0e84062415f941e057a0c4c1210aa103260c4868e805b032419981ad005904364828097021a1cc21dacb0107690dd62cd8374830f061c62941af899e06ba11bc97f159208dc23a48cd846a26d245dc61d1481227657c8b868b7b1aa42de42578cca095a2dec5bd04ad215e0f086a2905b314c765860316d120a608b808101ed074e2c281d2885f23f421743558f520d52412c7a90b810d564818354828b05144dd468f82ce1a3a3f3cc4d0e3a03c23e5c38f18ca2e2c4e945f18f7617c23d7c7ad0f9505f60ba817d0ccd1d9623180f285e72e5417943ab88c60eaa24ac38f092a274a3aecb79185e28e23accacd183e2aea16acbed05a91d4e2cc8a84837f1c1c6158766837b06fc0de88591282315c62c875316d90c961d883248e9f236c67588dc8e4315d40c7862a8e03314c1e188fd12a508c63728231105a2d121a4cc5917b62be4344821d1a161d720e2cafb069207143a746ff92fe20021cccc53106a23fc3b2432f9d1e3a4419788250731131e5bc84c68d9b166457846c78f5a18aa2e3cb79096a171a35ac7010db228fa359cc590eb226944a082048ad30cc430e85688d430adc3e5467982da1df42f6c4b50bd919d655a8d2514c90cae27285d106562e1a155c3430555196642885f903ed195e51588e88c8f18944b6463f849618a40ae427d866209f22c6c9fd145d156e4f3855a8ac316342b0401183ee098401880108c7712ec21845f3881a19d404b85ff0b89178673e863b087116f642d86648b773ad442d45878bfe16ec5e245638afa2dca24ecc59094612720d1cae7034506760ce86228a6301ac57a451b8926146a103c20718b1147e57c89988a1b1acc35a8a1b1f41136e2f78af689af1a6c5ca87a908e61e32257caa10d362e545ae847395ce256c5a589c888cf2e54519444d8b420162223c2cd0b0d110e2ff87d0888315f42b1443f937217ca15ac2b5059d10e6742862e886b07c44d182048843191c62c43e598ae08d44d843b58216044408a88550a3d0ece2cd85668757004c0eb438991fa1eba035c5ff146a16f40354363853a0aa463143098f5a2a7a13ec6251235069e313862511a5068634d8aed17320e120a7c7890bf502fe4bf89f68177066c54f40a78176128c3ce8cfd0f5a15d4315859b0b32162c2ca8597034205b40b481630d36201c05f814f07620e6c1d983b504fa315c38d80310f163144617860f0872210c5ee83e3014e1bfc36686c70e7a069c4ba40a78f1a071c0e181bf139e0c2414d82970d42196436483270302061405343098f46108444e414f89461eb42ba862b0d3606840b68cfd0176053c57583e5185e1c1c21f83630db6215c2988b9d0e7a020c078414f802617f425187ad0aea18ac0d0850d14c602fc67e859902da165c0b185950b161eac3d480bb0f16314430e860f185e1a6c2cd8843061204a462b8651125e2f740e181f1040a1cf436384af012e101457784350e56053c3d384e70cad069e02a85e0825308d41a9829702522aa205fc4a30f5a15d431585970d360684286859b0f561ea42fe8441034e128c3d685750c56165c34d859b0f561ea41d5838909461eb42ba862b0b2e1a6c2cd87ab0f5230bc30e8c51017e19421c4c78b13160e2462843ab8882128c3d685750c56165c34d81a10a1a05a43d58cfd0f5217f42048b4701262bbc38d87870f1623340f8861d18a219440e18308834f248c0418c511086069c1d58b3108110eae1d58a5312b21c841024441894615d40d0816907661c6c228878a87cb128c2ba80130f15068625187ad0aea18ac0d085970b360c3434d8ae707090eee0778055160d0c262cd8ae70709069e57383848343004c3ce84a30bfa14543d685750c56165c34d85950b16166c3d58cfd0f5202ec3c58c2f0c3a183c0918c51034200dc0d3814d09b6135c184884317ba10fc135430998ae118c37b839b12f60f92135c8e70c7e03ca0d3c843004e1c1c39e41a1985e14942fe84d3011a0684617808100ae315c32880bf0cf2110413541a181e624b421a84390ca2101405fcaeb034e25640e389c8817731440d085fd0946210c2ba8467044a023405d819302d223a405f845708aa1e2a05fc69b12060eec2fd855f0306262c2268443064e22ec41b8472817703042338903017e210c2ba80bb190e17f4251871b04fa07dc43580010612111c3c5868c87132bac1c481a688cf030448187090bfa210c23388290fce0a6c2ba85fd0946064c0b4814711d2009c26988110d3614542cd830d15ce0e12414c0c10e12210c61581fa8fcf030448188430aea02ec05f84a30e3609f40fb80010612))))) (q (q (q (ReplayFast.packedGroup 6 0x2641a2853b18a205ec2428007175e2ed45d98ba3180e25dc2ba80090aea12d429284f90d820c341dc88890a2900260048035061a27041dc87fb0e361e245798061004e009414d860503f6313404187090ec900d64be8113022a198c3608859037a1c6c1ee8c4c80131c0c62983b1096a2ebc5d98bb511fa25f408981150012314c603848518a217bc1d884b5061a254438983b9012e1c6c12d8063043a05e428a40098cc61b0442c81bd0e360f74626400782f6121410b8c5307620f6c2f7800116f212d404c83450a7623f41928c510e0625f408987d10352001c5c283bf17762ef442c87f90cc6315c3aa8176800f00041ed897d042e02640bd83b10bde2de419284850352001c62984b5068a14ec47e8c510e06043c08981150aea002429185250142089444c817d0fbe084c1f48097080a140436380650e36031c01a8a8b081e2e9c464893b05362c6a050c3db001214941d885ef16f20c9410b809902f612140d4870318a2314c25a88fd0fa205d40bb80a1016a3132050c3b100020f6c4be8217013205ec2f78b79064a12140d48007151600242928c51014e000c0c484d3189a053c03d8a170142118c5ee8437147629ea053c0a716f20f6c19287030132314410b8c53076217bc00088fd0fa20c9c4be817b090a06a40038a8b137a002429281750a46149c0878115043a18e451d8a7b042631341438a1706361a1c331856d02a22ea421e826a82f3000c249417785d624fc49c8b6d18ae087438d8003006a0f7a0bac97d142e1fe2004c00107b625f410b809902f60ec42f78b79064a12140d480070e0612d4004859b070205b4392896c80132de41ed83250e060264628821718a60ec42f784b511fa1f444be817b090a06a42ba817500120c9c4be828282eb2ea45d58bdb0d8213c2004c17d18a2314c44c866b029a13d450b87f8800f2de4192870318a2314c1d885ef096a0d1429d88fd0fa212141e1870113b627642a1832702da0fa40bc81750fbe025c0bb84050aea001c381857507d205e41128c5311fa314425a8b790a4e140426986c707ee019438d80c7006a103c5d38c271192197426e40078702166c3cb80090fd21f741fb8007063216bc335814d163e13d2207c96f11b501962ba80650ac90efe62988fd18a22e145d38874835331446298703096a0c344ac89510772101438d809700c60fa428885150186000c27f417b842e314c1d885ef00022de425a8099068a14ec47e83250e0605ec3d6868c82f7085c5bc8325077e25f43818c5116f217ec34d8c5311fa282c4eb89dd0a861ee45d18ae702fe06a42a0817b03020c9a0bfc8e511c2100204ccb79096a223c10b8c5316f20c9438183bf0bde0ec44be84b511fa10b424285750f161ecc6288c4d03ae02d450b88a908d230ac2e98c57111624fc5ee8aa301322b5c0bf8083144a251434984e712ba103c5d983c3101a0c9a216c21718a62de41df84b50aea1e2c3d98066842f2de419283b1096a17c410b8b7900021e2448c8574877f12d42cc8720850330ac23f424d8f3a0a02053c0a70ae60cc425a8b79112a1ecc3c58c4d06620efc03340a7989a25f445d824d07b60cc45bc85910b36314c62680a700d10b867c582e087b72e54089869b01c50dc61d08afc86cb189425582cc863f09b427e8a1d06210af62cc8a9884e3315c03e83da84c725042ed41af8d3606bc4b240278aea009a129d08716e24222110c57d0ad1072e06d85e11cd506b618585fd091a2c420d5ce7d0b7900be3ff82bd14363e72007c0b9001e18a430f802f18ae280c51c8c50805f00bc0078277194226242fc8861189900be628800f0c5200bc0d6870715ce18f2017c0b9189a087c1be88c5063e1c7c0a685751265003e4c480b918a2003c381820d041e0844131827104c219d462b8305043e0114462857510a62a4421687cd005e0df418f871f14ba3132017c8c50e0e30ac4c48601145a3134450803111560dc41b2806f098a132457a8353011a1f52007c00f09761f32007cc51001e315c55a81971491003e383800f00f23132007cc51108627fc2568989017206ac007826103ee011401788c518a100be2ba885315221584447842d0b3a00bc1478c4c805f0a2414e802f063e072c626402f843e210c615898906fa1ae46268a2d11560a64450814b098a132411a837106ca0c8c01741cb829a22aa007c00f095a06ac35041ad835a191c62641ad98ae280c4f4402f805e084a05cc0b90396128c2cb89370ae901160d680448173165c251864f0396098411080b9189908862cb84a30c9e072c19c833b04c2024c19f88511316313403c825318ae2b242798c2d0f99072e2fe85970946193c1858c2b0e0e28bc4c582610026072c11080930bc6285c3c683e718a128be3838c2b0b2e0c241f38c5093ff0844263462f8f522a92166c71b111d036e166862f01b6298422342cf9d6a314458782cf0c063b3427e42ff8c5e07ca00dc48100360bfc0a149f795b62b1c56149e38b5e0f5c5e6473b89fa07ca259c1ef03d612ca28bcc57073622fa211c5970a2d107639d841d084607b22f1c5e3145a28c24e9c5ef13f526e605b893493631eac1f349a592962b244df49a38c3a0eaa4bdcadf14222ada1bac69b06e925d656f86fe92db314c47e85c488ff1c1c23f49498b321f3a469c707109e234a034c70700d1) (ReplayFast.packedGroup 6 0xf642348af917b630ac421824102f60d341c783350d2e0df43ad884516b62ccc59c849483df2b3c231839683931c1c6158766828b21341298273085900ee01d880b18a503e67c08f950b9223c201dcc2b0076314c07c87070ea62c0c50c8a1714dd03e642180f912fe20c40d18a1716b903e642180f90eae286450b8b5c81f3313442181c9007606fc62b8c5311fe03e462c907504e243147e8909920be3f940c782ed0b923bdc7358259014e02dc41686651f023e5459687ff1fe2100c3018ecb0c461aac1698931048e1aec295891f1f121c440f7886d211225fc346869b17b616642b284310aee08942ff8a9302f211b4586814485db0e6c325848106761f0445442718076063c0df8c570d3617bc25a88f9086608964c58c5311fe0e6c626846303921664421868d0e0e111422a8ae709ce055c53f866f0e56025c3d386f3080a01fc186822703f30c9c31b4157963a2c6c03f8a750fe6296207cc18f0aea281206cc17f08d902b63d386f313a6084a03fc2130606146a01dc1c920ea39ac12c818f0b32314c4218c4d1dee3f946178b79218a23fc05380b704ae20b433280f90afa00f40fc900f0d1a1c1c23f84e712e600ec03782ed05ee315c7e8874b213202b407c857d189a00f40c78c53185e07e423f89730b322de442182f718ae1d2c38384e700de2684185832912262a7c25d84b90eae31641e68a35002a226c06c848b02ae01fa056c2ff0a56247c1128c5708de063c28580ad01120ba41388320844b417c032886d0ca6089428642ff9cd6096405b882d0cca095c62c9061079e0f7403241578b7e055c31942f79086280c5818757088107e60c78c4d01f215f401e8c2f1086314c47f833108ca186430782f718ae0b6c1cd84bf16ae316425d87c109722f6c5498ae70e0e11fc22484e712e6138c037831503f20bfc34e879885ef03e41988c2f10862d5c501875681f330bc4218c530ac231346298c2f16f2072442181bf21323bdc7358259014e095c05b882d0cca3e044988fd1048e3f9462b84030d761c1c27390c520ea112430c860f08ae11442628c5920be14ac48f8f89005e3fc480382ef08560bdc0e48c2f16f2314c42181bf197a112430c860f08ae11442628c5918ae2f6c07c8a19142e2d7217bc71110f20bdc4f3907f0dce02c48489087211214b429b81290ab619ea2b0c97912fe1d1a2adc097116103e61858757179617fc44d8a7701f110ae5ed8c57218a41d44218fe51636005c329842b0ab6286450b8b5c8ab70c2c3ab8bcb0bfe29dc27c442b8daa1c44215452b9d6a3afa0e4cc53039231645ed8c2b0d5e286450b870714dd0ec66178b79094907260c789111086314c47f8c2f16f231340c780270ab6315c602870708fe139c285801913160ec451a81c914f22d2429543b198a630141d88a19142e2d722adcc53031e156c488894318b1156e501875c8aab2b9c21241e58b3616840f243b198ae1d7c46088be825f0ec4503812e8aa3421c844886d0a6e1d12299c997133a1082234cc2308d112f62bd84bc8a1b1fcc40444e7906a23fc39e44bf8ae61b32259cc2f12210dee56d8ac715750cf6240833d0a6503e618585a702520dec1a9401f84121cea00ec16106a5005e00f801d002e313405a895e80cb14340f5824700c902667668f951fca026427e8f8901f23e744778ff10e1d07fe25f81fe885702c443c842a83df3f947ec870f0dd507ae7ca897109cd026e04684191369006e231839b096607bc0f5809b1652006a135c62104d514ee5c4887a895312a4535452b90be19c2293c73f0317207c2ff887d051e062c00c8c5309a621bc1c0800502da1d22292ca3512cd0e460f68b6683a731340c5828f18b20064237803d033e16140e987a307762c8440f83030baa175c2fb89af072207b2010ced50b12008428745019f163e7439644ff91c22aaa27cc39b090a2bca00dc01b0425005662b803d002909fe421827e89ab281425184d5138d13c6435881089cf17243ff44dd908609043ab80ca8993315c3c08a03122e243224cc4a310d61262262c59909461c82252cc0502f511a65668550886f1b443618840885b421c844884d123a2dc439b42c991320b22044c4e901110086010874488230bac1f2440f931217621fbc0290bb107a62cc818f03d108862cc84b504410f7e4c485d887bb3ad448543db8ee615441f642cf93ea0b3a12ec6d904b90efe3838a2c87731c2c4bd43498aee200a192c8c30ef108860c7822085ff0d143a8426b894a09aa167c6cf040905de099817685773a1417f4287902e0f2204ccecd01310a0e617862511b106260c486e484b7143c12d426b874e174451042638b6223ba12dcecd1daa062416e42178bd6122415d402f9f1200ba04cc50f013106a60c4818c805f254c017417d8c3a12ac0d4817c837b24bc51c41a9997a1eec29541899d6a13f20bec4ab111905ee57c83cc827f04fc84c855482f30f345e58a190e2d04de099813702ef04ec1a4417593123bda0a8c8e50c89053e4be8262818f240c4b240a792061bec73580da8143280c5e840999daa0b3a032cff10d7a401c3588a270ab5018e2f585df18c5018638383e6806b0d4c1cd8410804f15d43534025905a3adc42d40099f122372003c0830fcd000600085d118ae06fa000c3db0bde0ec425a8b7900020c94381821718a6)) (q (ReplayFast.packedGroup 6 0x99c0d28ae7106207bc0d1876f142e007404485ff0bca2a4c0bc8b010d2e2e5c3d381410e0e23fc337809712fe20c450b8ae70ede0c2c0918353081a11ec1bb81ed03d102260138c530036189430f884300ca18a438384c9189a25fc13d81a315ce1dbc4188a17003a23fc1858267003223a453b849702da022416488e1117a0d2c12f837d019200fc09e80df0dee04b45cb414182c2049e1c0862d007e2d9200ec30b003609ec308861b04ce01942468b1b0c5e18b401f86f7058a03f428c801d0819048e47f870702ce204c04b868314260044130848f172e0b5c084c6f30425037e47f830b06a6124c45b83bf1762204a064c6250c520dec234861f17b6210c4a783cd06fa0eb40848b770649022662988ff108618a446f808915fe1e32044c84317b6253c50b878c804f006c30f884300ca18a41208a17143200643838027044a23845ac40278036187c03287070c4a18a41208a171432210c5ac83d511c2009c248837a804f006c30f80650762314c421867518ae313403c8629048228d40bd8bfd15f211a45ed827b0032278c1ed8407108a0bac0a6854f0282004200cc019037e315a00cc0650036069404480c9185617f426a8065003602244ff824102f6286450b801900ca25fc234878500ca1d8c471801b01122ff40648bdb1086003c0d285750e0e2d0c2a0869b008219fc0e989ce8033006c04489ff108603244bf806502f62ff45f98bdb15f214942fe800f189a069401385750e0e0a3c5a1801908d20d4c34d853b012e02543378ae711ea037a064c065003602246268079167e099c13b861b0c2217f4091801b011227fc3148065048217f4308861b04ee099c62680c9003618944ff86290482286450b87850ec6003c4bf846902f62ff45f988430e0e1efc57388f506f60e740e987ca819328d403c81a5004e00642ba870702ca0d4c064821305ce2dec26c84e90baa22ac0e781f703da0bec09380ab0645048e59789c70b32048c0a386f703ee1c7a0e9cb5114b5022600d8089034a24420c5cc53106a2b9c47f84250486275c19a408980361c1c62980650c3e18a4252859910fa2f6c3128267106a31340d2897f11fe068c41880c9142e1efc40f8867031617fc54982e70b1e27740bc8b131632022433e89ba828f12a426f841e81bf0e3c2d440658e0e0192064cae716aa315c0f7876f10d501964628c4d1856316400d806515ce2d5462b81ef0ede21ac0d280270aea0af432c409f8ae2175c238823280cb1c1c615806511c6314c4218388810f17dc31a406598b2019400d81a51221019662c80df079e166483a8b79218a006c308861b04ee06946268027050a315c147801906a6027c615900f1d96314c3018e6b04b2188c35587070aea100c7e88843167e41847f2897f11fe0a340438ae703de379c0e9876f10d613c424c88bf01b63e0432c84d3031617fc65b85e5196202dc1918eb50d2227744198813105a3afc04b82e51daa426433d8a7100ca02ac0c681ed04da26546fb803f0e2a1f9432a408781921664256801107421a0c0438097060220442ff881281bf316400d81a5189a0a3c00c8027013e30ac383828518ae314c42188ff0732220c06f884318a6301404f81e5003631640d28c4d0aea0a141a083eb18a6006c6158147146a20c20a3c1a5004e315c147801906a60dac1b3877d06fd037e4bf8ae7034607bc193876f117e0cd434b832a81430bc4050409f850a006c6268c5718b20694013828f003224b403e84630a2e17541a9839b10d6219c31282990aea1c842cf82cd0566051c06f81cf013e12840f6428d9c1a382c50e8526850b280c615897f159211d20e4c7f1051902860c6806481370e6c00988a8803730ac00d404b8572063c2cc89c70c5615ec162401b9086006c0258a19142e2d7202ec7171279012e3838ae70c7900ee4218a0316561a0458085808037063c01d85991086004c02e88430036286450b8b5c8037012c5bc801b007617f4421875709ba29a41868ae70d36129c030405d8aba1d5c50c8a1716b9012e6158c5910862b9c383897f098a2adc50b8b60803730ac00d879d11a9006e00d8c2b10861c1c3a6804b05a62be45ed846900ba3134421803b00361c1c615874d05a6072462b8af917b6149404d84690096063c2ee83d500c20df43f987db09ba147c31e828506922cf456d87c30cc20f5a02ec69b15ce0e5c4bf82f700ba1f0c19a405d831e2442025c2d318562de41208a19142e210c5ae401b985631340508c57031e0b4c00d82ed0d36012c00d803b002610c2025c4b502f62b9c5a98b4d0709006e42182d316f205ec59e80a1098a2be45ed803b189a21140a682ff0c1e186462b839b031e05ac2fe85990616006c4b58707114a1a944c381cd082e025c2a4856f09a229cc151829712061a6c025873100ba2a0217fc7070e9a0892050cc2b01410bde5a08b37066e0e12050cc4d05a6252c262818f15f22f6c01d85fd0b32210c0508b3d16a62d3432f84210eb615dc3158b27097212dc2848651067a087c34b878315de0e12169c8c518b2063c2598c5905a6063c01d8599108631342628a9f13160bdc262870718ae026c0d184ae85ef262c51a88308137063c01382bd0bfa026c3768866857b128c2fe83030a460af2169c18f1222210c5bc867484e3030c44942538f1a1702112c97f15ce) (q (ReplayFast.packedGroup 6 0x29c476a8eb51d7d01760038c2b0e0e210c3ab8a1714322d62028c007096a210c25d8c2b06ae315c25c8c4d003609dc3ab8a35096e1564057802900221a0c04b88b08077001c25d84b5094631644218c2b0eae285c50c835718ae006c626828f096e12e455384630c5e18b41be803f043e0c52013ca2b0a2600c45b24023910a1a6c3374007918a001a00ec9cb1a2e273a00ccae70869001e00e801b034a16642d58006802b15dc2b24007802a006c383801d003201944bf8c2b189a0a3c0148007054a17f459780cb017a05ac4e383f7061a0c0c42881bf0d362b9c31b821f0062315c4ee81ef0046007400984308047068c02e86f700aa008c0424007803600546268029051e30ac7c0859920ea39ac12c86230e0e007400c905f034a3f946298ecb0c0623fc35585c9037e2b9c62b8fd10ede100c0f78027201e379c34d80db016e20b4172803b185600744bf80271062285c032869b00361c1c1cb81a3189a06fc62b81ef15ce1dbc62988ff002a00a4147884317b616640d280890bfe17dc2f28a930fc62c042b285770af615bc3c986f7000e00fc290825f137622f441e403b9bee29fc337872b012e1e9c37986530076006c3838c5311fe19bc04b8c2b037e315c573876f0b3200740d2830b0f8e15941b7836b0af615bc2068405019e10541a9841302c21fc44a4403b9f2a1adc12386bb0d6201442f785f70bca431484c856508f215ec2b789e70e82289c2c490071daa00ea028c9fb0426089c53a83271629008e011894880773fc453880f8804f313400d8707185606fc62b81ef15ce1dbc62988ff002a00a4147884300ca2f6c2cc801d034a191c34d8027037e315c00d8c4d0c8e314c00e80650d361c1c61588ff00520a3c4bf884317b616640d2848500a215942bb803b0bfe2f2c0bc87e30fa22a3c3d58a57110d00ee0df8c5716361a6c615870715ce1dbc62988ff12fe210c00a859915e6055c1138a7511220364483402794fe19bc39580970f4e1bcc01d8cb70bee1794549863b0aca11142bd856f081a1a7c3c98353083a0a7c013403b93f6084c1138a75064e2c52013c4cd0595007e0978a0c802b006c00e801f002a009c00e801b041e0834500402787be313200ac01d003e13ac573801b034a15f45a18c2b108625fc383806518a612944a188ff180a1a6c62b888312560cd44e48957160a0054626401f9856210c383801900ca00ec1208a19142e007c11288e116b1007e00f801b003a0694013820f041a113201dc01f003a006c10883df1899009e00f801b003a103c626401f908600744bf801b003206946298399180a07942b2801f003a210c6298c0503ca006c0d2806500321c1c2b2856f0aba25fc0138c530d3630140c580651856314c252801b0436086400e81a50899009e615894318ae24ac252869b073205dc5ed86af11fe2be44c489e5026a1a24626828f0fee12f43238289055e0a7c11a8027150e1c9c3978b05012e054c4da89bb0b661042013cc57055e0a7c11a8abb02aa2bbc17583e50b66172c45a8609039211ac1ad81310219007e2bb85550d11005614787f70b6e005200ec01b0c4a0194013801d017a0c344c980cb12fe09dc13786290e0e1a6c1cb81a30c6e267c598878d0c5a2a942d2401d80ca006c30f862918a600744718843136e0e2200ec0270b32019400d8bdb108618941338629034a31344bf88310346285c04e8a931602050400d827b0e0e189430f884300ca18a42648c4d03de099c629897f1062285c5738bdb013a17fc0bc8697004e2a4c58080c9172e1bcc3d386531bee42642f28e6b04b2379c06d80b7105a007401d8fd10c063b2c31186ab080607cc2cc9075201e4314308861b0032417c7f28213003e006c13d87070c4a187c42180650c52132462681ef04ce314c4bf8831142e2b9c5ed809d0bfe05e434b8a93160203245cb86f30f4e084c002876f196e23fc337809706a6103413b87b5043e17941cb86110c3606940b681670a0a19c40fb889701861f4c16c873914ae15341918007117a02ac1c8812a803f0e0429487411d6a1624104801f10fe0b7405040c980ca006c013862517b618a4421809d15262c044bf8831142e068c626859904ce06940648161024d032600d826704f6189430f884300ca18a438384c916362f6c04e85ff02f21a5c0138a93160225fc4188a17034631340f785990c22186c2148005019205b41c082c50dee00fc31640c998a623fc38388430ce2030c3d58a56813b006c312861f12fe18a44188a171086019438384c915ce1dbc0d18c4d03de0e5c62988ff003a009c2cc827b04ce022404e822714ea1a6c1868a7f03f1027600d806504ce09ec30f80270b32314c31288430c521c1c264897f15ce0e5c62681ef03461dbc4188a170112027400d806504ce09ec30f80270b32314c31288430c521c1c264897f15ce0e5c62681ef03461dbc4188a17011223fc00c816d0592032428380df1356017408586970cde2e5c45b87a706a503260b3816d18a623fc00d8ae704f609dc032881901922d7a04ec09d0246042c34b8109172d048e317855682131e9c084405d97b601742ab40df8cee1bc2064c21f0d2e1ed40fb408996361a3c45782130c5e18b453a899f120d007600d862512fe313430f884300ca18a438384c918a6009c2cc8bdb04f6184430d827704de) (ReplayFast.packedGroup 6 0x218a07fc243011d03a6074810701fe26240ad4243969e0882119c1a316b1028635980a08197032c359413184661aca07dcf950261039e6298839052903562d182a901a9021e07d80e7010d0586090816081971a8c065812a846706ac42b82ba844b424c544409da1220272110d0911511027e84c809e81a742641e340b181a602c210cc0d30d75085e28785cc841f16c47ed41df83be31320f6c7cd03d906960d28c5080a3185c02841798c2605e2106c20d0bd1066661785868193066406440518562014201ac80f0069082656881f682272f7441d811283f3086c10c836483e730ac09341ed8aea065c2b2859b12e907a60458300807300e457a41e59fca100c40a41e3920a0a8411a85f2827b23f435a813c839307245e241d38b2e0c220e5c5970946159a0e4cd231795071625187cc834b1d840c28540831f17f419f826102d2195a0c5c3a1146d061e5ed889c82c304e441d816082ff0954372417988c20a442c1417798a61b5c44c83e882d7172c2ef85c682b3314c41d8c0502b2220a0b3cfe5080621c20b2c61d11f105863be890904e1057e392823882af187463184d102ad056e1b1828b18c5055e2308291156105561e7905e82a7212c12941519726102a0a4c78d0a05028e62c857f09de13d405185390425051e629820510961ddc1e4414196f2292209ec35505e504c62808fd8825f3004339412d8efa2e5434d8909072504ae35181ca81bf037c1094127942e1a02089cc070225048e0fb837107e5044e4fe8bca81c73f3c07c40e1811e18fa06fc303135d03761bd881681b72f045dd8b0115fe228c55b40458986011206cc273043900460088c590946001c5718707002231645078599031e15d42dc40cf87161db2065c1f3087103267ca85c90d6d02f680182f4816f279c37040b19fe21afa057cff12011002e00586aa8157188c35440a180161aa204fd0c50dd102768628426811f431413c4089810614ba043c0e106f102161928c5880e716540434065906a13fa031c2c918a5017608980e280a3038406e404d8c22027a025c60b0979011619f804480870ea4047401596362b72008c0430096001c30e88430c4e2f6c1f78aff1602189400881f1069e094a008cc570022010c02586270c3a210c0038bdb07de2c0457f81f115d6013436d8014809b010c02580070c3a210c3138bdb07de18945808aff03e2094a00ac69b12061c9a008c0070086012c30e88430c4e2f6c1f78af909762c0457f81f108c6004431280b5002a013450a86db115a03ca026c84304a5012e025800710862e0a025c0110086004c218401b95d60e1200ac18f0b3218ac2bd856f0572179c02540118086001c62980110c3a24a2008c0070086314c00a8011031e0cec6158433009900560038c531856004402688350036005434d82f900c900560038c5318560044026801b15d623fc36f8bed106a010c2cc84b5031e252c1108015129a1a6c394805100ba063c62988ff106a001c3b081871222185202ec36d00ba1cd416485ff181a2fec0b689e1061a27440f1838f0a960542026cc070b19006e00380110036013452f86c915920b52026c043000e314c41a801117da252c0c789470d360134472806313b2238425a8599064e1d8403987210c2901ce629818712022af2031c29b031e08844a680b50fda26fc01f871d0c6203bc401811b031e25342cc8217096a15bc2bd82c500c62a2c32d404d80222fb46298835009a00446298bed106a19b2026c607008600444a58221031e25344a38327159226fa00dc97f0022001c0218c53129608840c7894708c62fb441a89f9159226943f0856b0b860c9a008cc530086001c62b801b009a1a6c008404d8676121c494401b80361c1c0038c530d362a6a00dc01b18a6001c494804318ae0e9c23181d68037314c0038c2b106a0134386870b0035013662980071252010c1a1804d00e630ac41a88d7180e1f7c0038adf13521fcc37f407391fa314a032ca9b038a07c2028c15b00a1017662986df15d61f8c236836d00a305243f6404998a620d4143404393de001a01dca45148e25b2011cc0716d5006e6038a0f16d500465718707058d001e4628007096a210c6158757146a12ec1ab8c57094631645ed8a930036313414780290e0e166402180070946316423484b5108630ac3ab8a17143212ec5ed832d0e0e00ec34d8049000e128c62c80230d3623fc25d84b517b62e1c4218c2b0eae28d41ab8c571526006c626828f00521c1c25b84b90b320694185801100fa01441448039136a057c57389fb080a123439783f906a60ddc156404995ce25fc1bd8b5911c205fc1d68b8f1399010e62982a502d601e4515821f00620df437b8ae703de1a6c3ad804911da020c127866b11721e644fd89210f9e010c128405180fa0a3c01487070b32069413482af053e1a0c3da810d116a0fe444f84170e960d4c2688072804700ec47f8007096a210c6158757146a12ec1ab8c57094631645ed832d003631341478707096e12e40d282770ab202bc1cb80230e463e0401d8707000e12d4615805112fe0dec42184bb06ae315c2e48f952132403c2518c5917b62e1c83a86031cd6096431180db016e1aa423484031fa20cb4862905f1fca3b2c41682e50d6e091c35d86b100ba23841d6884d0daa02c4848907f13ce289c8038ff101f2)))) (q (q (ReplayFast.packedGroup 6 0xbc58d8347035100be8078a7f00d20c3c53e802e80731c1c0f78397005225fc0d18ae70d360a3c102862d0072087c01f899f018e28ac02a890711021e9c48a404598b2128c10685750eaa00a45988707118a2b940f7876f009a27ec109402fa0be0272010c00912fe001c2fe8c2b096a27fc62c88eb0d362b9c0d180db0042042c08a875b108e240c53f83b510362024193816d0b36241c2884021800e23ac4bf8c2b03462b9c34d828f073e17f425a8021021e1c1457481ef00522cc4063862d0de61e9c4e9899f0456084a010c37d1061002600385fd20ea01e46158f81201e004473e818f017206b41858c5920be37dc0d5828f009e011473588fb00a23b342e4897f15ce091c6f38fd1004200240ba8b310e0e031c57a81ef0ede1e9c1bb89b506a605cc0b186568013004473e81ab014204c449a82e51d9a23ec2018fe50cca0ad44988009005e0b44070832f0aa208b2028c079031e013c05c8c5917b620ec093862f035a242403c818f009e228c0288197051e165c1858079031e17f425d847d11d202dc2b38a770ade15ec11d823d0c362bd45778a2d0ede0df44da83510d2a0d4c4c682350f260b2a028cbc7179a0df4442869515ce1c9a022c00700f2063c02780b918b20c2c2fe8c2b0f3e011407f8aff020d011662c876317b6165c08882230f362c04423864d08e629b45e3816d096e28ac3e28513008a14d2027c19704220e7c25a861f01aa05ac10388f70ade03a4268404d8bfa01e40468081083223b4091403790d22c6c0c54025806e0a3c0cb804d04061e8a003cc53185620ec0288025000e049c47e87070c5e1ec401cc707016625fc0cb828f03462b9c1cb862d0ede00fc4cf81030dee241c08e80fd023604142068073082e10542688b74800f00e42e48f951f02004473e8c530c063b2c00580cb105a0b9435b897f00a2001c83a84031fca403c38381b11fa20b44095804f144e079407c8a711d6a1fba012c03912fe17247ca8051000e41d4629883b051e004473e86031d96002c2018fe518563e048078df71212091c0d1812f15ce06ac0988fd11bce009417286b705a21c1c01488c51062031c0f7837b0eb239ac50b86f30f4e111c119878d004223840338a710b362e3c07c8817075a07943388a2702da013c408905f0279013e62c9061079e027201cc051000e314c41d828f18563e04008830b028a02cc027848d022e2f6c01c8c5306161c1c317883b091a022c47e87b11cd6065c73e86031d96002c58d812b0196111c329802505ca017c58d830b091a022c2cb85751022018c0b68ab900d6054202fd05f18a61c1c0ac8fd111fa41d441d86031d96100c807805f062212c45388931005e063462988fd10763b2c02f83111d6a13f208bc48d009e02cc1478c2b18b215d40e284ad12fe09dc0628b1b022e2b2a0afc5ff00d620ac1f4415984ba27c201cc4bb14562a4c01c80c482a321a42f941178102045a045c08b0a622c72031c4a3091a0c2c2cb8a7703d22bd202fc06300be1f8a08bc117163a1f9c1d141459312051446289890e0e314c484859700a220ec0cb8c2b038a2a7c4bf8277067e0564093862f0d6a2b9c34d862d0f6a05420accc2b032e15d42518c53118a0a3c4c48ae50b2e2a7c38389090eaa02940f7835f0de6037a0a2cc5920be04f66158c5300a204f47e88469002239f46fb88c51cd623ec3838f810c063b2c0058131035600941728909000e41d41478403201e379c0108a71126204bc12480a503de0514379802f062206a20a8c03f05660c1206ece7d11f6037209ec247140614fc4c2838c81bb0674320831e8043008441084b080a3001c629883b051e30ac25a80dd0166260447e80510e0e25fc2f78c5310762b9c41881ef027a2c6c5da84290b361f44236890714e904f64bf8c53107620c45058bb50ee9014605984b500960e7c30f81970cf2013c246830b08be014424d83390ade078c3b540dd800e17bc25a839f18a620ec1478c2b121225fc573869b0e0e00a44588831018e29fc0f78097176a1e9c37989d30fa2084c193822a800f089406e848d01ba02cc6298007030e20ec615828f0472057c38c80970ede3164251867b0eaa21a206ecc53185600440ac81610279001e30f8c53180a20ec0cb8c2b03c208941db8a4910a631645ed8bd1142e1c1c0a880070c5e11a45c6849101b904f64bf8b95027a2b9c34d83271366275202cc5fd0b2e0c2c4f280590c9205a45b1851c84932b9c4cd42078616261a086c10d1199077662b8ac907fa252c5f681dd1602081a116c2c105c1077662b878107ea2b244a581dc8457241c4408a74816f08b411588ca813b1ac404e40af815e02da04fc01318a500be7f282d1005e027a02fc5ff00bd091e5018578848705845ca880883c3314c4848924804337dc0f08020844b314c6028b9502b22abc404418b83162b2a0adc625075503fe5ed87630f3e2e041be80ff114d028e0518292820f25fc0d1879f040902de4c182ef013b2d3c05b809c81c3100c7f2826303ca289c18384e101c103fe4248248813f1ac404f40078efa001c15f8b5e813f1b540f2809f144e03fc31f40e19fda287c0838c2f011d0276110809d01c1055675a8ecd0fde3e5462882b510e60552047c3fb0dc6027c047815c82ab1724270410787f61b8c04f824b011f023c110822502aa) (ReplayFast.packedGroup 6 0x1c1c021839b12fe009c005857514fa128c1558919068a01142428b1d1856002400280070036065c31280c1051e23f461580090736121458e8575094618ac2c5859512320d141558a7d12fe1c1c00c88991856001c1cd8485163a05e441a828f018218bc5ed805f0d322c6c02e84d3139a0e144ef830d01be052c55c81cd0a2a07f411a815e8033127c01b4005803230ac41a828f000e03043178bdb0009006624f80368017006c008800711fa09f402180271d96100c1cd8fe520ea180c62c905f0032121458e8c2b001239ac005801b11fa010c62c8469004e04e46158707003620d447e869b15ce009409787e30da62fdc016400b861e0c442e48f951f0239f4005825908721acc2dd82e50d6e111c2588a71165a08642e48f811f2a06fc7e880f9015e3fb42708873031a3ad427e4005864e118c02e89cd0d261a6410e837d000a1b141dd8b13007e1ff202fcc2b06fa1b3c4f5405d8736118c5458a9d0d8a072458c8b130bfe15ac45783ba808b1a6c573877b141100b602f87328033316400d828f11fa25fc383869b15ce1c9c267872f0db20c9c1e18a0917322e3c34d862f106a001c0608c2b03e611a45ac80190f1a1ef447083f1007e087437b81db03b21d0c40b83ad0631009e00380c10c4a25fc1cd87070bfa026c03c815b15de1a6c2678787064e27ec01383450e3628ac0164043800e006c31288fd008620d45c18929008a3162021c01b0e0e1f5c0038197051e189402186850e3624642ba892918b1013601f8235090a0e6c23185ff11362bcc038808718c62a544ef8033887e2a2c483402f8fae2344089402592fe2e3c4ed8a0a8037006c0df8c568037210c00d80070c4a23e40088c5311d61a6c108819701820a3c144890504d61c1c5738c59099e2f6c009869b032e12d41e2897f101201a445e81a48037001c00d833b0c4a0094501819717ba210c615845a804b001c00d864718ad006e00d8c57037d006e4218c53000e1894060801108c6006c04d839b02b62bbc241847712061a6c0178b9506aa0e14186895b12ae07c40d787870f3a233c3d5878d06a206f40b88a790482139462c80250a2e089c4d6402f800e314c00d869b12061894060809b15de0e6c2fe87070f0e27ec0098026805b241c0164027800e056c48186250182026c577869b0e0e133c0638197051e17f403c8463118a25fc3d386f30426089c0b189ad064e166c1e28907004d00b644086f48037001c629801102b600b40038c5302b61a6c48186250182026c1ff8aef00f2065c383872714aa294c5258375003629f462c802f17361c6c25d86f4805f1c1c575801112061a6c39386db029e1e34003862510862e0c4bf83c500d100b63838074800f30ac0178007051e00f42be8197005a315c383805d016630ac039803318b218bc42188fd18561ec40378c2b06261bdc5ba886907a203f4082830316762df2019cc57000e30ac01e828f108600b447e87070f62065c2be806f00ba02cc16d8191009a246c1b98277018a07dc4f6869d15ce00ca02ec0070afa210c01688fd18561c1c3d88a8d029a0a3c01e819700de11bc05289890626067c37b87a70e7e018c383802d11fa0294003846f051e26243d3803d062e067c16d8ae70d3609240cb857d108630ac3d8806f0322019c00382e9108623f461587070f6200f435a857d151a11bc0cb828f0c5e13a45be858f00b9019e06f839515960c844bf88810175018e1098c59000a030c570402d805a30ac017402d98ae0a3c003803d032e15f4462806f18a6210c0338c5917b617f4035870708de314c01e828f185602cc153882900e6018c4bf81a3005901ce5078adf0c7901ae383800708de0a3c01e81970afa01bc45889031312025c05289ef12fe30ac4188a3513f6067c592406798ae08340cb869b15ce01e416d8321032a00cc1b9406398a62cc403c82db04110156162805480bf1cdc06c405d8322130c1dd405590ca108c0b18abe80a3070c3cb40338ae60ba4237803306b225fc4ef8880809f020c0ef402d843e00b438b821315261494457404d866611bc414832100fa03dc08c837105c501166298c07124e05dc0f6403996020d72017c97f048d003610d800c80530bac26540219d9a03746298e7d02fe08c2007cde70489001e0038c5714062b24615897f09e5001e00389ee8013210c38387b0800f30ac00880070012008462c800f172a25fc383869b06aa0e5c0d18a0b00ba267c3164021801230ac0088021051e065c57c80d707aa0df43d58985143205ec5fe884303e627142348bdb0052240c34a862d06f609fc18e803f07ae0fb441387a303ea0742014c76317020d843cf8af917b60df453c8bcf1092299c3b4894113210086004800713fe23ac09b8021001200441ea8007118a1c1c4ff81370096065c147861f15f208442fa8bdb00f230ac4c4828905520a740148903073e087c4c287ab11661a54260831d007e04d437b820b0e720432014c37d15ce18f2010cb95135900260cb828f000e17f46158ae7008a0044615800912fe04ac00382471fa2068c573869b051e00843518e7d019602ac2e48f950bfa41d403c84031fca3e04807802916621c1c4628843120607cc3c681ef0ede39ac4fd84470072088c552834b009a3b3449a816d04020b9411f84b104b61adc59680f905a203840f28873144e)) (q (ReplayFast.packedGroup 6 0x794132820f02ce3fb4183801b003e314c002829b0501006e58d84f90ca6089c01d86d507f60884069801b027e4234431905f0aea134c2fd800102961b1c0378ab90f1a20140e7858b0b2a145436781fd0c120c34193804d012e00743f4896c807702f437782371fa100a6615800500c1008e014803b0f5a00fc6158022807f050462c4023800a00ec00f87ab0f5227d46298835180e008c38586dd13e607ec42e83e8807730ac0028060805f2c6c0174029800a007c01d8adf003e00144d48c5311fa187438386df0d361f5c5ce80b50052314c38387d7016a11a401f8043008e118c3c0403f800a11a462987070fae02d456f869b11fa1b7c5ce897f135220d403085d30e9e140c6148a9709f603d4470803f087e0e3c5fd846c8053316401487ad0f561ea402185fb13ea10dc4ba402998a631642ba87070fae187425a88fd106a01842e9874f0a06308c6148a9711c201142fd87b3032610f438d80f311ce03bc03d8083036a134c014403b92fe26a462988fd008200ec3d587a9008627d421b83b9083625d46118c29158e2e3c3f580488077010456f897f1352314c47e88350e9e222c47088e51852011466e8b8f00b201145c78cdd15be25fc4d48c53106a00ec345836d02ee2fec52289548077284456f897f18a620d402b89f513b21ddc01d405988362b1c40b8c6517f605dc1f4836d0dba0fc402b403b80760f0a020cadf12fe314c47e883519d61c2c386804300ca1d3c472804117322e3c02b8ac713b22b041e189f5148e291421740579352314c47e8835102e31940a38bfb12b205dc4b0404795be25fc4d48c5311fa20d43d587a9008627d421b86dd12ea0c9c0448b99171e1fac1e180f3009225b451e811f0451011656f897f1352314c41a8975024204e40bb883f17f60e3c41b83c30d322564167402f98b2127c2e8802e80872b7c4bf8c5311fa20d43c689590786150c1e487eb0fd22dfa020c70d0e1633ac56f897f1352314c41a89750c8605dc36b889917f62a0c1c78274805f005c411401f9086001400f802f0956240c5bc87af0d1900be62c8041003e00bc0028af9061612d41ea85f512061c1c5bc8c2b17b6117c4d88791042a0df402c80930bc5010600f802f000a0c2c3838b791856117c4d88aa1031e0df41df85ce805f007c0b289ee803f06fc00f402d8e0e26c45508236803f007c62b802d0e06131a016c01f18ae00144bf8707120630ac4d8879102fa1d1a00fc1bf108612d462b8005005e012c62c80411856240c3838c5908d222c404b82490d362b9c4bf88d70e9a00b400f85f50d362b9c30e801307661e2c40483850ade089c1868ad515ea1024072844b025100b64188397005a05c45ae81c103aa06841e18533157a0c9a020c46912061c1c12480a511622b9c4bf80250db6290c52a8a5303420f0c4218bdb13b2010419380430ec2150447081bb157a1ab2021c14f16b900be0df8c2b005e1ea43d5837d18ae268c4bf8830806f066c01886f716ea0c6c162854502c60e02017c0051206210c346402998b213d401484ec805b25fc5638ad8804f20d42e9401b849630bc0ae40198f56288a007cc2b1086158a006c4d700c1002e42181f317b6263c4d3870b155a2b4a004c0050c3a12d45148060800f011c33d805700b603ca002c007000a0cec31281cb000a001c3238c570016189419d8c590012065c3b084bb12320e0a005c005000e0cec31281cb000a001c3238c5706761894501859718b2065c59a827d03b9002600280070c4a0cec2cb8566800b006c0028011025a065c00388fd00162e5434d889708ce231c3be88070302089c09b8575001222f45598669010624b2005c01b048600160028c57140627a2002c005000e189400581f90f91002e0058707000a001c1d38463003620d4060828f11fa089c00688eb13521f444c085ff06362aa427c400d844e1f5c34d8ae712ca1c9c04b80ac801700143838007074e118c00d81970c4a030414788fd001600340078c58801b1214066800d06860d1438d83bd03fe2c6c26d400f800e118c00283a70c4a2b7c060801b032e0a3c47e8707001625fc475804b096a20d43178c07029e05dc400859b19ba0f143158343068a15bc3b583bd05620a840b5815712c618c422e803f010627cc3de400b80960e9c25a87d70d362b9c39384cf0bde0c9c4bf80971102241c3158a7515ea10242b784830251002609d81330d36060c0c088bd0a8d001600281bf18ad00160028227003620d400380c1051e23f4004800b163626a43e885ff09f1002600d800f000a1c1c0038463044e20d4060828f11fa00bc34d839b15ce259439386f30f4e025c1098009088627ea007c011003600143b8824d044e001c0cb862511fa003c2ba8a7d12fe118c34d880707362b9c4358ab300322732007cfd1003600141138835000e030414788fd001e002c4d487d10bfe2c6c27c400f80221a6c0028c5910da006c82f87071cfa20841268e6b04b210e405086b3027620d4003827d0b923e0483a88fd1f2a180c6fb87d711f63f9410b839b08062b9c17289650e4e1adc04b82d100123b2c3e884b10bfe29c44fd80f90b2602bc7f684e110e6003c0c6401993be037a005c15b000d0026003839b08c60014113828f018217f44fd8108800b001462b81be800b001c13e801b032e1894060828f11fa) (q (ReplayFast.packedGroup 6 0x30ac00681c918b22f2c2728b0b189a315c231800703ae1e8459486250016084c00f400b989a02d4140829b1635000e626800718ae00747e88c2b016a004c0048097002239f46298ecd18a23ad4014884301d63bdc351812b137219940018c51108630ac0098009001629540e4400b98ae3134003801d1856118c62880291086008c013801b170631642ba800b18b2020c6158c4d08c6210c013860f1706005c003801d016a004c00480430852010452a875e801701f400b8463185602d438381fb05361bdc018802a80073f942428403002a2f1c5e585ff13f606b44b480c905a2000c58d8903004a1c2c39e4003989a315c0098c2b1086005453c81ad0022005c1008bcb0bfe41d45e384bb0756183c2018fe502561fbc77b84631fa202d473e84f9068e1d54587800b121e2c040f58e6b138a079422381fb09fa000c14d86e502ce3fb401b8307011e02f437782650afa00f40dc8193062900ae24f82fd1595009e62680b50232239c38381fa8047001c62b8c4d016a1214454401d816a186424488a88037313405a8c5708c600a462880f3023a046c4218b83002e314c0098009000e1214454860f003631642ba83d3093e13dc1f0802b01a206dc1e5401b908630ac5ed8469121e035c0e480271602293c5ff8bf5149a27144bf81fb0a7a0f0a009c013005200fa009c84318a1002645880131856001c62680b5090a002401a8009189a02d40098c2b18a200a4421801b12060074615870b1432022439e8944803b00945e38a170291006e009802918a2210c6268009090a02d4615801d14f22f1c5e584bb0bfe0ae4011822702c625fc022809b0eaa183c4878b01138a07ec14d8b5d189a118c05a80890a5e294400d81df01da1b0c162832700661452022c1bf18ad00d662988fd109e00345e58a03009100964218c2b12061be4003871718b215d44bf84bb0d362d74573805116e5008e009802918a230ac4218009003a2f2c2ff8095004606fc62b4023890a005c01a401d908600fa004c009002a2f746284015989a30ac62b815b0f4a005414d870703f500566268c57002a314405a84850136118c003801d033600c4450810101dd007662b84e518b2313423180b51636145c0a582df003a01f43c482b7118a008a00ecc5909ca313462b8463016a2c6c28b814b0c1e18641cd8575124603cc209811b07c100565ed8c508013121462680b5002630ac0038c5311fa213c00680090392009402440098026314c006884f11fa139462680b5185631642ba84a3002a004c2728c5300123164251800d109e0fa447e8007003a011418487e9008e071c0e1879715460a0c42f8c50808f1e74629800d109e0fa4004877711fa154c4e2881d05062c2442f81e70366011a00ec01309ca314c62c84a30aea313400387950039005658583af155a315c39e80148093285c50c8aad18ae1e340d3882e808f0b0c43b404598b215d400e8c4c808331642ba8083008a2f7456e80410121011662c8c57138602a4092404398b215d40a5804309ca028c27a404398b215d43aa849d00830bac37e402794f20fbc5e584bb0bfe015200ec00d109e02d4628802914ca009c62b801588c60052009cc4d00023142004c84f001a25b2003c33b000e262c6268c2b0026314c47e884f001a199c2e28c510eee003400280010a8625e41be8bcb10be2c5c46d800915461fac4e6400786761154229843d089e11144c58c4d0e0e2b9c481869b037e315c0208007008206fc62b8097005230ac222898b0026314c42785dd16ba00fc38b8042800f30ac62c8575003a1e94251849f0f222d7439e878f0c5617ec5728881158a001c4ef80de80871fe43db836880831b6404f40118022314201fcc2b12061be4365402f8b923e547c08fe5165a0864058840301c500a6628800518990096427800d140630ac0e4402398b215d40a581cd00ee0e1a00fc979001a007c25d8754803f1c5c50c81c880230044626401d800a3142006cc4d001a0014628401b816a118c078400d98a23414615800d005a315a006cc511a0a30ac4bc8c05189a25fc60385ff001a1eb43d4837d0eae20c43838ae708ea27dc4798acd075a10041178025120e0bb44528a7708ae18643078128801b341447e868c80131fa43fa874e800300040df8c56800330ac002801f18a600240008c59095623f45bc87af11a50006002801f18a6000441a897907aa2be4602837d13310026002801f00022e5462988fd001a039c3bf4003831203ea000cc2b003e008c1cf80290f5a1eac3d480010b6a17b4036830b0b2e314c33c85ef096a23f441a8b7906fa050424d83bf18b215dc029807f080a0e945ed8003012e22640428bb312d90006615897f000a00a43d5801f18a623f441a800918b20004002801f18a620d40048c59005212d42ba897f0f56006c002801f18a60a6c140401b80361d1a000c6b50e0e1d1c0008152803702d40174009800a00a43d487ab06fa25fc00f8c5311fa20d4234801b000a007c629883512fe00a43d580090e8d006e35a8707004a27dc5b588f3075900260118981000a004401487a90f560df45bc8ef7003e39f4629880b106a029c359882d0cca17247ca8e6b04b2095c35b844712fe1eb42f784b520ea100c0258fe50c063b2c0048485002e02d47c08201165a12c410c8b0f1d6a21cc27e82630dca) (ReplayFast.packedGroup 4 0x18a2000c002897f108600043a34005800630ac42185dc800700146264001800600046158707002600240038c5100520f9c4d888431856025c0e98c59039227ac2ff86db0f020c2c3524003800630ac0098c5110861d5a001c0110006240c383824915ce002c00c869b014a000461580130012025c0038c4d18a200a442183e7005a0e1405f89ad0e7a315c1868acf044e06040c2800d18a2210c4f5816f15c1003662c85750f16115c22487a7001a094c1b481c30331003636d86d90286314a005c01100061c1c7ca8001185639f46fb81310356004c0038c4d0b362e545cc8b8f0ace41d43128ef70016314475a884307ce26c4462874d001e00b458b88e510b603244bf89f71bce0c243ec8e6b1f02315c7e886650b5a033c010905f1d2223ec59681551fca00bc132809902ce3fb4201803b05de023a005c85510490006626800118a1000e628800b0c4a000c61588430059002e24280070016313405a801308b22b3c05f400b98a2002c0018c2b08a2004c1f18007001a31642ba84bb0c1a157a006c00b00063144615801307c612ec6268ac917ba00a4228843b016a001c4a5890f007227141cd860d162e1bf42af829b009e0f02005cc4d00023142001cc4d000e315c23180030c3a0e9c0eb400398ae0e6c0098003109e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000080080009000000000000880008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000080080009000000000000880008000000010200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000080080009000000000000880008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 103, 107, 156, 159, 175, 187, 205, 207, 219, 234, 243] 0x804000800a000080080009000000000000880008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
