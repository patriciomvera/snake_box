import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda19426845)) (.fork (leaf 0x114197) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd8daa248)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433849) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023fc78881)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c578a7)) (leaf 0x1ba2f45089d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe3dc024e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1da1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc9d8c240)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21d42a835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdedb624c)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61bc3584b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc2d7e23c)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x72064)) (.fork (leaf 0x19a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf8dea25a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1298a2)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619431843) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23bc738af)) (.fork (leaf 0xfa1d439855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdc5b124a)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1b435863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11d88a)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7)) (.fork (leaf 0x13623445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ce1a433863) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e42c839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe65c5388)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1a432863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d44e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc33857) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba372)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21a433865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10813d) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee19c1b827)) (.fork (leaf 0x115195) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b264)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d234464889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c2b847)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12589a)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21a432849) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c460881)) (.fork (leaf 0x15226444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17a2ec5a8b3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xe21bc35867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcbd9031e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x10a163) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xea1942a835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdfdb836e)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce39471863)) (.fork (leaf 0xf61ac2582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc4581300)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1181f7)) (.fork (leaf 0x1021f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123816)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x107607262)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xd619c31843) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd219c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x10d1ef)) (.fork (leaf 0xea1cc2a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdd5b324a)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1141df)) (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc0d7a2f2)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5702e)) (.fork (leaf 0x15626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce19c31847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c738c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xde1ac2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e003fe)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe2dbe24e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe21b435865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc7d8830e)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x18620c21803)) (.fork (leaf 0x15e27c4780f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeedd63aa)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10a60d264)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbe15c27847)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd9dac248)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10e1dd)) (.fork (leaf 0xe21a432849) (leaf 0x125643484))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023fc60881)) (.fork (leaf 0x15224444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17a2ec568ab)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c124e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcad8e240)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x11518f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d81b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d432835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdf5b736c)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc357f2fc)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x79072)) (.fork (leaf 0x19a2744688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12e82c)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1021f43d85d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe9dcc252)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c436851) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605408)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1121cb)) (.fork (leaf 0x1c61ac32863) (leaf 0x134838))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0xea1cc32855) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdcdb224a)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61b435863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbfd782ee)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x4e01c)) (.fork (leaf 0x15623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf5de4258)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc638a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a228448889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff260)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca19431825) (leaf 0x114621440))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c4e89b)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12789e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4888f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8cd)) (.fork (leaf 0xd219c32829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768dd)) (.fork (leaf 0x20220438841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61d439853) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15e2ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x109e0c264)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 23, 85, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c32863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422644a889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3945686d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdbdb024a)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbdd742e6)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x118629450))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe5dc4250)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3582f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x121892)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224446889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746688d)) (.fork (leaf 0xea1a432863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe05b9370)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11f80e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44888d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfbdf025c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb4d62234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd45a1246)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x10e195) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1328b4)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3346588d)) (.fork (leaf 0x1c61ac33863) (leaf 0x110619430))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62744d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1161ef)) (.fork (leaf 0xf21d432855) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12681c)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc35863) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e80c)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf7de825a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16626c49883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x105603262)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b432825) (leaf 0x115623444))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da394568a5)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe35bf24e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120810)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12b8a6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x10d197) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e264)) (leaf 0x1131c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1942a845)) (.fork (leaf 0x117197) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd95ab248)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1d21a433829) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x2023fc70881)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1622bc568ab)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe3dc037e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xca58d240)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x11318f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac31823) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfa1d432855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdf5b724c)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc357f23c)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x73066)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf95eb25a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c698cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb255d2b8)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021f43d875) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe95cb252)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x108a0f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2644a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xd619431823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdc5b1360)) (leaf 0x1de2fc578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbf57723a)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x87)) (.fork (leaf 0x19623445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf55e3258)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1be36c6b8d3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xde1ac3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1541a815)) (.fork (leaf 0x16228448889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be35c4f897)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc33837) (leaf 0x144858))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12781e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x11620c05803)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf225c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c32849) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x110a1f)) (.fork (leaf 0x2022043c841) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea15429845) (leaf 0xed5d3254)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e2644b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10960b414)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d236464889)) (.fork (leaf 0xd619c32863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdb5af24a)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20238460881)) (.fork (leaf 0x19226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1288a0)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3584f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x121812)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x10c163) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d432855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe05b924c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744888d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb4561234)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613425843) (leaf 0x123896)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1941a825)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10760740c)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 24 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xd619c31823) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x114a27)) (.fork (leaf 0x1ea1d439835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdd5b3364)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x116a2b)) (.fork (leaf 0xf61b43582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc157b2f4)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5d03a)) (.fork (leaf 0x1962ac45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf75e725a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c31827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738e3)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x131832)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda19422825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe2dbe37a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3a472865)) (.fork (leaf 0xe21b43584d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc8589310)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21a433829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc778bf)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b826)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61dc39853) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722d41c835)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x10218428821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12581a)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21c434865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e460881)) (.fork (leaf 0x19224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17e2ec578ab)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe45c1380)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43284d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x103163) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x145683286))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdfdb824c)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac3182b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc3d802fe)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfadee25c)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb355f2bc)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x112a23)) (.fork (leaf 0x1021f43d83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c436831) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd2d9e33a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xea1cc32835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdcdb2362)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101df)) (.fork (leaf 0xda1ac3184b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc05792f0)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4f01e)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12d82a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c7250)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1035ff3fc)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0xd219422825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba36c4e89b)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc39857) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a433865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x109e0c416)) (leaf 0x38c3986b0ce18e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac32863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722844c889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439855) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdbdb035e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11d80a)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x85)) (.fork (leaf 0x11e23445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf45e1258)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e434839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21bc3384f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1540e815)) (.fork (leaf 0x16224446889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xd219431825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639471863)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfbdf03de)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x139842))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xb5563234)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12a8a4)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x10f195) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c31843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61cc35863)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21d432835) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12689c)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023846e8a1)) (.fork (leaf 0xde1ac3182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11e88c)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf85e925a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x102a03) (leaf 0x14785e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x129822)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xde19c2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3945a8a5)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe35bf37c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x120890)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x15222414809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0xf21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd85a9248)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xba15426845)) (.fork (leaf 0x110197) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ae0e41a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fce31887909fe31b0c3984fef89a20b2c1954fed8d1e1a444d84feb93421f9c47788c69fd31f9c477880c9fcf04844cb4fe5991e0b346484fe398de3e746384fe1838226627efc997023a396c0914fdd80fa01d27edc3111cca0c627ecc6f914521bda789cad915b63ee6044899c9f672d7c7cd8b609f6b2dec5be8fc39f861b1c0bf89a29f8705f44cc4fbf972e2e647ddc1a90dae26627dbcb891f462e2a7e2c6250196266a7eacb4b16922c744f38b1e9e232ccc07e8b349faf3f5c5a28b33166a3f2c7eb8fcf1f822d147888af316062c547eb8fc11f9a2d147888b4716562cb458e8b1f16222c047ea8af09f972c1c4f28b089e232cd45998ae913b22baa7ebcfd71e223f045828fcf15ee3f2c5738fc715ae3f147db8fbb1f7e3f0c7da8fb31c5a38ac5334fb39f6629d27dacfb515053f0e7e18a8c9f7f3efc54d4fbb9f762aaa7dbcfb715753f167e28ac89e233f047e78fcd1f8e3f2458c8b1b160e2c245818af315ea2ba45758ae315a22b0c7888fbd1f722a8c5528a9f15263c4c5484f1195662ab455781091e213f5e7e08fcf1f9a2cbc5988b1d163e3f4c58a8b0315ea3f565708ad913a22b6a7e9cb1f163a2c1c4f08b089fa33f445478f9715213f467dc8a929e23199c4cb4fc195f23e8457d4fcf9f9a3f2c5724fcd9f9a3f3c7e08fbd1f722ad455b8aaf15462a9454f8a931e222a427e7cfc915893f367e38ad29f973f2c7e48fc5158d3f2e7e38ad49f932af47cf8abe9f8f2b2c7cc8acc9f8b3edc7e08ab89f6f3eec7db8aa89f773efc7dd8a989f7f3f0c7df8a8a9f873f0c7e28e2b1c5229927e2cfb314e53f0e7da8a809f833edc7de8aa69f6f3eec7db8a969f773efc7dd8a889f7f3efc7e08e291c4e298a7e0cfb314e13efe7da8a7e9f7b3edc7dc8a949f6f3eec7db8a869f773eec7de8e271c4a29827decfb314dd3eee7da8a7c9f733edc5428fb91f76388c7108a5c9f773ecc5354fb99f6a29e27dbcfb71f7238947118a5e9f733ecc5364fb794f63ed64c88a769f6726345344fb18012289c0054faf801228940054fad8012288c0054fab801228840054fa98012285c0054fa7801227f40054fa5800a27040034fa3800a26fc0034fa1800a26f40034f9f800a26ec0034f9d800226e40014f9b800226dc0014f99800226d40014f97800226cc0014f959326263c4d64f93932226344d54f91931e264c4d44f8f931a26444d34f8d8016262c0044f8b801626240044f898016261c0044f87801626140044f858016260c0044f83801626040044f81801625fc0044f7f92f6002a7bec97900153dee4ba800a9ef325b40054f7792d6002a7bac91f00153dce44f800a9ee322740054f6f9016001a7b6c809000d3dae40380069ed320140034f679006001a7b2c801000d3d8e3ff80069ec31f840014f5f8fbe000a7aec7dd00053d6e3ed80029eb31f640014f578fae000a7aac7d300153d4e3e8800a9ea31f3c0054f4f8d9a001a7a6c6cb000d3d2e36480069e931aac0014f478d52000a7a2c6a700053d0e35280029e83183c0034f3f8c1a001a79ec60b000d3cee30480069e73181c0034f378c0a001a79ac5df00053cce2ee80029e63176c0014f2f8bb2000a796c5d5000d3cae2e980069e5317440034f278b9e001a792c5cd000d3c8e2e580069e4317240034f1f8b8e001a78ec59b00053c6e2cc80029e33165c0014f178b2a000a78ac59300053c4e2c880029e23163c0014f0f800e16340024f0d800e162c0024f0b800e16240024f09800e161c0024f07800e16140024f05800e160c0024f03800616040004f01800615fc0004eff800615f40004efd800615ec0004efb800615e40004ef9800615dc0004ef7801215d40054ef5801215cc0054ef38ade0022778c56d00113bbe2b480089ddb159c0044eeb8aca0022774c56300113b9e2a880089dcb153c0044ee38a9a0022770c54b00113b7e27480089dbb139c0044edb89ca002276cc40700113b5e20280089dab100c0044ed388020022768c3ff00113b3e17080049d9b0b7c0024ecb85ba0012764c2db00093b1e16c80049d8b0b5c0024ec385aa0012760c2d300093afe16880049d7b0b3c0024ebb8552000275cc2a700013ade15280009d6b0a8c0004eb385420022758c29f00113abe14e80089d5b0a6c0044eab85320022754c29700113a9e14a80089d4b0a4c0044ea3833a0012750c19b00093a7e0cc80049d3b065c0024e9b832a001274cc19300093a5e0c880049d2b063c0024e93831a0012748c18b00093a3e0ab80009d1b05540004e8b82a60002744c15100013a1e0a780009d0b02d40024e8381660012740c0b1000939fe05780049cfb02b40024e7b8156001273cc0a9000939de05380049ceb02940024e7381460012738c073000139be03880009cdb01bc0004e6b80d60012734c0690009399e03380049ccb01940024e6380c60012730c0610009397e02f80049cbb01740024e5b80b6001272cc0590009395e01980009cab00c40004e53805e0002728c02d0001393e01580009c9b00a40004e4b804e0002724c0250001391e0028023000d39160028021000d390e002801f000d3906002801d000d38fe002801b000d38f60028019000d38ee0008017000538e60008015000538de0008013000538d60008011000538ce000800f000538c6000800d0005) (ReplayFast.packedGroup 6 0x476657480a115d5475e5a48b4b0d3e1a647ca51d580fe01d28e9c99d06be0ab41c450e9933e212c87451d19332070474981c4a39f3e847c951cd858a0bbc15551cb8b521bea8e4c5e90ee1471e6d384871b51471630985a30b39470e7e180a1040d47064cc915b1e961cba8dfc35d06a63e4a8dec20f040e025c7c98223043e26ba8ddc545236a46e68b791b7812e3e4a8dac17322e146ce10682071d2a3ffa8d8ce731cee07ba8d7ce851cfe07ba7fac4d11fe946b68cd89a0a35714244d251a9932e18c48d3c7bb0ce1469681f8f93008a423a8d1c3b31d820ee28d0c2cb08c1467e1f9919d80960caa7ddcfbb0dba266a8cdc9510a3626928ccc9970cea3ce48cbc6811f29465610a821704363e4c1a79185135d464e18c8fdb134211342228ecd1d3a3e4a8c8c4bb098626ba8c7c653132946363ce80f0a31741447c9803b01ed4626290821b03e1461e0bc8206a30b12ec1a88318a307085c0ad81f4a30311cc23a8f92a2ff03040618f8ea2fb108c2108f8ea2f70fd419a4f39932e19d479c8670a2f340fc18951778a2a103c2865175918626828b9c86d133d45c610b820ea2df081c1068e9522db08647c9516b8f3a1e844ca83e3010e03b28b4c26304da1e1a8b3c69b0d3a26c28b2c8f111da23ac4778f950d2a1a5c4d851639b4e23cc6d4516190e2267a8afc1ef139a07ca8aec2f30961456e3958998a2b312cc50784aca2af11ac4f78464a1970d8486551558a7e1432821d0430959454e35086a3136145463a5874f1361453e4cc90f109b242e419581c11d7e45367498f92a1232114848514b93361b643ad8786a293257c83e89a2a1df1574877879d1335451e2ae899f1336188c3ce86d30f7e1e228a2c80f1f2145064cf88432281450e6fa85491bed45064078868a1d7266c3ce90eaa27f267c30e884510d142ce859899ca2571344895513d93461344258513b8f3a1e1a89cc85b10b23e52875c99b0da618543dd8788a233446487551378a520e0289ac9ed038d44ce47a88f7136144464489110a2632f345ef512f982a087460b512d8d061a14870512b85960cda894c125132d449e4cd86d30f1d449620b912389a212aa890c915221d3cbe7978f431f21447e20b84d30955447639a86d10d5e1bda88dc2571335446643d899ea22f122c4d751158db2444e35a86aca2231f144be51039062440a887c4ab143612ba86bc4d121ad443679b8f3f0ced442e6eb8fab1bb144263ce87b304ae266a883cd33079234d2882cda71b5223e447d8f94a2071a144505101824e265a851c79d214543fe1b08508a1fb265c4ea8120a1f7341468d50f99ad63ea46b650ed9bf243b287bca130a1543d683289a2a1e7266c311878aa1e3136419750ef8aba266c30a86d3212542c68588e02a1db42c470050eb933e185c874c83b10d942ee85d899ca1cf23b447589b0a1cb185c32750e38da21b1483d50e192b6255c4d850df91ca268a86cd0d90ced437642190aca1b726543ce86150c9d43665178678a1a70aec86950d7881612aa86ac95b0f8225f2869c7e913413d3e37a8f4f0de543464d188e114b62392867c4d10661433630885e0a197145428350c989b20cc2863c5190a1143162f18f90a1871d4435650c18a32142285fc4e3030d42f64cf862310d942ee1c28a03070d42e64cc84d920e142de39b873b136142d66d384771b5142ce6f6852b1bdd42c66fe8fad1bfd42ae8558996a15f13444d150ad8eba1d6c7c850a79082429a855c671146a19ca84fd09f132942a64ca879d0c2a1932853c83f1f2142960e58998a147266c3d98256a1431cac521872ca13f193451a864aa13b1bcc52186f0a13705ec26981cca13326543ce9084a12f09544cd509588ce28242344f5f9ebe3e42849c7bb0f1142464218f90a11f0ccc503832ea11b3eb42a9508b82c61afc4d0508984ba266a843c507134942164ca887b0c461932841c40b0961420617482e51f1d41fe4d08445089a3a742398f92a0fb26640bd84d31fc1416e176905aa0f73e6c3ab86b30d5941e60bd8460a0ef05bc1085075878e0f0c7c950738da24152838c1c5133141be4a6890f12ed41b63d287ad136141ae4a98380a0d325044d25067932a021c13180f0a0cb22c44598f90a0c726943ab8a4b1f2222c44a1506192be269282fc6511329417632a8994a0b70bac7c750598a7a415e04c8206a0ab1b1445986aca0a726643998a410e5d4146095812d1f25413e29f809d040d41364fd8770a09714fc281504991de2312823c36d06d63e3a822c21113e20832821c415115e2682820c36906ce3e3a81fc339067e3e4a81ece1f1c5d3f8e7f18c7aa0773f8c63c50399fc631da81bcfe318e940d67f18c729f6f3edc5ca50339f6e2e4a818cfb7172140be7db8b8ea05b3edc5c64fb59f6a2e1a815cfb5170940a67da8b82a04f3ed45c050259f6a2dfa7d9cfb316d5408e7d98b68a0433ecc5b3501f9f662d9280ecfb316c5406e7eb8b5aa0333f0458150179f822c0280acfc115fd404e7e08afca0233f345704fc79f8e2b42807cfc7159d3f267e48ac29f7b3f245604fd195663f447de8aa4a01b3f44550500b93261fe2804c9930bf5401e4c785eaa00b264c2e05003932616fa800c9930b793ffe4c881809ffb26340b24ffb931a022a7fcc99100a93fde4cb809f07e604727fac2e70969)) (q (ReplayFast.packedGroup 6 0x4cae6e684db1b9d4ca64ce8d5307ca3552993cf99013201d2992cf9b034605d40ac53239f3201ec03a521793361eec90b5209929e26844a9920908994c864d1853b242147367ce91cca3971ce48e5531f9f3202e404c8074a63b485c4cd51ff929e47fa865d0cb134947167cb91c4a2273e6c889531b9f32027403a51659f3201d28b8c16f22e1459e47588ed22ce4592888cf9900fa0d8c03a4fb19f62444286acfb121a94c667e987c6a62f26941b7904aa62b266c131825c9fd33e947f45313934a253c455893aa0ab3e6c82a50739f3641ca988c3b914120eea8eac0c71f32026c1b191d4a61f0ef44eb83b6a61b267c4348a3b10e143f687e9128a21b44344cb50e39166438a985c78913354c267d080b6a60f1cbc4cc53058e662662981c50b13494c0628189a4a5ff11844d152fd9f4e1f5297dc73113314be61c0899ca5ef3e743f152f59f562482979c8c513414bc647089a2a5df23a44d152ed91c6268a7d6cfad12dd4bae7d2880ca5d3237c4d152e791ce268a972cfaf0ad54b8e0788994a5c319344ca52df8c96265296ec64f13294b6e3c5899aa5b31e1c4cd4fff9f863ffa96bcf9d05554b5605089930bf140260509008a5a73e7c2eb52d190e2267a967c869133d4b36435899ea59711144d052c99f360562963c37f13394b161c1899ca5870e144ce52c18712267295fcfa908114af61c3899ca5773e8c36752b99f3201d295bc0eb13294ad607a8994a56703b44ca52b181de2652957c0f313294ab67cb8034a557071c4cc52a990de267a953cfa505c54a9622689a0a547110c4d052a18892268294fc44713414a7622589a0a537118c4d1529988d6268a94bc46913454a5623389a2a5273e8c0cf52919f5613aa947c1c313314a367cf806ca5173e6c356528990ce267a943c8c713414a1646489a0a507232c4d052819f5e25da93fc93d134949f64a089a4a4f73ec44be52799272269293bc78d133549d646089a0a4e7250c4d25271927e2692937c93b134949b608f8996a4d704744cb52698a0a2692933c2591335499612d899aa4c719dc4cb52619f32178292fc67b132d49763388996a4b719e44cb52598f1e266a92bc675132d49563c4899aa4a31e144cd51f19f6215c2929c47908fa26ba918c9a11212466c8ba5021a04248c45a98b5516962d247ea925324622d4c7ea8b4916962d543438997166a2ce459191f1160e3f145845253932a04cc4cb8b3316722c8c8f88fcb960e2c247e3c635133d48c69188fc7166a2ccc7e58fc71666494c918925123e22c94585901323b23c4c8078fbd23de403454e89c5153d494e7e38b332462265458f8b2324a247c27e5cb1d16463f2c8f85251960e02fc584524f84fe097a89ccd33227234d2926c99b0f0e291c3c5524b93361e748a55249877241d41e283c103aa07644d7524785de0bc47c75245934615144d1817b2341490e4cc81a302ea3f82920c9950b5e436a91fc99f10ce29448b95213933e484c2584ffb9f723fea91ecbc70e7a2f2291dc4131f1d48e67d8855b0ae1426e7358e5f213548de09189969fe3266439a8ff0a383266482991c10e723e5291ac32b065e0afc7348f92a3df47bc5584fc79f8e2cf2859d0b31be548ce8598df0a4633f1c59f4f139e262b728ecd1d915d9465610c82171f260acc8ca8318a45f027c1448206a45b07c44f581f4a45733841a08ce2a4533f4c1fc866f023d489e4cf887b228221a44088f90a44b0bcc43452239f4a3e4a910cc551fa6314a90fcc231802302290ec99501da2774075521b8f761e1290ccf9d06be473290bc6310f0948563cc8786a4270bcc4335211859611aa907c31913860c52906ce891d0e3f82905c2b70701482615b899ca40f106c902c4d323f9480e0e48998a40325344a489b0a3ff26844a9899d056e11128fec4b3141a12aa8fdc9a1056e14a422251f993420acc2398448a3ef265407a89c301e147d64d082b70a2a11128f9c09f203715141034f11842a083a7e9cfd31e220a3c3df89989e231f0c4cb4fd38506266a7e0d08b22bd3f3e1eb899c9f9b16e41984fd79342103c25f8444a02f11944d151a189be468280ccf970b393ece4cb8fe713ae049a7dac3c5078226ba7dbcce1069a338a7e8cfad13b60e442a951eda3da3f447db8fb520462de47d99019202e3f5c7e68fcf1f822d6c5a48b5d160e3f4c7888b09160e2d2c5a48ad915b6035431e89949e232b8457a8f1116122c1c5a58b4915d22bac07c8659132d3c465818af116022c5c5958f111681405e80b8b1120363f545935019a0363f5480c8b2b16863f5c5ae4fd19f7e2e8a8f6cba517653f267df8ba0a047408c7e48fc7168647b480c8b2c9f932d647e38b3d16662cd45ab8b4b13d22d227e3d1ed16522c9c7e991f1a02a2c328f6d015202e2c4a80ad01523da47c47e38fc923de3f428f8cf1315bd47b68ec8aeea3df47bc8f68997155e16e455651ef93322abc0298aaca3db2ab40288aaea3d731847d38c62a3d332747d28c9ea3cf32ac1798caca3cb357c1fa8d60a3c7478c4d08dc3121a37128f1cdc309823712859d0b31bde466c6f650b3a1662682808ce0f1f5e38428f0ce171f62386280cd017162e40648ec8fcf15e5405e80b91e11e2640428f0d1d915e13efe5cb8fbf13361b745cc51df843207c48eec0851339476e60a8239182d) (q (ReplayFast.packedGroup 6 0x136c25753e98a2a4fa2a1cc99d056a0f0c96054378eba508ca0f90aca86b269429f90c6a867494452292daa863169480c542f842e05bc9f6542d8dc21b7c7c8542b8142027c92e5429934226c48738905250d509e13e825ea84b447c4cc54238db61b647c854219332414c39d873721c1507e2d39018a83b3f4c050925ca83705dc96454198626280418b54178432025c1055415921a3f6a7a0cf3b1e82498aa09c6d9222550464d09283250a1f9c35d8f94a81f4a147b59174a81b21d443c90e6a81722944538f90a8131f9497b5407a3361454938540584d626baa01ce631cce4abaa00c53f0a9249e29ffc1cf03aa41d29fed3251f1d4fee47788f11f294fe60d38fbb22754fde996840b082e26849fac94f24dd4fce27993e8a7e33f4c13e92daa7df274c95e53ed841e276c1085135933244d483853eb8a324fa68cd926ea7cf12b44f984b4a477104491d53e584ee0a2c4d753e38f6e1e5498553e1855a4b5a9efc2c925ad4f764d2851923554f6e4ce851900fe4be2863d0c713494f6615792d6a7af05d496453d5810e4be29e9c829105e45d28abd15713454f4604e807b22c9466e8cd852b1341410e4519043097e26829e7c03903564ab29e6ca2b132a00f49e392b32797021c4ce53c9915622b47c853c787ca26729e2cd3d1a7e441c6938d091a254f0e4cd86d30f3249da9e0c99b0dc218e492853bf897e102c7fa506f934611c429892989f5f21e47d787ad20dd4ef64ca92b5139e4ac29ddc4bf05ce12c29dcc9a30a8a05e497f53b79b0e36729dacd871b313c4e6bd8d571e254ece69b8d46a7634d0c69453af9a1e34a29d6cd0f1a454eae6738cfca753479c66853a7997a33428f4ccbd19ad47ae8f591e8a74b306c61753a3983630d2999d33118094cee5f88c04a06b2fc4605501da03a2f7a818cbcd17c93efe7df8bc0a06f2ea45e053419f7e2eea9a2cba917754d269a393491a714d1e9a193471a494d0e9a193451a214d0e99f934319fd4cfe99f934119d14cfe8f3933f19a5479e8f39037206240d464251e7a3ce32fa81bd339206e4cec6235339a66e4ce46185337a66a4cdc60e5335a6624cd46035331a6624ccc5f95331a03a4cc45f0501da04a40745e750259f7e40945de4fdd9f3238dc8208fdc9f7f40b47df8baaa42b069c4cd81ad24294e867198e311f2e012c8408034a20721fc7d49102a73f0fd444a539d9f32030403e8074a737266c37087bb0c5a1e12861c6df114e3e6c36286b72185433642085e71f321d642fb90cca22b3e6c456875b22294e663e68602a72f226c2e25395913617c29c9c91b0ff94e4648d85c2a71f259c3f7538d92e6225a9c5c9730ff54e264b985fea70f25c42f6538592e222129c1c29101194e061fe80d2a1670ff402b501189c606d28f1c561030940562af8166a043408480a51d9a0422ce48ec91e316a140b6810902d20222cea885d10b21654d2e9a590b2a69f442c9a7537fa6964d3a9becda51b694dee6d18db4a6f336946d953779b4636ca9bacd811b254dce6c08d90a6e3353c7de536f9a62350a9b6cd2f1a854dae6988d40a6d334bc6a053679a0a34729b2cd071a354d8e66e8cf2a6c3337c679535f99be33d29aed01f19913f967f28cc89fc730ec7f1535b987a3f8a99ecc3d26794d666088c24a6af304c613535597d22ff2811cbeb17fd47b68f68bd8a02b2ce48165021a0424054587502196162c9281ece07207940ae702903ca067381c7054fc99c0a382a9a9d353178547b69a991ed178940be8178baca6a74d4c7e49033205640848118b76a6a740bc5d85351a05e2eba81ece09207942c66fd90b0a16737ac859534f9bd242ca919cde724654d366f29232a2173704885534b9b7e442a8f7cdbd23dd47966dd91eea01b36e48064fbd9aba3ef2807cd5b201d43e66ac90f923ca359287cd0f91ae14d2669093479a1a4d1667d934399ca4d06667933fa3ce32ea80fcc8b203d3f96646901ea04f32248135029990e40a28f4cc832061479e81a91e723d232047f28c92a3d347a465051e7a3ce32ba7f1cc4f1fc54cf66288fe2a077313481d5221989640ea81ccc49207147ae6229036a06b4cec81a91eb1886488462b51eba3d6319299dcc2d2673306499bcc03266b2fbc999cbdd26632f2c80ecbb9204b3efc5d3502d969e47627dfd1e31f7e40b48128b71169a40727dfcfbf1735478e59b901196162c82809ca9f2025478654e9012a07b40f48f090111c2947868f08e1ca07b40f48f190111c25478e8f08e1aa217442c6ea91e31b95442e8858ddea3df47bc6e991e31b9147be8858ddca01b40346e891e31b8d40368858dda9f7b3ef48f28d689f7b43e46ba500fa01e47946b3500fa1f235ca789cf1323ca358a789d0f91add407e80f8f131fca326a789d1e91951407e8f38cb6a04f409c80f8fe51931407e8f48ca6a04f479c65a5029a052409c7f28c96a04f47a46525029a3ce32ca818d03120523f9464a5029a3d2328a818d1e719613f8e7f190312442317a818d1eb18d940ee81d903124423172818d1eb18d540e681c90312442316a818d1eb18d140de81b903124423162818d1eb18cd40be817903120422dd4814502f9f7e2e7a8ecd1d9205e409c80f8b72a3b33efc5ce5013a0264764789900f1f7a40348f7532f8b6200f44ca532d883a268c20a88a91341) (ReplayFast.packedGroup 6 0x54c4a8bd3c707ea4b429a0cd3d26e6352c9bb900f26fe560c8588d8d2a2a367c8768daf23ca4d32849c63121253abe7578ea520e1532643f888113614cae4cd8623249951c6a38932b299151c64d0932b1b424df4aa39470a4b3185492c54b9a3c22ed44ca94b9163e4d044cc923d22614ca699593292a2e33c46818ceb28ed524e9959492ab174caca38534ba6564d2a9b8d32926e13c4ea8b93291e254036995900ca1f34ca487c5351a3c24d428f5d48123d5479e8f094812026479c66b5029a90240a299bd1e120264cdc61a5027a902409a9aed48126b940be8f0902e9f7f404c8f08fbea6a747849a95343a02652048f093431a454ea680991e129024ea2999d1e120264cca99ad1e120264cd29a3d013290247849a3533fa0264784a40933f19f9562680991e126814ce68f090132671561e80991e1266e30ba80ed1e120264072812d1e120264092816d1e1202640b2810d1e120264082998d1e120264cc46055355aa264d52811d51320454ec68f0948120264ec29bfd32b26fd442e995910aa69f4cac9a751efa65647ba8f2d32b23c94dd6a8b9374a6e7545c9b9500fa652403a7ded3291aa23ef2ac2d5171af9560ea8b8d7eab03186c30f8f90a1a7434c4ce557f82f24b22abec99b04fe4c52abdc99f0c5621149445579834206947c7521ba436266aabbc9a32aeb05ec1075573835e06c47c75571896227dc25a556fa25e3082ab6c9971e1216d48cc556b90ba49caaaed1cb0b521ce4aae55698eea1dcc7ca556787ea223c16583b2aacb54dc95f89aeaac7134c0bb8fe0aac33b1c7c9555f8df6557651e86f4a51f4a3c4f990a4aab713640d584aaaab300e495955579fa608327f2c3cb079a26ba99ec33f00760c5a81dd4812652545c9958c01225e4cec60f93a3187240ec99e90271fca33149b18cd921f633bc9b48d0326e2345c9b98d2b26ee34f49bf8d4b2162403ca8a8d7f21da36349a68d9f1b5e4792aaac99d010e14a4963555396961a1c5a451d9933a342c88391d8aaa302842a4820caa9f422c35e81f4aa9b050c0a09190aa97228c9fd9284aa93266c0d3827d24c9551e6d78db122c6365c6cd55458b46550e3d586f2aa83369ca848da8aa7f266c13f80bd24cd54f680991e1204a44c480e923d176d54ee2568a1d095d54e6189953786760cf44d755358432085c8d29533a07e0b0419a5531932a4ac44e692aeaa5f020410c81f4aa5b266413e952b82f6480aa94c27d2111549e9158ceeaa4b48ac6755523a6563684a63937d269e4794a90d0b12a3f4d348769514aa3b23cc24189a2aa370fd419555198f3a021c4ca51ed859a45eaa89d1e1174a544c8f655179aee4cb46bc51e196da422c5b75013a0264cbc8f055159c1a40f2a89d02f26a5544631785b7283d543e4d182cb2a1b134497f550b808200dc95651a1a342268aa84c90312023e52a83c3dd07ce26baa82d3c7261950e685d94391f25540e1fa888f0779540631785b7203153fe16183c3261d53f65a5813316915376a6e92e6a9f71f948ba54f9818a4b3aa7bc62b0c5e3e42a7acfb92579517e4ca86810b56517ca79ca3125b953c634186851361517ea2f8994a9df134c25b54ed9336069c1429096a9d7242ca7354e992121af484e54e789822682a72c999009a266426f817b034a3f82a71c2c725ad53861f2899ca9bf02749ce50a1a1422662a41c091290553767b492e8a9b71a2c34489b0a9b30a144cb54d7a5fe4a5c1618ea11f2551de6808d191a5651daa6ac3471f25534e0479482a9a301f498f54cf897226baa3fc99b04fa51faa66c7351f29532e39b9306a2af0e3c1c69156a99336849be9471298f36bc6d890b51b2a366aa62cbc703b62f22a61cceb1a0153065e88bd3297f48f45db9344a97b131c29192e4a3b3344c7eacd271a7540868108fd523b152ee01e85af256552e68f0803d202552de67594b599823352a59cbc70e922f22a58cda7120636a2a57d2e31cc24aca85dc99d01060f1c85d54ad9a660f3c69a54ab9346405c5039296a95336246cd54a7932e027c93554a59f9240aaa51cbc70e8e2f22a50c5170a19527e0968996a93b051c7c9549b85924bfaa4cc0932611525e6858d12a92b2f1c3a18bc8a927268c6cb90b526ee367c6d79470a923257c2a389a2a8df11c4a375477a6de4f149b88d4b26e6403ca3b548f850a4144094548d96962d24a45c14502963e4aa44d28b1f21521e68b94859a5634f2a41c0772571520663e944718fd51fe0d39096a8fb134425a547b84fe425aa3cc6b71f213c9e3798f270df151de9bb8d7f28e251d66c694739b3e36ba7e7cfcf1f2551c69bf91e521624d347e490ed205551be23789aea8db1b4436a8f90a8d72fd4604546989a65152a33c5a71f2151962f39260a8c7168480c5461a4be28cc92b545f8b561a048c7545d932e19fc2fa9262a8b7269428c9268a8b317dc9305457899612daa2ac1a70955514e0d3945189b212aaa1ec79d287946b629691aca89f48bc7948fc325d13ca62a2817b245d466e8cd899c9e5b3cb479492dca89b265433f85e920bd50464d093fb2821512e4d086bd121a4a12893c799224d51263cc94230f21511e15c899ca88b21dc43e90e69e573a0473e92ae9e4b268494293fb1e4a3cac3785443841627b410654419f2250b480c543f8f3250f63698790a877)))) (q (q (ReplayFast.packedGroup 6 0x12a4251899921a643ac3ce92552bb2265aaebc9312bad58be1dc8a05076d58b64ce92c1139e4b12b15d5bd09e213fcb10562982ea081ab0fd5bd0aba13c427f961f125658844ca8efd1df244eab10c99d07c6021c961513b9336508c89d561fab7a157427884ff2c3e26740439620ac3f26544cd879d0b462674b1292c1288e587ab06cefd1df258344cd5627809e43c2b12c99d07ca27fc97080892589588e9e392ceac430f8c961561f856e580eb0189a0aa6b0fd44479535132d587616682cb2c37268c9778a4125d958664cb9617813e0ee2aded5bd133958564cd81a313321e749265613932e2664af4d5e92c23266402384d9065e39ac85c55fb808a43f2aebd24d2bad4656a0c803b2329575eaeb8998abc70cbc19984db059a4ba2b07c0451f2558363cc942325b15746ae88998ac074bcc51e9282ac1313449dd84b1121a45d4845957e9eaf00ec8bcc2e722f157c60ad821722bd57867cf8f94ab7b267c2ae899b09fa13dcade95e1094657c431889972bf23d5cb0455f1abc2128cade855d133613c427e95f12bc256f42aa85592c060f041e284a3133e15744cd85550ab213f427b879d2c1a266cb0786d313320a2402184cd1f6a578cafd560f93361e7492a8fd3013e083410a84cb1f6958364cb90ef2bbe266474384cd1f6a4f947885603932a0f8c01d95ff09963ed2af8d5f12c05582e4d082b72325582696495f51d3641d2b03c7f525ed58164a78944ac0741d44cd8f5725923a6ca198fd327d957c63aa95f120e958064d78fa921cd57fe4ca814704d24adaafece8727d957ee9ff90a4abc71b4c0ba8998abc35784ade855d0aaa156427884fd09ee0b9caf155f98c4618eca4f95e6abef22aca0455f5841e275410555f3809e265a955c9992556271c90155f182b64b2474a81eeabdf234446655ed933e188caf5c87b259d57a6027914ea813203ca0455e7932a00ec1f192aeabcb0f8cad550d39f7612c2752c34b135d578e4cf899b2bc63a9425881a31d12266437195db03da1e84aef92552bb2265aaedc99b0eaa1e649264ea59d1a12c2af1d5e31d1a12c2af1c99b133e18e47cd86371f2218c44cb863b0c4656dc25881a31d12266437195d92bc6265c4ca83c3133e24d43aa8ea503de3ed410b907520a2576c40790d3132a265c7c990511cca397ca9850d3a1a6267c4079409059a5732869d2cb21a60dd497b92af059a396419855e3a78649dc3d081ec9d5339647d94eb184da07b2aedc35907c6564601d8312abb33f4caec55e1ab7a267c2ae899b0aaa156427884fd09ee126c24995e125920f14ac88ef71d4a576ca1986230c7618c44ca89972b4a3ac474c8ea920ea39747d94eb184f2266c9018fb30da649dc3d0815b1d624ef2ac8c3c1078a4642758ce5920e9576eaed8eb12b21576e7e992030f7657644cb4ea58eaa3c4410a8ea503e157767318e592555570e3d0879d256e00ec4ca4ed59daa3b6c4d755e19d0e5784743899f13361d543cc816b20ea12ecae195dd2bb557860f781ed1d5a12ec7da55df93364c944cc86d3212557763118994a9f726847c893c929f5576e4cd87550f324934aeb8998abab4f1c97c54038c4618eca014f5782d641d2aecc09f040d4ad6311863b293e4ad2aebce87264956f6ade849309360ddc1bd899f0aba266c2aa855909e213f427b95192bae266c7dc899f010e4262aebc4bf097626844868087132a56ecaeb899f0aba266c7dc95191342021c4ca8623126a24c449595d91f8605d40bc899913461b4c92a87bd0f6a574c94192e725da1c147ab95d52abd576604389950aaa156427e84f72592078c1079147133209dc7da55d7a1e64cac7e9899902ea266496492031fc2422c72e8f931d960f541e8958f135e4cbc0eb86f0abab168c85655d3932a511482f928122cd574602195cf85123f82ae1cfb5028e570c92693251331570e4cd86230c7618c44cb8fb52b86266c72c8043277a26647568ea50da614fc106809f132e1eec3c88631133d570e7d98fd304f6570aae6c99f06620cd48bd89c9247e572e3188996ab7b15744cd95bd2a32266c7dc899f010e26542d79084a13326542d79098ab93136c26892e8ab8f228c4af8944a93f188c318949f1329571672e9202ab7b267c2ae84f109fa13dc17395bcab874f0c4cc55c1813e49b2adfd0f326563f4c83855bd86ee0dec18c8fdb1d963e4cadd8087132956ee4cd86232b761d540ad9325042e05ac4cc81f325921b8cac895bcab77266c3ce92d9249a3eecadd8998ab7b1e8492a55bb82b605a496455b99fce39d493555b78c724242ad8d5b11fbe56d68d18f929f8f02fc7e38996ab6718aca2c55b1932e04ac04a9236a5634acc73d92b0a99726643dc94caa8af12e4a2b504ba0962692ad7c3f323a7027c1d953ef86be0ab49f791d2a32f19fc8cb506b929e41acad6c2b7134156ae15b84bf062156a60f68e9b03e1569e1588318ab4b04bc09889aeab47056c0b692c8ab430d7c16493e0ab3f3b3c7c9559d897e268435e890d0de5566e3dd943ea22302748885599921a0b9c25755979fa609fc93153dd932a186482f51fb934212fc8fd5595934a565421193dcab2b269428c9302a7bb41049ee5593a04240b4a7e8b32ab233f4c107558f861e283418b5477933a51dc963558d933a021caaa852928ef284497c5531a1fa) (q (ReplayFast.packedGroup 6 0x39e4b5056a393363a0473a96a183e21e84b4954999c8a390c71e916d29315a7e7228e4316962d24a468137132a554c4cb569d9c9a3e3aaa3c9a11b0636246d0937d26fe42c4a8a90ed269a551c8f2568f9cf65a3ab4dcce106b6338ab4ccce306ae33829d9d3b31e25547e1d08d1ea76f362c6d0952326fa360c9bf93b7216236c4a8f569786c22672b4ac8211971547e8f2951ead2749547e9820cad23267caf6914590224512b47ce8103dd4c0e4d29269142a4c0ab21c999034e590ab46c1330d322652b45d5eb13295a264d1847502e652aaac9d5930c4e2c248108b351666554c05e8b1d2059564e4ca8b1f1f8e2c24ac956878b5e1ecc37956859d963e4ab41cc09183d550e2d79542ad03268c2699295141258eab3fd17f132959f6294808703ed59ee4ca8b1f2b2551d6ac19474a68343ec68193691a2e4dc46959340a5a34b444cf55eb933e189caf552d1a5a228dc9445499a0a252628b6c21722d959e64ca80bd20cd59de28c850caceb4bfc7619296ace720e441e8f90ace30d9c15682e529c559be4d0894f2a95595e0d88e3105da00e4b2b566d80720c42b35c12f0262494c8285669933e18c4b2f54cf897a533ab33c2e71fdd59968a08f90acc70d8429f9176acc349944ef9096acbf267c41d888f247d59761988a05065d436686c8996a7b30b141af93d8acb726543d59650acb309fc10d8535013e0832b2bcf8f22fe4ab2b2ac6d52ca7168c80c5651932a21ec2d792dcac9f4f1c43d958eac9b1b548e251878a8a461aae9c0c72ba5592613682632127424c4cd51179b4e36a48e39116aad33054ab48c169d1b0c544ff8312ac8f126c2499070a32b12fc8ca55df9cca39a495b520ba78e482c4ce55d381364ae2b00c0b901763e3aaf0c477091a268c7c988f92bc1584e1ef89aeac134f1c8b9564bab063632addc09f2c5d590e26c8fe0a7974f2cb1255bd933e450496788112159587eb0f95bd09e213fcb10563f810e2672b1cc2b11f25587eb0f95bd0aba266c27884fd09ee13fc4ca96392c7e24acb2195bb1d123a1c3ce908b2c9622dc48689072c11592e0af899b132a1e74744899f0c4645d4b259612ab7713f4278899f2c3e265427f84f70aba266cade963f125624dc3118f9b0eba489cb2189312c7256ecb0084ff09ee13f42ae899b2b7a2654278899f2c3e58e4b1f8931125624dc31193251332590cae98fb92c8a2672ae9d5d32afe05e4371879d2bbe4954aec8996aba7266c4ca899f0c464c944cc89a32ba6591c74686e30f3a577c92a95d9132d591e4ca899f1336188c7cd875d244e0b9c96484b11f8640fc4cd89952c8e3e4c4cf84a1092626744ff879d22f23964af195df07e6265ab00c2e7207e58047dc92c4ac03580424d8319062a1e74b245601932a267c4cd86231f361d74913903f05ce4c944cc92c92afe3f0c4d188f32ba60c6418a93c7217a0fd4af18e591f264a9c19484b0ac13267c2ae899b0c4615542ac84fd09ee0b9cb0484b1134613642658999228e1b4c1078f1124aa086c3de87b52c01592e36d85a30de5592699793c725c1574e4cd89950c4624343ce86d324aa1ef43da95d2ac8f0ac44ce564593fe4b0ab21c9a102be47ec4ce564189b24eeab1fc9952c7e59044ca879d133559064cf899b0c4649349928998ac7f267c4cd89950c461e7496d8fd31d0e083c0f1899d258a27fc961563d9346134c97f5637a32e496ab1dc9a309a64a5ab0ac48111e6268ab1cc99f1336265431189352c725854743879d02be493496d89a113323f4c45189a309a6558c94b920309023a74b1d561f933e15744cd84f109fa13dcb0f89352c6e265431196152c723a1c3ce924d25b626647e9815f1342228c4d184d32ac64a5c97f92031d3a3b0cb1dce5d1f2558e64ca89352c7226847eb82b7133958e64cf899b0c465854451957f13454e6e31c86371f2158c693589dd24d9506e0d1941aac4b4f1c96155d7933618e4b0655c5a11649d2b1bd61f126a267c2ae84fd09ee58dcae295d702be26844519624ac6f13f4b1b855d2c62587c49a84f109ee4e6c0bc89a3114626847eb82b713394e6e4cf939b132e57649e05637a64a2662b12c9a31d0e267c4cd86d32866485c7e991f3132d575e4cd86390c6e4f240af89a0ac6b13449dd55c59336571431c86372792057c4d055c5ab8a228c0af89a0ab8b26647438e891336268c269929725fe3a747618f9328663f4cae2920cac63587c49a8933133e15744cd84f109fa13dcb1881a31d1a126c4cc96350c6e4934aed94331d623f4c7dc95d7040d58d69e491f5133958c6b0f84f109fa55fc4d188a313423f5c15b899cabaf0284930561f89fe267cade855d1336587c27886232c422652b15c4db09a2268c4af92eeac3f56f42ae84f109fe587cb1595d72c62584aaebd62b132a267cb0f95bd0aba266c27884fd09ee13fcaeb899b132a1e747439635125650cc96c8fd302be422c94386e92c4a4b0c0f1820eac6b057cb0155d78f3a577c4cb95d71d1a3eecaec9254abaf267c4cd879d2bbe265c964957f2bae268c9648fc313364bb4166930f0fea42b492693251331584e4cd89950f3a3e6c4cf9091288e584ca238fb92589584e17392c1278e4b3c8b9905f1eb242b41fa90f3249a3f4c3309612ac674f1c9605631ac5626542ae899b09fa13dc0d18e8d0936) (ReplayFast.packedGroup 6 0x3e4abe8ce8f040d5f3e1d98a1107695f1ebe39278af9b3404be5d1d92b095f2697c8e7f258140e69a99038a3d74d4c8f55221a6a648829add35326b53f8e9a98fe2a7534d4c9d4533fa6a64cfabe3ca4b24e55f164a394f0af8726747c9907505624af2be0c61710f621cabdfd1ad24e55ef604b83b6af770f8c4ce57b9a47612fc25b57b79b2a268c80f8d9f28e24df46c4958b1b0a458c6d7532193460b2c9908e9725fd5e6e4cd855d2f355ed64898fb0af670d944ce57b193361b7c90b57af9cde081abd6c17b08d95eae7378e7107655ea6b6085b71fc15e9e26c910ea8eb330466d97a526be340c9b28d1726d234acb638d3d26ee5b84a3a958aaf4b336ca9357a3934a20ec93c57a18c2a1e6c3c8532386da026c991579f8a5207b2bced1ad129e07b2a8ed6152a3a3e4aba7c5b72e9d5e6e4cd954913be51fabcccbc70e9a2f22bcbd12f183d5e566c18d88a4eb131425f9274af27144c97252f193464ba452b92f0af234d4c6ca89a3206a307c6199039198233546758d011a26349c69d9585203e367c9be933b274a47ac9d393ab275a4ecc6c58d9b1b62479488590b1294a43b4919900d29ab36ac6d691631b0a4ed2af0cda71b5223ecaf04fb799c2338c7db94d4af1f267cade875b27355e3637d978b945a1be2bb8d0552ee24a2abc4c7950f3e26c2bc3c7552b355e1613f820d1d2a081abc1c9a32a1a1344bc0ce9725315dfe4d08fd7097e5deabbec21703e55dee74e92a4aeef5c24ad452dfad5a4b7cb859776aef317dc92e5777ae12499aa4cc08129315dd66ca93bf1b055dce13f8206aa1b54344d1577193463f0ca86576f915a444ab57c0932d5d5db681f90c8ac7b268c0bd963caed7086c10a89aeaed3024c8805767842e05ccafa5765866a272419857638eae1d647c8576189be5d7e027832aa7174e2c3f6575d932a098cb5ec99502565af2badd03f0661584e1f49612aeb35c8493c5757933209f40d3907caeab4fb410b91b8a6a73104b848c3ea6eb4dd49a99753177d4d4e9a98bd4aea72f1c5e48bb713f22ed2ba8ccf919ee0d944ce55e19b4e57846d4574f8c3e50c2ba6d3c929115d2e93a974994ae45d2ba3d1ad25855d1634686931f295d0e26d84aaae8307b475681ee9e673ccc7a48f90ae7f46b4277927caaff106cabf573d89b61344973573ba78e589476392f8ae73020c95b8e83257941e64d1853d20f1518e4089462a8fb105ca3e4fddac023f72b9bc9a125e6293494257358c5218b47c857339f2645b40429731ad625accb5f9308a343268c8d084df0596286494d572fa47a2f42b96cd9511ba365ab95c257133551eea3d899aae53267cb85909125115c9e30a8790ae3f16a4b8f57258e6a1ae437c56c1ad8201444cb5723810e07b2b90c36513395c7e791955eae3b07cc4e981f4ae3707440ec9074ae33267c41d888f25115c5e4ce92bd13a64b02b8ac52725c9446e4cd911b13c64992b89c4db221d4c0e4d2851726054d5e9ab8c01181940a64d0894f22e9560e1b2923eab3f4b7479f92e0a413098c12f55299336069ca9451ffae0e4b62a9cd1912a71466e4a7919b23fe48244d08e9d086e4b1c741959ea6e34dc4ac14fbd9f7a560a9b9cfbd26e540e681c9028a6eb4d4c5eb5583ab064dd280fd5831b1d409e8139481203e332ab88d027198d5c3e8138cc4a01f3534807570d9f8e18644cb570b9f8e18d44cb570984da1ecc4ca57079f8e18cc4cb55e3a11e578aa6bd4d71345523e05e948ea29f58448a756d79e0e5b5ab82c995025a58049575703a48e3e3c91d93d8aa97552c4d0568b81865a2a9eac99d0a524f52b10d1ad2c415c068d69620aaef46b4b10525993361eec92c549192be5244abb55118daa5442ab6cf072ad9558e0d19562adff18543db868324ad50963698fbb2849512e25f944aa24f449c4cd53e3a7c6266a8b2c363013a01fc8b253cf85da4f3a7eece311fb9538e17794e2ace3107cb3856fd85d61064ad0564d8b6e5932ad9c83d2b6557de42195f6abc3123caf056fb88220d7c15791ccacc359844cd541b8836506a947d28f133152f61f094bca86750cc4cd56f98ea21acc36c928aa00f3ee480356f7a88e263c3f554c1a98240de9a89036adeb265c0499236ade73f0c13f8210ade3257c9395129932e44a44f1926cad9f0b9c8c892e52d9d5bbe26589aeaddb106420d8f8eadd71d5493756e989961354b6e56e7a2fa4b5ab72c95f20d15b8e25f84aca9c71064a7156e19a96403ab6bd6d713415b7e02692acadbb099413089aeadb7265401c92aeadb316bc9978310adaf4fec35d92f2adab1adc94556d384fa05d410856d1934623bc3f992ecad9f54dc18c56cd84fe4112b65c26303e15b2695789df256d3f1606380c91f1d3f1e7e38fc513295b1e9b89372ad8b458c4d156c3ad325a6c4d756c180a616e44cc5101932e48dc4e49100ad7f39cc73b81f0ad7b265404091f6a1f334ecac2d5851a9243e2b51ce451c7a49547e9809322dd5a868ee96a12d455aee7228e3d22da024ca2156b991fa36a2b5bcbc703ba2f22b52ce8704255a8eb5196a4ad6b04dc3438996ad6739fc74281f0ad6339ec74081f0ad5f391471e827f22dd5ab64ca905f1452463aa66c73929995aae0258332ad53134c4d156a7a78e267415b92c6ad4b391471e916d012e4c22b50c99b1d0a))) (q (ReplayFast.packedGroup 6 0x36dc818879d18024c6c408886310c23c6465c92e11a8a3ee480385ef271240248d49515185247547c7971302be0914bcf55159ece34d441d8d1f1a165c8467b8f6519c633345ed8bed26aa4dd45f38bf926ae44bc6068c2126b64d749b190fb26d224dc6f08df71e1a3c244d191051b2a30dc910970f19b233bc68193411a2e361469588ef1a7a5874b7098051f7a2ed49bb8bbf26fe2f448588be32a2a5ffc8768c33269a40e48f28cc11b5e33546cf8ceb2f9a407a98dc79d0b463e5c80c964d2d824c6c4cb96fb04fe47547fb82532e254c6e92a87230e3a5372818c99d21223d94173899b1a8a30acb7d8f97097e338c7b38d35199a40c44fb931b23aa48ec7c793bb02be4b2426d9790a6373f2c79a884313363c3478489a3220a3d9c69a8f6519c612fc84882e71856267441d8d45199a40c42ab855b17b62fb49aa902d26a24dd45f38bf926ae3f8c2d182b728da48f46fb8d951f4a265c59985b72a025444aa9886319723efc9ae8bd126c62f8c5fa8c0f243e30dc910931b29ba3f0c3af8761271240248558fd327da45b410b821b042a5fbcbf28fdb2cba0f6cb7757919f865372818cbdb17da4d54816935126ea2f9c5fc93571fc636dc41d899d2df63e5c91e912f1a3e342cb908cf71bee5c4c8ea8ba5132e3f1ca609511226240c465c8bf7206a4d74607921f183e4d8c61b8c3321f6488481c93692e1e3304bd28cd51802340c6758d171a0234ac8ec8d3d201e3ef4bc85713a47655cc256531b9b6e3e5c4ce852910863cd4a3689371bc25c8426d95712476475403f899726363514a888cb92e1e336467793411b0a10d40f697132e125c2c1208f7924a95c4e11f9712a91f4eb49d9581ba2da3e4c04281f4b03b26747b589a307c65f8cc03c9a111de580a7b6c3bb13b60ef27b2cf651eda586a7b7d07506c20e2a824d04913416056817937517b62f9c8118bfb26ae3f8c606956f186e4884813902d302a40e461997ff1ede267cc03981d1f965ffc8168fa5268a2ed4c0d8b331f8e40944ca948d291e606c7e3980b1329523e4d28755133609f4a17581da47a44c2c03cfcb17b640b47d28997166a48f48989345219240945da899516962d24b4f82890276013c7c9816f300e26943aa899b09b2069c0e68e9f27d9606ec0d902d268a2ed402797ff1f4a1d544cd83f3013e607429f98072f0a523c4ca581d813e0fccbff87551336013c1448fa509b2069cc0e97ff0eae13643aa899b1f4a605c0b7817524e60fcc0278fa52e4242444ce8f9705ce43c4195833f058a604c7c95817affe1d544cd81a70eae13641f9804f051207349f698171d3e3e4c7359273212216dc8e282f321e160764ca948f02de41dc74f81ccb0372694c03980b13296066162832ab00f40b49a2980717693dbe7b78bc922624d145da871b0e225372c08cc15044a305ac0bce3d22d95ffe5f6912f17ea5a0ac0acbdb2e2260547b589a32ffe605cc088994b02f26844779602b02b48f48984f6f8e021bfca6e4f679ece3dbcb0d58139f1e01e4ae95811933a603e1f197e2b01b3c34784908b02c24bcc9fd89a0a1933f2c4cb8b3529fa4092c05cf6b1e1a268c784980b2c364fec4d084bf081e40b49a28bb509b20b9c25a85590aaa4eec0dc81bd03763e9429f965d067e0cf419d91bcb0173f2c8169345176a3e941668f690a7e13641739805166640945a58b49291a052c0a6816f301606ec0de90c93002580c19e83f1081e12fc25a85552379602e17384d93016103c50f98092505602e26c93bb2c05602626284aeafff40b49a28bb51f8e601c7e3902d268a2ed4bff82cd07e6013cc005807b00e0b34c02c3f3009e6002c03c9a31e1a3c24b0d93fb1342103c25f899f300e1c7c3888f0d13463c24b0d93fb134212fc20784d905ce55c4c02580789b20b9c9dd94dd2ae227d4393980593365fae31197eaa5ef3e44b3992f6b00714fc917580189b20b9c19557ff9a8a267c6f089a51bee3c3478489a3220a3654b0d93fb1ede3db46c28d3519c64d846668cd919de36dc9399341ae4220ec67b8d1f1a164d02bfecfcb021603e459a8b4920495fee0af9324a98745b49f653659bee3c3478489a3220a3654939972119ee342c6819365199a36dc66a94c31bc234649b596c726ee4dfc858951521da4d348f28daf1b3e592cb708d3d1a5a342c6894fc79f96265c5999553204959ee8b68210a05b3f2c816967a9f972c1c5848fcb1f8e265abcbcbf718125e5a7b5cf631ed6586a87fc53f21fd5dce04f9772aff35c3c66c57f7ab4a43f2bfac55d2cc6580a863c53f06c214648438a1f218d5a864cd90ad126e1d6c37096031f2e266c29f8517133e26749cd966306c25bec91f96a12c3e0fd47c7809d07655fce3a887531f215fc62079302afdf40fc1169536afdb05840f7502da05a4084aa98b34afd71e7492a5511902254427d6c9a311ee586c7b38faca7330afc1f88334a5ab069ca134f798f76266a973d0df149e4b9a79dcf3b1ef24b544b2939912d15fa615b899cafcf39847348314afcb397c72c8314afc7267415b958ca3f3268415991f913d64a92bf0c9a11f260ad483f51d38a8a474aa18c62128615f7e16585452b5d4c461e3809526215f764cd879b24995f6e4cd8755249946fe67091bf19c55f6604f97ceafaf40e460f8c32afab0d7c7c757d39d3e) (q (ReplayFast.packedGroup 6 0x152429e9272afeb3054bfa8c169e27465cab685b526a728cc92f579581260842a49cfa1207d417e7d08f94b05f42ecc17905eb06f00dcc1b4fcba7663f2c8838d08afcf2d24b4f97e71f25529685890ed294951d682391cca9ab268c6ca8d9b29a94d369a690eca2871354a9b52a98c2e223c9545751aea2450ca3a57b7a2865edaa38d143203e51c4a4997949f975d447e58bdb26a63c4ca40901323c24d246a35547a286551a81dd751228640eaa91d1432a454ca6ba89143265152e67e58bdb297154f65ed8fcb2a79562e8a1958aa7575d449d551e797b63f2c9a991e6a66f3f2c5ed9336a6cf5d449b350fbaea243ea7dfcfcb1f7d4d0eba88fcb17b64d4c9a153a99f962f6c9d453339f962f6c99953359f962f6c99a5347aea22f6c7e59353268d56267e59588a6733f2c5ed9338ab0f3f2c5ed9586a03b3f2c5ed901ca04b3f2c81250219f964082898cbdb22614cc65ed8fcb26614d565ed9354aa272f6ca898be917fd4ec6ba88bdb1f964d4c9d850b1a28642c2876d14321d960feba88d00b07b2f6c5f3583b97b62f8ac1cd7511a0560de01f92acb06b268c36188f125cd60ce31192ceb063024c936582fa9c20c42c16c16b25914cfe5ed97511f96333499f5521a2864d3ca905509aa3a3e84a84582ba35a6094a3b541d82e6085c8da941d04154ede1278253276e13448fe5829b04a5e72c13d07513396096043899cb047547494d58218a8a58f2c0fd71b240547165ed8fcb174a4072c09c22f135d605e99d93a3a74640e2b75c9a5129e5baac05c3f5111e0ed27bcc15f2f3d42aebd992bcaf2349c452c9758af9b3a0c7349684aa2b0fc48f8531b82f64fb29dbc41b083245fa90fcc0f243d4d967e9824b25b55c6e9ff971b1f696056a1687bb0f214fa628a89a5235a4fa452d9270a177417c515905ca543269493e928121c15fd611b82331f2555be6008c0d2add6076c0e899e9faf266c92a8fd72fe94a9695289eb25415ed67e193ecae5f45b4916502389965daabfac7bb132d6076c0e899ca093592c6cf581db03a431c4d250cb934a103c4d2853f21953eb699783109faf5764bb99254acdb0f8cb365655934223bc941581d9ed66074b2a899d1346601c15b8529097e3f5c8458fad209223e4952840f24e5412682489a31ed66074b2a899d2c360b343f987f12fea49ca818d4f10f525942b50c99b04fe3f1493354c187c65302bfad7f52d413eb6477890911993f5e4d18f6b1ece3d94c0e90492caa26747eb88ef24e65fd47d64fd79ed660744ce89a3300e0adc2948fd724e54d064d082b71fad3eb64778fe9059a1fcc3f896a0acab3dac4d19807097e5952bf2d3a7301b4e948f55655a09260747b589a31f4a49cc28b96552c360b343f987f10a7e6034b2a981d24e63dac3ae899d2fea266ac06c2e7133a0d84bfa95af1336265c3ad939b285a424cb84980d1c7a38fcbf2580d9f4a45b4b99980d03e55f9615b8f93207e3f6cbf293c706660fd48b95655b03a49cc4d18f0d1e124fec47c899d081e268415b9654a73b02741b1939ca09360749398f6b13461d544cd855d133a598c3b59048acab14549524f358c4221ec40892ccaba70b9ca9b89af09960cd2a6ec4cb1f69537e15b8318b03b210c4d1981d2ec60b9c7cb875513362674b908f6b300e12fcb7d94df132a18843d585a329ba136cab884132476574cb908843303a5d8c3aa899b1e6a3e5c4d18f6b300e537c4ca87ab0b461884a36950110c21db497055d3932e09fc7e295d31fee3ee4b6092e110c25952a6ec84313466074bb1899d1ed6601cb7d8f970eaa266ca6e8fc31f5a3f2ca6e9721108660743aa899b2ec63e5c4d18f6b300e537c58e902d26a2267417389950b461eac31096fb097e0adc5ed8fa521164d044d18f6b02be601a9a0d703268240c4811886117c64b84b978fb92ba6265c59995531f7d3eb67d68fcb2e42210cc0e875513365d8c7cb89a31ed6601ca6f8b1d205a4d444ca85a30f5618844ce96fb097e0adc1738bdb1f4a4d04818886125c23ee43b495d32046265c5998be32aa63efcb974fada4763e3cab992c8a68326542d1862110f6544497089971f72574a811cf6519c6210cc0e97632e421d544cd8f9713463dacc0394df132a33346158b1d205a4d449ba8bdb17ce408c5fd93571fc63004606956f186e48848139363133a0b9c6a285a30f5618846db96fb097e0adc49b8de11ece34d46fb8f0d1e1244146ca8fa5197240c4b87886119b24b8496e8cef1f721d949a095d31f5a36144cb88ef119a241c48297b529e1537e4ce96fb097e0adc1738fa507c6537c85d923b1f1e55cc9dd84db29ba3f0c964815d1f2640fca60c03b063540c67e186212c9a59544cb96c1013e0fcc13f96f322523fdc74097e71f8a3e4c0d784131d364b22c0ecf6b13466074c039031303a2c7441d8d1f2e4233dc49b8f430eb630ac6008ccd1b6e2e946a28f671a6a342c7b28ce317b62fb49aa902d26a24dd45f38bf926ae3f8c8978c0d184230dc910902726c643ec9b48de11ed637dc4d194c117c65ffcc0a8c33267640e49d2971123d633646618cef26ca33546818d8519d6345c47788cd1a0234ac48491d91a7a32e4ac2900f274e407c7de93ab291e4eda818c99521223cd4421883b133a5bec17385a30c423e5c25f946d247a2c7481693511e1a) (ReplayFast.packedGroup 6 0x145c934503db0fe6346666922b31a142c6858903cb28f14fc823850ca4b349644cd533798024cdaca2d22126b5650e3dd86df285a5cd4bbc4f139e0e3c4a807cd3b201d65061b0945ab1c726643dd98e2b27f5c4466c548799de521ac9ed17d28e964ee17b82f524395226a169488a813502ca048f90a2a72d2c8a98b48b273567c7ca51558a320d848aa58e9b22e60e4c7458e7ad8e639ac9bd83d31d1585e29f9616b26b3354c068cc2b26739b48be502b8a7e628ab5ed70b0c625af44cb4fc99f9240aac98d3fb2c3564be4cd87550f364caa860c361218164b64cb89a3306a223c9738f1328ba4feac95cb4b2e8a2d22c94c73f0e8226c2c93c6b11f294966810902d166a2c7c3cd9258b24b40849a2592399b26486677983ca8e33364677983926d251c2c4dc519010e07c2788c2731e2151c666a983d316e34aca384ecf9d9e45b4c4d8f929d9f3b3c15f83b4b23f60dc7c7591d808a4a32c3fd91730fd633e5f68bf5206a633ac8dcd2d1a7964665f69335225e6032c57d76b06aa62babf7d7ef045654da82cc28920b1604e60a8c1723b6604ac5dcd1331754d9e35d92baae732654b9c899c9fbb38dc71c8fdca04f21ec4cf56579c6a38ccb2b535ba6b6409a7f1cfe3204d4d769ad935ca0673f8c9ae50b1a16240ca7e4d0b11f9160e6c1c9366b22f60e468c583db072345a9bad3753079488661c9220b0772f4cc1d58f1b1e226928c6d7092319618ec31899aa5534aa44cf5847ae16611ac10d82113455e46bc889a4a18f431c4d255f387ea223caf9832eae9f1b84ba757878c625e1ab6bcf0b2dad4fbe9f7899ca7e74cb49f95915ae1209bac89c2f3102564469968424b0db02ecc3650bba1762652a18c81128614d96b839364a5cf4b9c4d14f359e6a267a991c0b92645425684a89a2b21f5b047e9810124ad558eab18998adff5bfc4cb4ffda1163ff28f5c2cd13261fda801d6c120053cceb6089930b754006b609000a0170b348054f1b9e363cca9d2d3a523d557ee4cb812d2bf564362da9256b21701ec98f58df96962d24c6f948ca5af0af496b4fe7a0a23f9a993c07f264d642604f9442b20f268c97392ef12c6470aac3d58723d562ee69e8d273175641666c8ceeb20760c481f5901810a4c22c7fc7a30f2e439ac39d8731b4d61f6b638d3d30f960c64cb96b5306163f60f0820eb1f7081c73b820ea4f7258493d58f99fa609fc92858f7983e4e8ac7acc012f2d62bec57916cb1e7422c0f64f13932e3c2478950399f4a45b299bd337207163c628a904124d163be9c887c8b1db14fcc2d58eb8c3a18847c85353932e465c9a99198b1d34da469596c71a7a639eb7094739b2a268c4d08d8322c651ca9a4c7c5269163968989034a74b4ccc89793a4b1c716dc8ad54a59b3636bc6d591e5201a52927a6cf4d232d48ce8f29232b11f09341035487b072521cb704fd59faa403a771c0a124c560fe676983e9dd33ba477189aea96f52dcc4758e182e63e4a876cb4b02762d22919d10b201a42c4919903321da40f2c3cc13d30f162d6c5a8996b1af635c8f551cf9b4e36a4882848f091a473ac6fcfa52e8958c6b188996b1bb55b47ca587b982a305cab48229044a488aa91cd9f2a464df46c48d8522c661eac6dd01f1b3d636699792e0a00b5b0480258d7b13e4e92c6acecd1f25634e65c8ccd24566182c68ccd5316d633e8978c1eb19b13c40f6584db09a265ac65d70704a64942c64cfa31f25631e13b8f10a8e334f468996e11a4e3ef487c9470b18b30dc91058c39b4e54746d45897aed6625aa0ed76728395a167359684b1832f44c1d58bfa82e40faad3c3392b4d62f6bb581f0b1775b8469d964b2b0a551ac5cc097042562de675983eb16b0a247fb58b39d6626bac58cfed27f5629660f98a4b15f0d3cbb558ada68a44c2c55ce771d0a58bac54c3f522c155f64cd80bd2af9629e19c92a6b14b335461990391981628e0ba922eb0e761cc6d458a1a2622fdac4fd1312675627683a91b6b1373a5c10553aba46643b2bf2d7e5275562666618cd4b12f3ee49165895a6766032c49cd27312333acc47d83f1a255496a92983eb11b0afc19c8332b1173f4c8dc58899a4e43e28dbc3bd07720afc8db5887986640e2c42cf93207e4a9ac41d13117ee3022c40c09f2f0961fe695936f278a5b1cc3ed6e126ee592c6cf987b9b5e4794a905879827e26ba7fcd6c11ff161de16292d6b0eb1a1c95f558ba96e60fa99cd33923d551ce9bb964b28e6562ac39c48d091e3e4ac38cda72a1236a2c37c7350d721bda9e7c04901764f3aa4ec141293951d6a3a8f8eb0db00e49d05631813e58c2c35c16b207d5e4e13583e92f2561a6ad4918ab0cf02f4131924eb0cb414488054638b66518ac31c7bb2436292492a53a9a75248ac9d55861a74e4eaac2fd631132d617660a8229182d49ee3de927ab0b750bc8dc58599f4a46e2c2bc0931f2561560af92c8a3e7114c8f95849a1f66122952d2a5134147067f889991f2a16d48e0579584325e52c29c2212885614613a826124c9613e4d186c311f64b9ac26d5a51f65612e39c85a90de94bae47c92eab0934da4b6358478c46185ca3d8996b08b468c8b754b7999a32e491594b6b08747bca905841a2da082aa52d10b24665292a92cccd19863354a925349912649ea8f0c2150421404ebb593eca903))))) (q (q (q (ReplayFast.packedGroup 6 0x2224a23976b259a6884179973334b66a02cd3c997009e0fccd329a4b2c3e491cd39832b058a5804cd3995f1f1e3f9ca858fd32eee3e4ad42d95f1fc16a0e4cc84d92e363ed485c834b09525972d40c34b2cb969fea239476b4fb267415a9a20b4f7266c93b91ff1fa63eca8a6c07f010a587c82d4e6b9cd64532c57c217043262bc1a883591f2569e6bb39a779f2640fc1609764b4eb4f1c4ce90752c8a4b048ee9638b4e765b4b168ecb1d825d92d38c3432ed569be92692db1fa6453ad36c3c3057e540a987c6bd20513af675e930eb4d739f4d2359a9813a025ccd45a698dc612c2d30c095013669827eec09b1fb9699ed3283c734c1699604d8fdcb4c75f248c95a61ac3e3e3ad2fc94f34b95d7e1f9975eb4bb20ecae354eba9d612c2d2cda591335696e7e9804722e23e4ad2cd42d242d57267e99a4ca4671b14a4454d59b2a362c6cd94d51b6248cabfad6a324aa3f4c7eb809f1f865a4c10b97f52bc601147c9984533c643a4ae45a11b4222692cefc99909b2013ccef5a578a7e56bad2aca0b0659694e8409876a39b10848e64e739cfe39cc1dc4e759d0639d41dc5a519f1e4204d27d5792dbd59164ce96452589691e4ce8e852c8a691ad26cfc3040d692e7218e3d012a41d41dc5a499ce639e49625a479d0a39f49625a458e7a074c4cc54f79f2253dca0f5a43878e02540959308b4835b047f75a3f856e0e2ad1ed02d26a22efcc6098f4b4773a7494d5a3993460b2420c9820aa434794a905a378b5e242437e58e99b0663a2d1ac75324c168ce4cc942f09b226749218175008e4fb483a916d05625c5ad18c0a1013e46a2d17cd9511aa365ad16c4cd095d55d68b69574b4576314c338c28ab0f3004ac359c1a4766702bc5c32d141e0ccacead0b70da66754bc4978ab3ab1b4c85b99d4b45338c482092b980fe4ae2cdccbc7179248f44cc94c53371689e7518e97041148be0b7922ea5573a4474c92aab44b152404f91a2b44726944af97a2b4435c841e1962cb43f3a4c74f8208b43b011c89a5a1b8c46267ad0cc9a50aba516aa9fc99b04c654fad0bcbed180244bcc4a5335a05a4d445df98c1268a44c4c678bed266a44bc9d15a15aae6619ad09c5ad2abd684629e9086b41f46041609298b41b508ccac5a0b87e63fbad04d0ad28016166c2c8f94b2cb50bccf19964b40f4514be0501b82f6406ad02d95d2e61680e3dd943cb3fb0584cfe92a2b403604c1a191dab3ff4164a2158abb1560832bbdd77b25953afe75f9626b3fb3a8474b81ccb3f70cbc75fcebf065565463ce9950b3f3188c9fc59f7859a0caaccccfd3333167d619c965cb3e7228c4d156ada32e5ab2cf8d0ad24dd67be299820eb3c70ce4cf159edacce268acf5d0fb26d15e4e2aa97929d4b14bc10d820cafdf0ce419f97eeafeb0cf4c57509b82de3e4aabac08f288541668b683492ed541e6144804f09b2268c83c82c7058205ec82c957532be45b40e6909b03b2423c1f7976aa3b7305460b91db2fea08bc1a48ea4b3d352ccbcc8f94b3cf0c0cb2e59e58f321af437c57efb32a5fbacf1c2bf066967867e9985eb3bf0a2492159239a7a34ac6669922b3bb0c2c186921cb3b70d1494859cba05e52fcc60902d33962efacecc7390ded675e2d1974ca07340e49f659d5af121beace9c2c11f256746aa28f90b39f54dc8c88318b39b5c3cc3e59cb976e43ac58f59c98a865452ce3d2571e7262c2b98d16d2e623e4aca5c9973062652ace1c5453385671610081f2b3870b2cbd659c1aff63e3acddc79d33755c9e3ce9726b37f0a248a4563b934605ecb1d59bdb2be3e3c026907cb377560496c59b983a63e4a82bc28920ad66de7e9827d335566d6023832ea3c309dc8f059b3828605247c959b187ea42f2c3eccc12f4a336cc1e935f1a5660e49b7987cb35f45b4aa759ad9d3a07aabbbd77724ed66ae3ce8615261566a6b0f9246b34f265c027879923fe62d2cd2c9a109621314ba4d74924e9668e10f9536b3433e4c81f8047066d667e144907cb33b267c4478631247d657e0d5995eb3373a5c75092aab3333f0c38f8fe0a53b4a2ca09908b2539665e3cc8eb0b32b08d41188f92b32705bc1095991974a52fa990c9a30a764c82cc7c997009e0a24cb4598d920a26c2cc5cdb723c96626040918cb30f05c4b1d56b9ad72369acc2c6390c6e5022cc1c9a10d7223c49434ec59d7a3b14198573181025cc2cc0c4c522e965fe1d383a1065565f6b60965cb16323ac47698b0b2f714dca8a5979ad82013c92e5487a8e65c3ca435977859a0cc2abac53d2ae965d63cc97f325b15a0e5fa9683310d5e4e2619792a97f40dcc6094bf307565ce1fa914eb2e34194b034fe7932e47447f3595b8aba02f4cad5769932e04acbb4596f921a12d2caec21732b965b675e8ec52ec965ae9e78f8eb2d3265c1f99630b2cf3eec2555965a372658e0239961867e5972cafc1a31f1d65760b0915eb2b7069c1429208b2b31d543cc9954b2af49c452d926eb2ab4b6451c9276a3ff094c8ff59538f36654631192d8a07b60e481e594f983e4882994d70f3245521e66c9486aea333649af90fb19825d4466a94ad1f6e4ca2ca6c9950b561a0496e594b82763e4aca4d02d329143264ca8b1f21914dc6b7093709f9733bcc1c5343a6863f2aca4d037318162ee6c1983d1a564db4b6398baa4d3) (q (ReplayFast.packedGroup 6 0x3f4c99589990c4613fc27884f70aaa15647d38f5522e20834752905d34ea62bc99783132c9e591c8c8837b1cce0fb495f59bf9346439c7e9899909b24744ccc903f32ee4bb2a62c999124a267c43d8cb9205e4dd45f68bf92ade6314b87951326ae40cc7e98bb71a163004bff988719825e9466d983d26be43eca6299bf2922571c75880432c7a3b0c8b654c59fa645c40438b1d205a4d144cf887b1972342c6a28d1f220e3ca404f9a751a564dac4d18d95041a3a94a628d3d22c60854b6191312dc2685c7de91e926ee62dc8ec9585203e367ca6a93b331a64eb27bac99b0f3a43cc9958999129e25147ba81e532113dd67be887d10ee4f1c7e9899b32a23eec4cc879d24164be4a2391752c063dd47bb89b11ea245c4a0691c91f3e010c9fd999f134557a64cc899f0c4642f496783f505e657a2d33d31f25864be47c78ec71f2600dcb825a619336267c311924b0bce5a4275ec99b0eaa4f0c7e9820cb06f69947c7983720ea3e4c75e962caeff268415b977ea2d3567ca6657e3afc645a4cd384ff09e213dc2ae899b133e15542ac9a610da6699cd3097e322d23ab474d80870432690a74dd61f2c023a6ad33c9950c461e748a3928f1fae3a4404f96931d4a078cc5782152c8a0f0483a919107e6699c1738e8cb4cf398472c926c9d3713dc27880871d36699cd3284ff35060f0cb225a83a0a2587c7c98f8f007e43f274dce911d3657d2d33c08709fe13c427b89d707c64be49618ec734ce02ec01c9a83228e0414b6d5a83b50608340ef80f6b50704b48b7528f9336267c311924b32a21d749135a61a2d23ab427b899934c2078c04f9442b4c3266414484ff09e213dc2aa85592c8a0f04b8d9a61009206ac83884cd013e5daca215a6189fe13c4b228999051213dc2aa855934c2013c4cc971b251e3a4483a9443042a6a0aa7fce911d324a3acb9d973217969be027899b24d6617c936970b132a1e7443d99f92ca2489409b9a6eafc745a475684ff09e213dc2aa85592fc615744cd899f0da643bc84989952e125464a7f92b4afc72664144922f013e510c0f182152c8a41d40219a82a2d3265c8b499a70aba266c4cf863109fe13dcbf182e71336267c318923f07ea667426c996532c63f4cc4e943302c224ac9e995bcafc7266436990ef242e265449595bd07c65f8c9e95169932e3ab4173916921de266426c9a8500fe0214caf961f1f1e013489a8e99207e5972d42c99722d243bc4cc84d90aba266c3ce82e7133e18c4cd384ff09e213dc50f9645350a13fc278964521de26642ae899b133e18c475699a709ee15542ac8a1f03be510c73c961f1eae266426c93c707b645cc1fa809d1f1e657c1e28397009a3abcae94f57a5f23b1c7ab5a85b50a18c41fa9963078665948b693f10eaa07c2d42d173278e482c97c944733025acc4cf89970c623b1c7ab540dac8a4be476395ff1f2567fe4cc804709b25844b2e995f06960274cff59819336656481484c521a53d5e26c879d05ce511c15b8f5727e266dc495998121a53d5e26c82e722e2658c7c951698aba266c4cf89970c620b9c27f84f109ee265404383e32c8a4be4763916909fe021c27883e325f20adcb228ec7288e0b9c2ae899b1d5a15542ac892b0eaa45d42628f5703be09a4a0684ff09ee00e406e9a8529a639e47c78e8704156a16b0f91651f1d5036189833d1f6945a6a198fd30f76266426c91712bfe658c7c955ff9c7a39e48b74f57ab525acc7ab9730a9375d9c8d252b589fe13dcc858f8f2c3e3a1c10c95f4a9ff26541f1803924393ac64af963ab4f7266426c83f52be60c7c8a782fd2f913ab650f82ad1c7738ec71a8e3928e9696671d8e351c7251d2cd3c4ff09e213dc2ae899b133e15542ac8a1f126620ec4218845126e2674a119951132a669cd2c899734ca3ab4d3d87992a323ac4c4d908b29fe1e644ce95191d62422cd3295d91f863a1ca448f971f1e0ab41f192f8a9ff50ccc6593c12b6e52247cd92331f86268ca7f916d295e4ad41ee80372ed6526c7c75a7b9d5a15744cf893710862114cd39a59132e266ca119951132a267449984f109ee49dc96c95d92b6e3f0c83d928b21165c8aa4dc4c929353ab64cf883b133a15744cd893710862114a119951132a669cd2c899734ca24cc27f84f109ee156450f970924ee4b648ff8fd32bb256dc7e18f9b013e4a2c889820d2116268474a8ead0432086cd3e8f9320a256c4d3d83ed007e533c7c793e3855e4b2acd3c55d133624dc4cf8843108a508cca88995133a13fc2788999010e0f8cb229477055a669cb849955132e4f3cd3359a7933e2674cd3855d133624dc4218845284665444ca808709e20f8ca3b82ad288e5f8c27f9645125224cc2aa855927c62664b8d83c3078e26541f1808713361e6475895a921163e4c8ba95f90076570caff95df098a50cc72d8fb51d1a3f4c26684a920e14f8e8ff99552566265c01c9a66b34f15744cd8937133e210c422942332a226544ce8999010e20ec27f84f109ee1364cd3899909b215744cd8937133e210c422942332a226544ce8087107624a449984ff09e213dc2aa8559143e18c4caa93e3263a65648b4879f1d623f4cad4989b04320854922908b281a5becd3e973334b66a0cb17809d03fe6a12a06c219133e267404395a90f8218c44d097371212503487391751f52) (ReplayFast.packedGroup 6 0x265431b86312e1613fc27885550ab2287c9cd91451f3a62a47c780491dea22ac45889a113463bdc9e58ed128de455a77ad99713393bde77b8ef504f66132a8bd9a709fe13c427b855d133615542ac875d2d760a244cf9145248e013ca8b914ea363013c8a791b134dd39e696283f31cf13b9eb8189a09fcf58047c780491fcd665eccb908b09e213dc2ae899b26821af4cd28ee7132e3f747ba855d1336267c7ee862305ce3b9c4cb84f1332e422c9a086bd334a1ae4cd384f70aaa156450f97ef319a3ee4043808500fe4264b0f9915125624c410d8217042a41e410a821b05ce66c41f793c72ed64644ce79539099612c4156969ca0f33e9c83c96270926132c4cc8e8d2ed61b4caae981d265e0f6c7ca905d06325a3471d5915933e5fbc173932b13320fccb1358cd8aba1554ccb84f121164d0435e98cd2e826454278999721164d0435e9741319a15642aa97ef1fba0b9c77389970aba266ccd286b5334e13fc1f180e93216086c10c82172c3e65ac3ae96912c8a54e41898ed1092641e2cb5c3e3133e4cac97c8999055a65aac8ad91504e242fc2ac97ef05ce3b9c4cb84ff2c8a408c10c961f042e15642aa97ef1fba0b9c773899709ee0114d2c8999228e027c1038fff0596433a811d16d1d820f4481197649eeb07bc04283f313363dd44cc86d32db53dd617382891ee95b6e4cd899f0c46027cb494e3b86f655927eecee7132e665c278908b26821af44ca80871f825d042ac85552fde26547ee8087143e086c10c82172c3e579c71d96da9dcf665c845855d133613c49a086bd334a665c84584f126821af427f8ee7010a691cb4791af23624c22773d99721163b9c4cc8a1f264a13c49a086bd09fe5844ccb908b1dce266417384f126821af427f85550ab206ac02697f5332e422c7738999009a157426c81ab226a287c27899a709fe13dc2aa8559343a266426c899b05ce267c3188fb9010e65cc96b9a5324aa434c17c965cb4a7266426c9135278e5c6c96059739332267c31892e132e61b9ccdb5a1dae365912bfac995010e0f8c7e080392c8a5d04bfa821b315e6874a9c5611ac2201fc9fe82ad34a55846773899909fe13c42aa85592c8a07bcc579a59008e5842cd2d7092a3207b2d2cc4d905ce5972d0eced121e1665e50f97e3337e265c7738999264a665c03f9a1d055a6962d0ecf8f32be3e5c026855d1336287c27b84f109fe669ccdf89972fc63b9c4cf863113324c94ccb9519010a01fc0438995343a24ac17384d90aaa156485699a51336267c318899909b244d417393c725ae49548699641098a45d4a23971b2581669685e92cf07ea4eec7ac99a533d94b5e17389991fa645c48a78a052ed96876173899b1332267c31893f133f245c4d0e8f9305624b5c7c7804d2eda65cc7609632b32f665c4ca97e3337e265c773899909b215744cd99a709fe13c427b85550ab20b9cb22981f0eaa07bccb19610b03f266c4cc96450f3a13644cf863127e267e4d0e981f278e6602c0fd0bd07ea223cc4e816f303d584610b9074b30345c4a065a1d85ce266426c9962b32f5f8ccdf89971dce266426c8a1f0aba266c4cf863109fe13c42aa8559332e68747dd83e305ce5914b2092f921a6511c15884c5097666048ba915f125645b4bb593f11da25842d0ec55d133613c4bf19997337e265c7738999133e18c427f84f726163f4c8b884d907c60b9ccb1940cafeb15744cd84f1332e3b9c4cc84d9133e18c4cd384ff09ee15542ac999d247e0fd4d3697f513321d54ade915f2c4a45b4b8d9a1cafeb4fc4cd4989d249305bc9018e9f27d966a64cc84ff09ee15542ac8e3f008e584485c99a924913b9e278855d1336267c36990ef21262654a8c99969cf32664d37804f1cf2453a9f1c9a109364f8ccaf573b9336267c318923f0cde50caa8bc999133e0fd4a8b98a9247e5894b9d8ee71da226bc266907123a2500c7c959bfb37e2654bf184f109ee157404397f503de45344cc809f1d79453604f9442afeb0864cdf89951fba15542ac8a1f2c3e085410b821b315e5b6c1568e3aabcf265415682b12c023e4c82895e6adb7416c4ca83e32c023e3cb6d8039026241448c882b1063558163aa9604b4cf26541f192f9055a699a83cd765065e01140258f93057a3e3a7d3c2e71f4d66fecd3855d1336267c31199bf0eba24ac3ce84f70aaa156450f907909e21574cdf84ff09ee15542ac899b1fa6267c311879d0ef65a8c04f82071f865a4cc57821712620b9c1f98f752bc626640229a752fe941e692a86d31f76508c4cc82892d760b9c7ba964109b241e41fa92d11eb266927d3c4d1234a3904d3c4f75a2e240fcb1359bf89fe13c4cdf899f0aba266c3ce90f31fa665447dd932b2fc6669c27f84f109ee15542ac95e9278e4d047ba8fa72fc645345d28a1f133e13c427f99a72fc615744cd879d21e63f4c99599511f7657a49a08087163a40b4a5f84f71eea36dc61485550ab253127d3d64525f207bcba08ec7133e266c3ce932b32a23eec4cc916d00863e9acdfc085078e59127d3d32b13325c6c7da84cd2b7d664e10b9992a29b13c44cf855d13361e7499593411332013ccd3899f0aba266c3ce90f31fa64cacca88fbb2bd2453443e8877133213dcccf8fa7337e3dfca2782cd30093e9e04f899f10f645340438fb9278e15744cd879d21e6))) (q (ReplayFast.packedGroup 6 0x4b7275fc999034e136413e909ba26a480c023909aaa2f480c72e8fe09deb49545249250b37f02141e392c2a3633f0c7f05a5589be013cd2a9760ad0b0fd491f57c9af925a1496058378f3a1b4caae53e38da65c92d32c9a10d7a253ca07597593361d54aeb9974afc74f244d255bf8346108c8fe5a7b897e103c9f35a61ae425c5ab73d6e71f1d4c7e03e931eae0b269495e92c72e4246b4103854912853dbe4cb83f324d9579e4ce83e300765f0abf0c6bd129e4a12cc3cf8f2af201340e654df897e537a7b0cd2d26de5b1c9bb937f21624d348f28daf1b3e592cb7098a9a20e34f2839c6b520e54f7e4ce835f055a4af2765c3f522f6272c19954e7921a539ab0fc4c5095967fe0d0815f27ad60661fa92ccb1db5e147c959a993361854bee59a79f7612b2c56cbb513322e9491e98acaf035e0497f572384c61464b915a5b8a3256a2b03c7e52c0d43bea8890e31f21517e4ca887b28bd665e4cb813107da48daaf4c99d0aba266c4cf95e9132e18c4ccb90ef0aba266caf4899709fe13c427b9a5b1fa615744cd899f2bd2265c31884f70f7626648b899a709fe0bcc25492892e320fd4cd4989cb32f50cc49a9996b4b73f4c3dd899922e21364cb19a74a1df43bc2ae899b133e57a44cb8631334e13fc27b85550ab245cc91283f534da696c49a9996b4b750cc3dd8fd313321364d2d98ed303267fac65d07d24063974a6b50ef9c8a38f42ae899b133e57a44cb863121de1d54aed943313323f4cc7650ef9c8a390c71e855d1336267caf4899709e213dc8778219012e510a877c9990da643bc84989952e125cc2af4d5e9126a665c4ce4fa7aece3e9abbfd96d0672483ad07c9a3341e3e4aaf4c55d133657a44cc86d3133e65444ca84f12efe4f0c93b9709319638f47218e452e61632e2ae899b2bd22664369977f133e4f0cc659951132a485c27f84f109ee287cb0f8ecaa8eb268c16597829d974c8c1f9809f2bf65aac15f8ecb077d5aae8b68f9322be3a44afa4ecba48e0fcc15f8ec71d965aaca3a577f8aba266caf489990da6267cca8899526460fcc90b84ff09ee287c7e9809f2c620834022804b0432085c7c9961f057e51d476383bea0ab1d6c82a53c393361d549e15887b47a621aaf4c99d09fe13c42ae899b133e287cccb95e90c72188c31b899527920f8c04389a12efe57e483a9a3eabd313fc27895e907c6021c96193df2c3e62a4af483e3279e665c27884f7143e3d847cc8f8f20b60ab4cc389a111465bf44d14f61a7be587cc5495e907c6665c27884f7143e3d84bf093df2c3e57a41f19997126a13c42ae899b133e1b6caeb92d92e1256a490e95e700763dbabf0d0652792268c4d0977f056e12fccc397e105d600ecb8253dfabd2020c27f84f1078e5912af4c289332e24d4cd384ff09e213dc2ae899b133e287c4ca879d32a267e49958f612bd213fc27893df2c3e02141e39644a7bf665c4ca899f278e4f7c15b89a11146268c156855d09fe669c49a9a6113361e7499599f91f1e0124ccf55e9a17a44fcaf483f505e6589cd2584d9009e0cac86982f934f54f7ec54855d09e213fccd39997143e24d4d30899b133e67e43ce84f70aaa1564be492c12c3e416ccc389a11146268c26993df2e363e3c02495beb30f12fcb0583191fb6228c76599869ec3157427884ff334e665c50f893534c2266c4cf99510db667e483293c92276268c4d08f6109a60adc25f92cf09624f1c82d97c92c3d69864cd8935133e654436d8f99279244ec4d08f61056e4b3c9e393dab153669c2ae98a91f326984bf19a6531515f8e4ca924b244d6986c54855d1336267c3119a65132962a6cd384ff09e213dc2ae899b133e62a4b0f9a610c7218dcbf18a1f26496986d30899b247e0a241fa9a4b2cd2013c04a985eb153669c27f84f109ee15744cd98a90da64a3c4ca924727c660dc2ae899b2cd2669cc5486d3251e663c4ca5837ab5e56ec16283c732be5804c1b57e3a1165f8c0af93c9134169860d18f9b1336267c4ca90990c461e74913887b2bda16bc9479a61247e0a2496e875d05e61b4c1fa866523621364027920ca7c70a248b858a9b152669c27f84f10aba266c4cf8a1f27c666fc49a973b1dea545c4d08ebf143e157427884ff334e62a49f199bf126a545c4d0899f2e765d7c92384d9009e69cc1449a6f229e69247f34ebf932a4264af699f934c20a241798ebf1cf2136421d915cb4930abcd24575f934206acb815517ae76228c4d182892a2e5d7c254995f2b42268abafc4d3248e5d7cd3982c71fcd545e144973b1336267c4ca887b33f257a404a9a6e9deb3ee40439098a7c715744cd899f1dce4f8c77a82890aba266c278908b0d7a6694cd384ff09ee545c7dd928f2d4645c4d335517a7c613c484586bd2e8207bc14486b53152669c2ae899f2a2e5cec75f4ee79f72021c84c4ebfa48e46c29f1d08b3152669c278855d143e665c9f189351d7e38d47734ebf9f1e0124b9d908b1336267c92384d91d7e3bdc4ca909934c20a248d84ef785123f9acc3c9a31f264604cc34ef58aba266c4cf86370c724f24ccb58a9933a665c2ae899b334e0fd44ce98a9133e48fc311899509fe13c445689a1010e3bd47c78049133e15744cd99a707ea48fc31b863920ca268c0d5999e9deb267415783e325f162a62ae899b133e669c1fa923f0c46) (q (ReplayFast.packedGroup 6 0x422c7ec5019932a168c80c92dd2d82652c91454ef897e53bad7ec161089d6716c2a815f338951664209458b5f75c6c84d5af99f725a9ad7bc4bf09b212dad7ac99d0a3a0f649634e999d323a44d595af386325384d79582f9d5a60ba750cea11d2e6acad79c315265e483c96e5af19efe26627f3c6d91fcd6bbe8329a8eab67179cad95aed849e094cb715aeb8b5e1bcad74c0871ef25c0ad73c7b71fe560b60ae982cb26707b4c99850cb2cf0b9c369899909b2659ad72cbb7132a2c74aa991c4acd759ac23d847f2b496b8e7dd84aab3f3069ccfc899ab5c31264210917f2e556b7e35e8f56b2eb210c422899b284665d2ad6c99d235a253cad69476b5bb511c15b89a127f6228c979529782e64a5ad6dda23134555a69fb89a2af4f0b9cbd3585db0ba55a2d06da0d13356b664cd86d3242d4a8e951816f1d424292d6bc2b1062d420e25f9082b5ab571ccc88bfb2add6b4e52286f0b5a340848168b33279e2c72c65c999134605ec2699a39012e657cc65513da65a228c89e5acf933206ac024999eb59b268c264846f252961f64ce8d0b220e61f2b91d1452599444e4cf80bd132e422c35e91132a2242444ce972313496b2eb839288b01f603c4ce5ac986c241d41df5ac78f763f4c7fb5ac59c8a391c173903f05821344bb24ffb9b2a117c6cb4e739ce63fead61d08b21396b0617984d109616afe13e901ab57b269445196eaae93539cba458118b5e53a2ab4d5691f3e60447c9541f9df24514a0f50d592264352d5dc9990b6a1ce48295ab9906e1d148915ab781ce038ca3b5ab5a48e12aad27c0c30072693ad59c9992406272c8525ab19d02082282fd4b320be66e2d57c83b351d4b9613392e49f9f44e47cf8fceb55b0b0c1e183b6ac6309fcb185aa3b5462692d55d3c92dd56aa6b399606a90f4884a435aa7810e696ad52c36124dd6a8e9e4894f33016a860218fb2a80f1524a035a9f92124c3ad4ec4cd09ae26bac76c549344a692cc765a9b813e59ead4ccb4b32962d22d08c9a50a2a1034d085865932e09fcc325a978f026602d4ac99504c64b8ad49c0a1041554cea998f92b1cf3004bcb58a99b0634b49b798a931cd6a468459828a61f4c3c4d05a8f92be5bc45259278b51b228c4a796f0b5174444b815a89ab0a6a1e8838d3aaeef021c0f698290a3249caa0fc6db283d640604b9900b5035c2c3c19088b443266ca9f89f72af94c0e4d2840f0aba4c0aa69cfc30d8a600c4cc4eaf932e14fc04f8289234649b473a8f929eaf508c379555b85e2556ad42cfc330054ad620d84aab5075c24121930a9d370a2402781ccaf635ec4848552b9332134ca954eada65e41728e4c53f28023dde84889a4b21314fc8db53ad8bca17cc93053b993460b2c9dc5a179c8a38f48dd56c3a05a62b2a97c2632a5d69262949a48a5af0b2c96b58279c8638f4b9098272c5d3b0e7868f0b29fa64ac4cb563d8b5e1e7432b4eb1932e185c44790d8a8833e442db94409f5b0b9c7d65833a58258b49e3983313294aaeccd92ab254545deaf49176ab8f4dd45d2902ea9233eec0d95647933a26541f188829d4b2654b8680ccb47b2654b8680ceb39f0b9cce758f386f663ca94ec6d92539426e84d8998a9ef4514a7b52339df648caca5c687329566f6cde8998b05f60bc4ca501da03a68f2d27ce35349d513e4d181732bea3a8ca555887a03a621acddd9bb133565c67809970b287650c4cb51578f3a455acdfd9bf13395f86bf089a0b44b257cd1255ff9c8a57faccfd99f1331581e4529606b34b1e64cd259c389be670acacd95913353dfe30a9a02b2a365444cd59abb356266aca9d9531335430686089a4a98b43044d256bd8c465af293dc91324f54c0626d8916a1ef269487b9300b303269493e8a5524dd3bd677a899ab03f250c4d2531f86d24c7a82ac6df20a9690e0419a42a39b0dac8e657fb88265feacfbc3f533ed6556caa899a9f9f3f3c6995633810a5912b78d6f1134967b67208e3d3371694e7238e4333714b5e2a283b4b2e73f4c1035a1d933a0ac41e19716afeb2114a325611807a4aca8d7c2892b964fc2d04d0913411691e32d90baadb70cd472f832aa19f2664b8d8ebea28f4fec7ca87f32c3569664d088a3129e5042811c4bf1fb542fe25f9570a7c71e749f15281920e252c940512392224bd2cabc9a532ae49bc4d1932d224545768ae899cb2d7228cb784f4da2aa2672bb7c9a12ede1ad4942940f1e995f164a597c49c771ae47ec568d9c9e45f2b4ed3fb250d67c6cf889a4afa7480ca8b97d2ac5309f4b1459b1aae612aa83cd08b21396456cab89a4b19b0bccb0f53959df23bec2f7939527121d8c80491a70ebd4a063d89280b1e7511c1bc98f322e95fbe41992f4a26f267415b91369eeb257c2a489a302f65ebad02c995295e68127eed7090f3a499a9e5d1972795440e42b888b220561363cc97072fb5610e6d58de130854a564d1929913e24a52800c07f03d963be98c98ef2001455eb849548a8df3c3477b4ed1a88e4be27e7cd35295a3f3a9e5c8471092496a77bc997232e3e542fa925aa34f265c2db862d234d699e3aa894f24f956863ce96d90de53b067609716a7ab267415b93d4a2bb0ab497c4e79808e41c27f3c6b32a85692604281eeb4df075c7ec5a739f26076c7ec5003a72e400aa71c2ad29c55d7e4ca85af0f62) (ReplayFast.packedGroup 6 0x37844ce8d0b180243ec89797ff24425c3c66c8cef307a62a468998d119824e8cc56933ab25b265c3dd888f1e8a10848bf89951e2664b4a2e84db1f2a12bc26293e2b20f641c27c8f44b20f2664bb9970705ce257c4cf975b2b664cb4d7689a104a6093c1258243132e1eec44799070842108c279917f132a2674789945d27f6586c16687f50fe63e547d186c32e7a6c342578fcd098a650c3ce9724b20f267c41d8997111e5bc41078207235a477c10b80a1207e4974b6083ab07620cca89bc9a51bc61084211917f163a267468596c3319e4884b878ccd24564d8c66c91372d862fb4c835137a1f633bc660983d226d59feb3f8997017a0324063899522fa21ec4d29a23228220ecbc7567f933e5c1c4479669333a269441e842108466c14b3f5907980244bcc0b4f45a25e2fb49aa95c717f24d5ccc8956f19724d749158ccd26c637844ce8d0b180243ecbff92212e1e3364677983d3152344cc688cc1274662b499d575b8496115422d845908ae106c20c91b52f5e083c103905b1f1e39dc727975a9e4f215493157f3a50628fc9435b0b99826c2abcfd2cd14a64b3ad82c99f10f65c8aad9d5b318021d546f189a50ef21e043be932d35da360c4d08253049e5c1c5d2902f26ea544c20b84230842268c6ca8fc522fe458c4cf8d45132e2ccc4ca8b1d133a342cac99553111e52fca9e945d17f640f49ab956f24424d6c6db9b05133e223c4d086bd0ea25e7cbf9967325123d64b468f26b60b26645da923d26666044b888ccd197248ac66c8cc126c633bcc689b049e4f4a1c79393faaf3f1af4aa2968d89b25662ad9d5b3132a030c060899f22fa55a2ad9d32d35da094c127824b2e0e0b9c4cf9569082e108c2108fc5132e56ccb46979f1072508abcfc9972b662684bcf8f4528255e7e4cb888f25123c743bf945d13461e6c4d08f910fea3d64bcf8997111e51744d184db09b22664789992d27f61c3cc83925caf3f12bc26286bd33064a1c47793fb26a616a479186f0ad1b267cab4842308423f144cb841705ce4cb4d768253049e5c1cb46979f278e108c2108fc5132e5e8421184211f8a265c127824b0f76266426c9560ad1b2684b6a95b3111e268c3cd97a10f6e1eec3e089992d1a59cc26c8ed2ad1b1e6c4d09173251221dc43e944509b212bcace944b1e2a28fc4aa968d28513b4e25785a32b395a367ac8f90aad34cb44d29a23107655a2ab0c9970f7626647e195612d1a6662bcfc99f084610847e289972b66223c173879b04a6093cb83979f084610848bf879b2e0e3f1420b89a31f860b9cd7689a104a6093c12590c30d823b4cb4b91b12c86265ca26841713464cb4b608e4f22fa5ebc2a493cb25de23bc9fd91970b524b72769c42308423f144cb9707133e223c8b9579faf3e136c2579173259a59cc78a959caf3f108c210917f0f365c1c7e28997289a223c20b89a31f864cb4d7689a104a6093c125979f2d82393c8be97af0a923b4c97787f50fe63e447a587bb259a266478a84d91ddd3d2e92e935310923d2c8b08f152abd5e7e211842122fe1e6cb838fc5132e513420b89a3265a6bb44d0824b2f3e265c4d187f50fe63e44b2187bb306a3b72bcfd79f27f669bcb21579f884610847e28997111e105c996824b2e0e4bbc2a497af22fa3e5cb3991729ddf56742574ed3932e223c47888ef27f6465c96e859f2ce645cad37c7bb1e253b762db9352a797265c3f993caa363268420b89a32186266435b8fc3265a136c46784af2362480c2628edd1c9e69bc942928722fa46b4a238e6d2f5e4b1497c85390a5e3b4c77789aea6674ccc89793a2a8c351844cb55619cda39bc73892032a2e5ebc10884ed1d3e69acb22956125f146c6b6a90c3236144dec549b0bb1a2344ad76daed3616103c4d25077842e41dad86c339067e5ccad85db0b2e0e6c347388e6d018e267c4cb883b111e45cc9e39136a07b3004bcb5b05b22e344c87d8f60b61b6bb4d869b0b133e20ecd769707111e5c64cce917305e64f1cd825b0d932e032491d5b05a476392cad5899cb6176c2cd8287790f02347cd768253049e5c1c1219b0d1f32030473680c7132a2c744cf8997166640b49a893752a2666445fd9357207a1d543ad8c012ade44bcbff922126b65e7c43d9227228a424496694310b4a6c3a81ec40f13496c36d76840f36195e7ed888d8517da2654aa98d45163a32e4b878db7081e102c6f08d952f3e35142178ba51b4e54f499d93a319825e9466d935f20795e7e0f6979f085a34246d38ccd2f4e5d44d89d6c3302d6c46219843503d96c3e32f92dcb61b6c144d2875517da4d54600912f26b21d743ad8de11a3e6bb4129824f2e0e267c6a2959326a24dd45fc8c0d184236dc208840b082648ec8bf8eb91f2e265458e910f2122489c6668cb9332248ac26c935d2ffe4d8cb61922126765c3c9d18cd91982549cc689839322e34ac9b793c52dc23ef4bdb91d92b096c2ed82824336161d540b0821703e614a44ce5b0bb5da103c4d2577d82c25df2b9fc5492e7d6c26be993ec9d733ae472a8f8eb60f3f0cb7c50cf878e0f0c8675b05849e094cd768411082645fc7e28997132a3dfcbd38998b6072674d23d0752c8968d64ca879b133e21142f39a35348e48fad76c2e735d96c062f490baaa87508c48486bd2a856bfe0438f78aa331e64a8c8f78a453)))) (q (q (ReplayFast.packedGroup 6 0x228c7739a6128ee0f048d6976b2a9e4f4c82a9722a62f4c5c91f5361849e094cd76967f209647f42688c01176a571ca898999247a2e948178bbf31822fec9ab922b1b6e347c9b0904b1332094ccb3824f22b21314d7689a10d7a47f426889a321860b9cc748755129e26744cf91552f0e655c4cb9091017a55144ca58e9b28226729b0cbed2ade4d7489797ff24425c3c9b0899d220e267c8aa95931bc262b499d93a319825e946a298d131d1412e129824f09b247f2c86c99727f662c4c865941b2822692d73c79335cd4f8616293e0adff152429f927ca8c308649f654879bc2639ca43567f84a6093cb3f94612cfe094cb7f89a520960d844ce5301902254027f4c9a30fe63d9c7b28fe8adff5bfc98082532cfe093c26891fca6034c0441d899ea6032c744ca899904a659fcb83902d260250f43aa875b0eba6bb46db96911a8a26748aa8f44a603268cd7689a11146094cb3f877d133a267c8aa9a22adff094cb3f824f23fa36dcd7680bd133e564c268899f132e2664bc396691a8a3d148aa899ca6a74cccd855a8fb51e2692d85cccd2e2233649af952721f660f4695936f2d8e4ddc69e96e12c96367c6d791e522163f249d5900d1b56366c6c495851a766c2c6935b018f366c02bd0d7a1133164e64ca98370f3a16bcc9c5461a2b22834a2955b3911e267a762d08b0de55e8626f8fe0a183269429e90f6a3bf60d44cc567f933a094cb3f854923be105c4d1895f218159fe125967f2e0e093cd7689a1265a5e848ef84170842108c8bf8995132e267c4478ec52b66497426c825328c214fc8e154619346265c4cf888f28ba518434093fb24ba17dcb6892ed26a61fd442491732512190431f82f3095e1314b7f5aa99f224514d5456ffa8461ae437955b3acfe56ccbd091df0842108c8bf8997132a5c1c125824f35da26849968417133e223c76296ff04a6090c3bb87bb0f82267428c930109b23f0cccc8e4f209e45f2980d301270e05bcaca8e4f008e45f48208e6d218e13e441d960928194e1e8ef824b2c86393c827917ca603265c4cf888f132a268cb6892ed25d223c44759445232e3bdc980917327ba3c1448c883d270e401a762d5b32e0e092c1279aed13424cb4b3f97a123be105c210842322fe26544cb899f1346094c12196c11d8a1ddc3dd87c10f6e19744ce851909b23b04b2191d12b2a4bb497488eb288a4c04bcf92dd123a3c6478f90029d8b59fc1258ec12cfe1364b8397a1132e477c2108423133e223c8bf899528ba5b04125824f35da268499684172da23b14b60899d23be105c99689a335da268447892ed05ce477cad985191f4659fc26c8243361a65da762cf951e264744762559589b22674b8395952e320bcc7ba559589b22674aca8f749d835b047e187212c853b164ce95b32f42477c4cb97072cfe3e7cb60899f111e090c28c97331c8a431c280971910760bccb048ec51d825db2acace551d725654736820103e13dd6d869976b52f1ca439092e6a3bf267cb3f824b23be2694b8382532cfe13644ce9aed134220ecbd08997111e4cb4127824b235a4facd4b96f124e61de44d185491eea481c0bd8419040e45cc8bf9987337a02844ca873d2ac23ac28efd42f2f42265c4479707134a20ec4ce96092b66090c8ef808703da3a2cc96917ea3bf56cc5f693552f422ccc810935126ea2fe49ab9aed134226948978c01181a308412982e733225ffc910935b2cfe1364685899d174a48ac41d8997111e37846db8d830486265458e95532a7a4cec9d1971126c2477c4d282531a1648acad98bed26aa5e84599902126a24dd45fc935735da44bc6008c0d18426644bff922126b62c745d28997132a554ca9e933b27465c449b090fb1076223c6db932d226e688cbad875d340e32e466097a5307a342c4ce8de131a2344c6a298a8a3bf268c6a29669217a32e48ef8cc12f4a60f47b099b52a3e5ff2ab0c63f2abd5ff6cb19a74af4336dcb3f95b317da4d549969aed04a6092c12180bd0192031c4ca8b1d133e35148be96ed205a26946f089a326a220ec89b9a232de24dd4600899d1a161d748d68bf9225e3034b489357184232e4666935d05ce48accc89363174a5ffc87d92212e1e3364677983d3152344cc688cc127464cecbd09a5320ee5ff489857a1b61a589c08980fb166a2d24a9e5a039666265cd019ae4b36b40fc26f99b52a655e3e81f82c10661650e7478fe0b4d702848d456b3933a5acc0429a6b26116b5e19c9ad69d333a640fa8e951d3e6aca8aec99d010e14648ae592d9d7645727b0d22b21f633346cb947131a23f3c68994b11ec159feb3f89a304a6093c12582cb0a8a28741739515095e12ec26191b5342e40fc19a83ab07d65dac8225907999a3edc9b15905999a3edcc82592788323f12b3fc9992cfe3e6cbad9aed13424cb4b83899f226e10848bf8fc5132a265c3dd888f1e265174c9390c71339649e362895f20aa5b44c935137934a1d6cd11567fa65a5c1c4cf967f2b662fb4ae38bf9133e564ccc8956f1a8a5d6c6db935526ae6bb41298cb926ba44dcad9899f2b263514bad8db735da094cc83970705ce267c4af95931a8a5d6c6db89992b664cb4d7689a104a6093c7e18e8f2da264b4ad98bed26aa571c5fc9357133e564ccc8956f19724d74bad922b199a4d8c6a28db735da094c06480c722fa) (q (ReplayFast.packedGroup 6 0x4664ab78c011b2a269486a8de104963334a8993571b6e458cb3f8d1f1b06267c6a29387133a342c88391c322ce437c91586c5262e1c842db96c321222fdc91f96eb181232e45f6903aa38759fcb838995134a267c4ce91071a166bb44d0904b3286265c82787bb2ada4f8c8cc8d9521aa37841258ccd1b6e347c6c190d924ae02848e197d1040e08348688e9527f608747d0910d1f6e478c8d98709347a35144cf8b3320424d444ca999126ea2fecab7951326ae458c3bc87970f36680ca228bed17ee4b348c790352d2a40ead1ed2fd288a4f729c0d2ef25e223bc36293170e061c3c8cb85b721b2470c4cf90912392607c3bc88b511721be28ccd3e3134a5c1c1259aed2096650c8278995132e1eec4888a41233215249c080a12fa24e1c89692570e52478c8d95381933e24444cb87bb21b246a489687170f4621f43c8892d217946668278a4127c63654b839aed1342412cca18995166640849a893752a262c744cb999117f64d5c3dd956d22c64cb4b3f8d1f1b064bb447888ef27f646647a08729180255bc60b96c32f2e48849ad8de1134a26546db899f1a8a699c5f6933b27465c44c3e8cb910f664e28f1c18923c64e0421399111c7238d4d1e5387933e1e8c43e90bd108a210c49698149db70bf4b8b53e3a096267cb83824b35da2684ca1904f132a094c22a84572a2a106c22d8459132e093c10397af27da0284d188eb921b212bc7e684c527c63b6c7d284c320b14f8e9f19196a09f413c867d0c713395dbea8b94c2b2e7441c4ce4f4fa35a609497c56f3a1c226c44a38944a09f413cca1904b265a6bb4129824f04965c1cb798f4f133213644cf89a1197248fc17399632d1a65ca7a7d943166640849a893752a2666445fd93572ade30044cb96f335ca5e5c910935b2cfe5c1c1298999133a441c68584d9199a413c4cf8d451b6e412c9968d1f35da360c127824b2e1e33649af90fb26d25b1c1739963095e1314cb9960932c648ac4ce91071a163334cb290550a020e7c80d9486b2e726543ce8999132e5ecc4228843284665cc7c885a31e9e616c82a8fa5278e465c86d59738f3a266426c899713421d6c88a86b50f223f0c7608fd90f82480ccb9874f2f8a5dbab79d94316664084827904b01825224b83825313322674cc8935126ea2fecab7824b09b254546a2951326ae2edc6db824f07c60b9c2578ba50986021c9a296f3247e0c1c86790aaade748ac173899d07c6030c060917d2cfe4edc8838d0b09b2333468f9aed1b06094c1258cb926ba4d8c87d93692d8e521c8989a5331d265941cf9054b04f025cc135905b0b63914a178d83133a342c88390fb26d25b1ca3996e11a7a34acc1e99052e1e32e4ac183e320a952264cc84d9049e092c023951724863ae475f504fb2862ccc810935126ea544ccc88bfb26ae26644cb9aed1342458c825932d2cfe347c6c18253049e092cb83854909f2115cd338de11b2a2fb4ab7904f13321364b3f904b09f26bb44d08549133a441cca18b33204266449a8937517f64cb4d33956f1a16378422b8d452a264d5c6db8d1f1b06094c127824b2e0e090c0438e991802276cbff922126b65224121824b049e6bb44d0932d09f21524d3380871d3203040618e8f04023ae47c781f11d6a46b4c0f8ebf20ea0f8c8555489a8c2545cb3d990721f64da4b6394732dc234f4695983d320a5c3c65c958307c66872827dae531ce48849ad84d9133a35146db8c01285e44bc99d93a32e2261f465c958305ce658c2579075060e0c2cb8b4ebf9332136471e8e41008e3afc735965cb287412cca18eb71f8a3a3c82783a9265a1524125948935da268482580c9018e5bb48278549265a45f44d299431d6e3f147478f9b2cfe0eb41d49a6717da02f44ca8d0b133a36546f08b1d205a35148b18d1f1b06092cb799461042e4e1c897935126ea2fe46008c0d184232e4a899357220e36dc7db903f05ce66445fa8c09199a589cc56903aa9130afca3093ed3536085c022903f05ce578aca1d805017a2c74816999135da26846c1967f1a3e412c4ca80c9018e5bb48be89a51bc25c1c827932d0a92699cca1961b17da36546a29163180244bcbff9489017a2c74816999135da2684064904b018e45f44d2899f265a413c2a49a6718025ffc8978d832cfe347c4ca96ed1bc2650c5f68d951a8a458c3628e63302d5226a449816a70f398c4cf5489933e57dc91f8f35215a2114a4488b92dfd605e9a893752a262fe49ab956f24424d6c6db8cb92e1e62b4c0b987c9cc757dc79a9a08b287266426c904b018e093c1259942ae2b0f84b8a594393320fcc02799430655413e825967f209e3f1475b8ebb2b5d650eca18eb8a7ff0f141e183c1078e4ffcb8d8e6b20ea46441f08e630625413e7479772b3334cb47e1845b25d93b8e29f82072ee63b8a7a2c361133963a61f1967f04965f448bf8ebb1d6a58bc99e9074b38f671c4cb5353a4424d4ab91c2b13109629e83a82b1314d4156d0e985aa7a70fc44d75973a4ae496c0509972b2fb3e8479c903f32f94c5e79c925d27f6470c2a4961aacef14ecb3b55c5a116571452c9286b2631524c98536191e21b0c86856559342228c3f38feb2caa422cbce504b84a6093c8ac904b13325c1c8fe84d509a2268c9b08cb9262e0c1c18584c309762674d7697070486267c91f88451342) (ReplayFast.packedGroup 6 0x14fcd33935126ea544c600912f26b22fb45fc899f1342228ca0088450a7e26748838d0b1a8a2e9483994bf360a32e46669805245662b46db9848a4875c841b09790a8e359547ca505faf32417aab6daed1342090c8bf8e8b3051587e4ce9aed1342094c1278243010e51dca2382ad2c0645fcc14908b1d16587c94353d7a7ae411cb735ae5a2fa4552867d0cf20966b9478194f6b5cb6b94b83825335da268482589992ada433c4ce82430496093ca38911324866bb44d0899d010e266402389cb114659fc129824f0496090c173968d34ca3a6483a9a3327be0d848bf81752ede678c158839f2e0968ce4ce824b20ea4f7cd19917ea487021c26c82e72172590cce491d124864ffc9ef917eb5cb5c1c1299aed1342412c4cc956d219e2674121824b049e59fca38899f2b26664445182cd09b20b9cc02968d3392658c4cb8b3334ca6b945f698cf225e600472798bb06c2455428c917d1cda696cd2358bbb5da26846a2967f1a3e5c1c8258999219e26748838d0b199a48ac121824b049e51c465c95c72a26267cac9999117f64d5cab7935d26c643ec910970f19b233bc1669805132e2cccd728de118024cec9d1958b1b6e62eac00c2e71332136485c964330024744b2e93ff07d65db419e9b0d012e021410c85210a4e62cc98454f79dfa3d6cb94538b933a0d8428c9644b4cb268435e902934ca5bdc9c5900aa8e3267c4cc82cd247e136417398051eba5c844229963132e2674a3894f7132a444c0439739036e4fb4a308e9f2f855ce6173899923a25974bb6830505f65ce2a7bd42321726accb608fc3222a53daa38c99f247e2114a1189090f3a6c1435a9aea9f6f2fb48979338af7b267483a97bd2f8555b6125824f20960b344d189993042266480d8e6f2079412e127824b209655b44d18fb71332406c737903dadda393c83e4fb7aada268c8258fb72ada268c825841720793ede20b89a4a07b59fcab689a3276e412c129824b2e0e106c20c8fc51a3e265458e8de1132e2ccc816935126ea544caa9999117f64d5c4cf899d220e342c6a289a3174a5e1c7bf953d17da3004d0b956f0eba1d6c2a2903d267644bcd8291b524424e8c65c8ccd1f6e4d6cb878cc1320e36dca38556da09655b458f93e3018603048be89a51a8a267cb3f93b7209e650c59990211b6e4cb468f9aed1342094c12598e7133a342c88393612e0e4f8c061904b018245f44d298e7133a342cc82956d163e267cca18997209e1eec5999aed13421ca466691a924ae3ce405098e92bee3cd491f58e9acfe441c24b80c3018245f46a293b720424d449ba95131b6e4cb468f9aed1b062684129824b197248accc88ba517f64d5cab7935d26c643ec9b496c7290e54f45a4869327f6586c2a4942f31d14d869b090df134226944cf89972e0e57dc79a923ea1bf32e4915999121be2ccc810935126ea544c5fd9357174a265c4d088ef325654f46669848a1bf586c86f85490e4269acd2658499b062fdc90f935d290e4d8cc2458e7b2864f8c4cf80c3209603048be89a52cfe4edc6a2904f132e36dcd7689a11a3e5c1cc7395f71e6a48fac73cb3320424d449ba951333222fec9ab89a51bc236544cb89a122c6360c65c922b315a5e1c5fb98e717da487c910912f199a4d74b87936319b233bcc1c987f31a233049d18c01267564169f1904b3286265c8278253049e090cc829233222661f474582e7095e132c26a899d010e5c540fa95a720b25642c3ed3e30186412c060917d320a444c8279943132e48cc91e8b3320424d449ba951317da2fe49ab8cb92ada2c7c6f0967f276e36546a28db735da26848b18d1f1b06092c8bf8eb91d763ad41888fdb01ae2e945a494bf2a7a55bcc73935d24425c3c4ce971730fa41d499a942f17695646ac8916ca2270f8c4ce5233818603048be89a52f0e267ac82d3e3133e030c82580c122fa2694ca18997209e6bb44d097072bee48fc79ad511215a41cc848556da7c6267c061904b018245f44d2904f35da2684b83956d10f6450491f8f35215a41cc848556daada4f8c825899d0496038406f82e70622569c7468eb5067e45fc747916d27d955b6b83824b35da26848259943209e33349f180c3018245f44d2899f132e1eecab68de12cfe4edc6ca8d45166640849a893752a2636dc8b1932d1a3e360c1298491092e64144cf8cb910f6450491f8f35212242b48395905b20a5c1c4cf932d35da268443d9141247e3cd44229091215a50b491986c522256416915999117f65e1c9ab8bed180255bc89797ff26ba4884c0b936332c650bcc82997d32614f8e4ca9943132e5c1c1299aed20964cb482789a127c6105c3dd956d1b6e44349fd961b0a92267c369879d1e7a53144ce4f3d92623fca771c92f217944364ca89970f7659fcd768d831342094c12597071f4219fc88690d91dc6028429f820d1d2a3cf43cd9b0127ba3ab4a7082e732fa12448bc4f3d932a265c33f90d91e7a34d43dd8f0d1e16267c20b8d95163a458c68f8f4110f664e27a0cb3320424d449ba951333222fec9ab956f18025ffc910935b17da3d0460b8d4519720b9ccbe8d0b09b26c4cd8553e3ae0e092cd7689a12096650c8278995132e1eecab6932d134a4f8c8cc936127021524ca18b3320424d4458e8997132a66449ba8bfb2e0e6bb44d0904b265a413c3dd956d27c6))) (q (ReplayFast.packedGroup 6 0x267c4d189a11ffe13e4c8891e3085226748599053008e41dc75b93ed21ba45b2829d6c111e226544cb88ef232e497c47690531ff23e7c9fd8f3727ba21f485b4fff841a081c74a81bf1ffe060c8f1901509e63ff4c994fefac3a0eec4ce83c3078e3fbc7c982e72db5546ec0b8e6f1ce239b482583f5049e092c12982e7311a546c19784af067e0bf417c916f072a4af2a30c9992492518471e8e412a2e011c84d8e6b05ce5972a30c3f528c213e4c5595b4a8c30fd4a30875520166992a30c8911112265499683f5308a15244ce907507760b3415f8f9328c25ccc7d099991caa5cfc9fd88f111de63fcab5981f0eb643942cf9090a49349244cc5a65b13a267286ed075057e0eea75bc1bf1ffd5226063899701823dfc4ca4eb985ce658ac0bd8171d72412c1fa94891d6e3e3c727899f1f8a265c8bf94f735da59fc127824304960cbc19f8eb71f1e3e5c15f932d1342437419f82bf34ca39cc27c850109e64e0c74a8e77207d4e0e19f820d072e6424748978703e539ce4d082bf1caa3adc7c78f97265a64447399383085539ce4ca82bf1efe1d543ad909122da607c2a4916f23720e9474881f303ea274c73950dd93323f848a78e55315665942a496ff21ba607ac55c09709f21404c554e55a35a253c4ce916d1caa5ccad32c33f22da4fb2c0bc2e71d1e522415f904b049e092c12993ed339212bc25d84c32ed641648b68215043626741fa83db0782559472d965ca90f4244cf853d78a925dcaa30d4613611655ecab8ebb908a605272ace9103e55226a448549265a13e4d7689a134ce2674b3f89db20960fd4121824b1caa412c1fa824b1d764f5c747946127da085c81f82e7066939567b683c31fde41d417396da9fdf38fc10b8fef2cf55226b3f94892ee656bc7478ebb1f89522682583f50496522472a9487133e265ca7b89a335da2684b839817357a1d544229a64a9132664a4497ab30b569964219814b02f2ccc8108e55180244bc5f68de120963514d7689a129ee268c8b18d951b060fd4b3f8d1f049e092c12982e732ca0cd4257999106065ffcc0b4e55a0960fd472a917ca90f2674b3f904b07ea521c121824b05ce5b6c1de87992ea9521e3bc904b29ee268cb908ebb0a024f5cc8a8e8b133a46b4cd25755878641d4baa916d1fdf3a440f9837d03e94f5e1fa8f8f1cab39549eb57ab85ce678aa7bd4f7049e094c17384d1095553dea7b967f0596412c1fa84572f563fbaa7bc2e709a253dc1278253095547aeb6d8f92a5ef1fd497b4f5b8b46557ab94c8a32c094bee4d182c108e64a527a6c83b2e425f7a9edc99d06d24f6a9afd35f199a33629c4c04f09b20caa9a2d02d26895f7631197dcac3f04ac04a8128ab9f26640bd95ceb38f26843f388ef2fe56326b4f90ed3192475a86acbbf31815fcebf989a0a50740848168b351ebb185c58f57b5af6a4282bdfc08703e2626cbdf56479076267a7bdc8a334453da6294995c9ec70bb4b36500b929e15144d188a32dfd5e462a4972109f65e42901d51729ae480ac53ce471c82629a872c995232e43927b9c273050226baba5d74b13414e4e1f1982aa70b5c1c3699a82a3f347e48b650098e724b4a867cc0d18414ede3dc87c513616256b619894a3a70c0c65c511f85e6447a73bce771d0a0ee2a7bd67f1346412c1fa82cb0a8a5eac7f753d79c9e0caa7f7c41b2dda491c7278feea98b0b9c199504b84a6412c4d2853f298a2672ae2d5c51341412e82593d70eb653dc9eb875d35da2684b3f91d3132a4edc4d188a3219e02f44cb87bb20965c1c12190ad234e16dc92b8f39201217f4300938527263dcc4d188a3125a249cc0e900a9ee748fc8b98f7320163d8c7b49a911ef6591a9ebd04b27ae3d74b83899f23a62654d7689a12096433c05e89972cfe4edc4d1928322261eec3698ff30f3e41cc86a88a30486211484891a70b6e3ce4ce3961f1ec65bdc3f693892011587eb019a91235a1bbcb0f82f328814f5eb83899f23a62654d7689a12096433c05e8997276e268c88987bb0da6228c06080c304a64a249eb88d124f245f47a653d7817a265c1738ff335da26849db89a31146030406182cd049e090c9eb82e735da26849db89a3114603040618253049e63348be9915235a587a9ebda91288e60ac4a2926f250a235c46d917d21161bac9eb92faa507267c91f8f5d1e696a464d0928735224a0a8e9d0cf209659fcd76970723a6265c7bf875b2e521d743ce86d3132e1eec4d08f5b215a469c78c8f1524ae3ce4aaf9009299a1cec3008f63272647ac45190d52f8a601ab94d64d2e51490e1f583c11ed9474e4ce824b013e474c6009707133e564c9a893752a26412c166967f35da094c92187550eba1d6c5f69b05225e2fe465c9359181a30849ae94872e0e267c921875d0eb66c1465c959326a24dd4a898c010eaa44bc9ac8bed17f23034610935d35da59fc4ce91071a16351482582cd1a3e360c1298a11199a5f7cd2b922b1bc24d8c87d999126d25ffcb6392212e1e3364677983d1a5634f4b708db728e5521e65c809f133a441c6858d451a3e360c666980507e648acbe792d726c614fc87d999126d236dcb6398ad290d474e4d191872dfa3f12921daed2cfe027cb83899f133a564c867904b059a094c921854907e65f3a921c3f3133a268492188a3013e0b3468f97cf23a6) (q (ReplayFast.packedGroup 6 0x514690a94509f133f4c8dc4f8b9f1a3e2c7c48f870e6e5e2497e5ad3b5a61bdab01c9a10d6a580c3f28f909d6b67345d2902eaab3265404383e304c65562d7bc2e7034e6bdac3fc4170aba59da80bc9a302e611d480b54cb8eb61eecb9357b593465bb4a8758e3810e4622a79d4f3231d3ba677e8ef91212169c7ab54c1818e4c9a87bc54912be43da83fc9a1056e12fc205977b20fe40fca605251ae0e605c9284ed7a5f24af476b8ee8acef0d84b3b4ee79332013cb215ab184fe13441fd854124715bd64cb96f501266ac2860c41721813fc6666922b26c5612672082bf3591406605e827f34ae027c29f83f3057e5e1473b8f93344b04b40228128a8e70d14d3852d38b6a4b4aba7c8112e9d5ecebd994731ed944a6bd983bb078e2672cabc4d52ba5587e8168b1d2042587c59959cd93322ed491e90d4aa4f55bcc625b138a9213dc93c5169a2d21bd2a7bd4e71fe9421e78a8f1d0ded46ae8d58a1f210d44fe43d913ea75b21149d659419c7a3914b995817b02e094c1278db7133e6504d7689a129ee564c9a893752a263514b3f8d1f23fa1364c56999117f655bc6009357225e5e5c910935b133a45546f09b13129e2fb499d93a32a4d6c4eb3f981732826bb44d094f71346228c129824f204e267cb839b131b2a36dc8fe84d92b2662b4173999118025e5c9a8937517f655bc910951326ae4d6c4ce91551bc2441c685912f0f3a659c6a28d8320960fd468f824b339a5ecc431885d1086655c3aa8bed267644a2cabd957287a41cc93e96ff132e4244d1280bd013e620480c59cd9bc2228c6a291632dd664545f6875d0eb64cecb4893a319726732ca0c253302e65044ce502784a6605c4cc82e728a544a69d19526ac6741d4b198f92b627094cc0b9b1332822672d89c2e71802605c1298db735da59fc68f94f7163e265405e8997133e35144ce902d26a24dd4a89945313325e1c5f6999122aa44bc5fc956f2ffe37849ac922126b66c4ca9356c3ad864ceac9bd9632f85549e6858ccd2e224d7c66c90fb2a4e64dac84c2cd2f1564de6c19936b02f605c863899ca8e70f0c4ce597b89c265ea73bc0971cee0832c0bc99f302e090c1259473321213644ce899922526bb44d097872016409a894c21727da3a44b8e5909b2122672813d881132d6426c849027067e51ccc0b904b07ea1364507849113323a3401d8e611cb226547bf8997013e44a2c84d67f220e564c9a893752a26409c9158cb9302e53dcd76904b07ea347c12990753212342c26c8db733222fecc5693571a8a3334c245791af225f3aa39d02719723004ac9935126ea544c3aa912f26b22fb45fc8c0d18424d74a3990ad1f2e6bb44d0981709b61e04173877d24564cb4a7b89a322c636546c1967f1a3e412c12584d9092236dccc889991fe25ffc910970f26be3b9c05e80c11a8a265c599917d111222442db98e31bc23334bda94cb19b2086410b8cef31be40fcc1c920f30fe511c75a958b2ada4e8cb01933b11a6439ca5c956b25013b9e65c8c012b264d449ba95130eaa44bc9ac8bed17f23034610935d24425c3c9af878113461df47f8899935da26846db932d1f2e1de46ca967f1a3e412c4ca8b1d0b46333466c8cef30723b9c44885b72a024c1c42f873b2502436c872912d2f8a6072773d12f180226848b18d83132e031c6a2917d1bc261fcac593a32d864cea813d473302e136ca7b89a335da26841219707133e13644cc89090da6409c3bc877d215a3fc4a319511132e02f44ce90992ca23b9c79f9470a04f605cd7689a1133e4cb426c89990da62424a7b89a32096090cb839027302e6bb44d0899f265a13644cc94f7134641cca3980bd018603044cb917d2a22521c4ce956d1d6a4e4a813c9952132409c43d879d0b5e50f47dc899725025944acf87bd0f6a595406480c71ee2459ca66917d346e422c35c979d1f2a6ae49505937933a342c8839936a04f265426d89a1121216bc26c8999204e1eec369924121523fc48cb8fb92ca951ce7ce8f011e064cb4a7b89a335da2684121904b133e210ca3987e5228a57dc484968b133a53e4b488994a8e7267465c981709b22ed4ae3951304a6564ccc88bfb26ae55bc9ae8843133248f46db8f9d18026bb44d094f71346458c6ca8d8320960fd4b3f8d1f0496441ca39967f220e32e4c0b84d92b8e544c50782532b2666445fd93572ade4d744cc923d092236dc60094f735da0cfc7468ba5315a00ec7308e4b2f2e2c745a492212f2e13645da95c72a262fec9ab8cb92456347c685935326662ccc0638ccd1a8a45f4c2453539a3e32e468589a11346458c6ca8d831a8a6c2aa39d4731a164d4cd7689a104864e74061917f010e45f4d5e9182a6a7265458e93531d1e085c9f653539f8a265c5998d452f0e554cbff8ba526a551ce8838cb92b8e544c5fd93572ade4d74421922b180226844d18d831a3e41d4c848de1357a5ffc910970f1a8a4d7c68590fb26d25b1ca3999232dc153e69ce956d29f26a448be88d12ad564262809908a8c34cb42a484f9303d605e8259817133e031c4cb80c11ce239bca7b89a335da2684b3f824f0486092ca30904b302e267c0638997112222240608e711cde38e471b8e31265a53dcd7683f52cfe090c12582532e0e1eeca8d94890eaa1de43c08fef0a9224c4106820723c63a5475b4fef9fde) (ReplayFast.packedGroup 6 0x571cbff8fe329a663128e2cbb7132e2cd4a7e91c4a4b354fc4cc81a7277554fea9f899b0eaa1b4c92c935126ea30a4c2299913159549e9ab9526aa7f54fc599902126a24dd4cc897ff297e605c6158fe329a66312a5fc99f2a7e2ccc81089972f0e52fac56cfe329a66312a5fcc2b26a24dd45d294bf2ffe3f8cc62995b315a09f40d39314aa7f54fcd4280bd2f4a32e44fb855d31ea0a14d1082452c6a283417a82f725424acc043899cac6b6884c7a899f350a4cb4b1a86390c6e41949e489a31342134c25f9570ac6b5e9465c9a852a7e27dcb1a935126ea2e94a5f97ff133e6884bc387990eaa1b4cc7a82850aba48f4a1f87071802534cbc6935b0d7a48844d09797097e44c495090c8b1eb68844cf9787166a63d2b1ac99f204240b49418b35163e544443d91412ec658d442294650cd648fab1ad32d20ca4f244d1963513414a864cf97870eaa1b4c99680bd0c4621ec950883b2f3e65c44089ac10142268ca329064a543267c99680bd013e65c4b90884507e602f4b1892a12d821514a1890f4b2e3267c31187552bda48fcd6083f5133a268ccb8910107c66454072919ab1eb571c8109351339a5ffcc7a553f933e54fc76f8ba5205e4dd4bc38b35204252fc5fd97ff034e55bcd15935a9dbf571c5d2902f339a5ffca9f9787166a4084c7ad8ad32b64d6cc7a9220b50b6a14a9f899f2f0e2cd4810935126ea3004c228edf034e6734ca24edfb50a619aca2d8ad17f655bcbcb9944b50b5e9465c899f350a24244a786bd017a27dc2ae8edf2e42210c422899d28da0f8c946927d0a9255f43cc8245010e5b5c07b812b025a6204be1557d93ee55f2946c0bd0eaa09fc13190889dbf15744fb96eb2af93f06c628fe2aa4f549c7f15a85b01e2682a69cbfb2add411e1f992a0b00730048979358a0e740849a854d5933a0f8c15894769d9f5c844ce93d507c6021c4d0809f343a402ccc9918b26870864d21595b97f62fdc90f4fa7966a3dfc58f57a5af4a3e9c4cf57a5985240ccae39844a747300489790ce9f4f2e9481793751f4e4e8c5d2902f26ea3004c22912f26ba30846068bf917f62fb4a5f97a532b66732bd2c9a50eaa408459a928304fe6734acd97a49f4f2ccc81094bf2ffe2fecab7935caebb05ec8d057a5b02e0b9c0d3961eb30b0acc90753a3974a40bc9ba8c2b20665ffca5f902134422ccac22cc012a2644bc9ac58a3a6ea5ffea898bfb26ad4f861af93e0ac3f40845998999009e0fccb0f914ea5f7268c20592fab3e746b428b981eadff5bfc2a299f29ceb265c04a8e7524d94e9e72f8f92a9431b7c90d4ebd933e21ec311979eab63286cb36923ab45338dcd1451778d8a44528d1cfa130e53e2e3da8f8aacdb0adcb365957b2ae265c318899ea4475a7c876922323ad4066751915ea3e3135c8f85957b2ae18c44cf595787e6027c29f99572e0e40648d189952bf6267c31b8639107641944ce984906c214fc28c916d22ee690c4d096052d5561267239848a347188c4cf5019ae0e267c311899520320d844ce5019933a406404f853f07e6468cafd98b51332692cad884f31d7a5aaaad8d5e922a9655ecab89950c46267ac5ac997009e62d275ec99727863af47e995d91d2a56c2950c997013e09fcc4095b0b2af655c95089972942267c9cd8f9d12be4c8c9d397ff013e1524c51899927863f4c1f99845008a617acabd7932542265ca509707133e4e6c7ce9323274e57a4bff809f1262152428098a30f320fccafd996705ce266493b8ebd1fa6085410d916d332e0afccab99e2afff4a844cb895f2942027c4978549133e5ffc1f993a3330a0b34be7899ca7472684a5c899cafff44bc60092a1166a40849a8937517da2fe46068c212a264d645d294bf2ffe48849ad98a3315a4cec9d1971126be265ca7e8999247a2ed44cf8623163e3edc66197a5307252844af932327363e749d38c291a8a027c68f89310a925c1c65c975d31a2645c8ec8d2b2b0a4db49e296e11f7a407c66683f3245657ec7d393431d9e36546d38d9f26f236dca6a58a3a542265c99194a10a92628c4cf939b1f3a4f3c7c754a1a542265ca5089a11262296ca0990731f86600c4cc54a1ae0e4a844cb8a5b12621b647cd95e9081e528427a904729a6296c87196f9350a2662a69d95d29a64a2c88a8fc10432265ca69928b2116103c76f928d097e4a72a50c54929414a7694e8ec925954a364cb8f9320a200fc87e4edf8436085410c840f07da0fdca67929d259600e4bc982b3135e62bc7c990511dbe00fc94652a18c62267ab6ac9a12daa1adc4699284b57309fc04f820ca8673f4c13e9432a2cf391471e826322da02049165655932e02f413f9768a8b72694820945ab2e3265c05e95fa9e073c0c8539970a90f347c8ec56d7807a1bca860d0c1134959f60b0916d2cf96a1e685899d275e6a1a7afc7832b793cc67988f5eb4b326844a788a334b23e5452696d6a8e34cb48fe512d932a16bcacf53079f7612baab5cda71b522404b0a905eb20308641e39900a97357a4b3155ff868a0cd272fce5f1cd243f2754ce611d515aeeb858623212d66c62ae99b0ad7b14648d595e9082e1432baec623132a18c44cb970b2eba5af4a4c96bb2bfe5c244cc956d9fa61b4c93b53a78aba6852c1fd83f199a4e9a97ec28b32f55e261fd84dd23e14f564ce83e327a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265431184ab2cb2594426a9878a38326643dd86d323814c767e987bb212d4bee97d90bf134568460d8950aad2f267c30b887b25994aa643d92a8a5f7268c97d89a52d2e68444ce52fb93460b2c205929525f64604268931d2eba267a98ec99707e60114173833f066d5d76173899b0c62268c2a2975d13321eec268840b27721b4c98e930b30c61d6c80b90912a1e26747cb809d2e05405e4d184d10a8a0b2c205929525f6460480b86312db60fd4b429173278e40fca0c8e592cb9543eb84875b0eba18c44d185452eba26643dd840b2a1e3f0c165929509a24ee4b90883b21223d344ce95671f2e16dc2949703260a3ce4800807f272a10dc97c9007278e0f8c37690a8a5f7268c2a2975d1332134497d8e3d133e41bcd66899b0f7618c4369930b30c65c248ee972eb59b268c85fc40b09a20b9c85f506f85ce268c268899720de0a3471e92fb237541be4d185452eba265c1f9899f012e266426882cb081641bcd669ad11fce39fc74183cb1d0a3f94a6784b52ae23bb4775899b0da649b4971899b0c46564a971d2e3021a0832936c99b21fa49b4b838fd335053f9e4cb83f3133e025c4d185452eba266426882cb08164ee41df84bf2ae212c44cd86d31fce265431192371ce2394c75280d12022524291bd2371d02564a91bc99f1336265c1f98097246e3f4cbf555938f3a5a4a7f3d499132d6b464cb89a30a8a6b42c9dd23d31416a0e4cd9a831dea48b2ceed8cb203557b619d8e5d87d60cd2a96c999034e54b472e9756a84f422c35e89a10a2a4d028cac03b1f2566ee77f8f010eba66eac57d8af232947e610c918123f15d4e7e9827f24a96a864cb812d3541608e46a9822b077268420592a4a05b40b4c60983b2ea64d12abcd57904c6509abedd9572fb53b3e4d087e7300d4c967629324b5f76bec4cc5a2bb1ca44bcbeb595bab0a3f3c69d513f932e2cccaa99588a38b2e948105523a03e548caa35afb878e0f0cd7d57ff911249f643a8872a4034804870927ca5072e9499d54eb857e57faae0c99705125702c56c419058e543294ac9a309a24a52907d20f087e11040f659cba042672c59a580585966012773c999050a3b9a8d0c99f228a3af29b2c3612d796b7e4849adeadf30b2c1f9919ca0b369c41a5916cb4e369c482c5ad5a52e55ba8ced247233a3e3ad68c2790442024c10656bd8a7a5af2c08c7ab30213b469a2989eb5bf169cd6f52bb843a4aea7abc3f5247d3e1e600912f1f033024ca7575daeba268a7c1c7552bd26a8a7c2cf851f063e047c390e12e51408681098c130765d4cc925439a0e66732ca4cba5247a6522a9fcba5206d549e9aa95269f8340d494b93572ade3f02b79c8a32de563b64af98ec9f7f41cc7df583d99e260f2c8bccf1322d60e66789838a6bf33bcc8b5711ae224d7acc8d71119b55c3eb87935ea9a75c3c66d55c7ab8e2fe2a20d5c717f5544eae39512a6eb4dd45fc5297a6ea2fea81ad3752a2554f6a9e9034a67754f499d5037aa7a2fda816d02d206d4d468169350a043408481b4f3590863cd29ffce9327fd41fe173907ea667129c24e923b1c9e41c2b19d6331339407680e9332b1970274c655749ae922682a65c6d929956bbed7789a4ac07580cb9b5a279346689c94b5a358c5268d2a77c40b29dd5cd6b9a9440aaeb38f4aba5337a03a4cda781c6d30f6a1e543c854a1a942266a894c83b2251432e04f96ccaf6720ecbd954b9a972432acb5d96b134965067219940a75b18ac9d64f7b9ef62692a8cd7092a31609e41d9826b4cf699c4d257f1afe22692d4fda9f134158c6b188996b49f0ba4d27541f9df6507ad57daaf134945362a4914c9e77152479d56c9ad92265277ecefd1e055f1ebe389a49fc75b047e9811b24ad53cea798994a35746ac4d258a7857e629abcfd79f133d6a0eb839a82b08b203c41c9606a4b3496461595c7308a3f8cc6294d333224084d108b32a4b3267c92c953f13320b9c26c943924b24cb44cf953f13325e9465c8909133a0f8c0438f57081e14042798ed1261d50e64d08413133a658ca1c82e713320d8cb819a4f35a26b52a1cc755133a104c20882e713321e64a1c93f310862114cc796f9341950e64ce82b707c6266426c82e725f250e403e995f2e0600e402693652dbd5be69ce9a4f2e054d969b291d09eaf1e6435e8ee91212253c3aa932d24fa5bac2a48843108a42447ab96f910563f0c98788cd11a6468292cd53f13325e9465c9259134262b4a7589970f321af4484928305e6208440d86f3261e3eec89e804f07e6474c8785283a9d6265ca9f95c72f4a2664c56875525066644bff9259134232e48e2899f0c4621ec89f91412a85471658f91c532b64d6cc628c29017a0a140d38755345657a4122963f1d9e57b4d5e99dd3276268c2699570a9d754fcbd28999315a1d544cf928324b232e4d6a87550c62485417384d928a253ac258830b061a3f9c043899c9fcf1e644d086bd1dd218c44a79817048a4acc07b887b1fce1a1ca7d85e72c796b7e3cc9adeb5ab571ccc897ff18526b547e05283933e40849418b33242a0b9c26c804f0962474cb2e58ad933e54fc4cc899b034e62b4cc890212b262ccc14282e72c3d62b661595c72ffe3f8ca6998c4a4b354fc4cc84d9133e5e9465c925913361d54c56999120424a0c59a8b3332ea5ceac56d2591852) (ReplayFast.packedGroup 6 0x147ccf985492bea65a474b8e93051a5694a9b9290a4d706c44cd926b0c462654a9883e3133954c60d8899b134a06ac4cc8fbb25c2424c4cb8f97215a1d544d0926b0c4626547268e511ca6210c4079531133a3da482882b52b1949ae7cb89a50362266c8568843035626649708fbb2126265c7298e5126163f4c93583f5247d49ae04f926aa5c306c47298e4d133a45ac4cd5adba65a102cd6d52c5933618c4c31562da58258b496289951f7253843cd92e09dcb3f4c1065aabb5562692b32ce451c8638f4b8487990f3a5cc44ca56f989a25be2cedd69f3371533e17993c7259d5e3610694431fa650fc4cc54d39982534a94fc99f0c2e597ad3ed03f2a1e54daa8cc9a1114a4bcabd9d31f1f1d59ee98f902b1f1d499e66191e8b15f416cc5759ad87c656b2beac3632fa94c1e8698a1f260d5aa699688a32d5247f2751cea333594fd69fa89a4a113266c84489f724cd615ec2b967ab0cb369c47f8da8b10b347c8ec5879b30a60e2b5ac61527f23dfc4cc57d9859615141f997d8b38b48f48b2d925313d5fb610b97ecb07b60f4cc2cccd19a95f9699d97e4a863267c3189718b32f693c7c74fdf932e027c7ef5b07b0ce2672948c4cb2521619ec33824d302e6c1c72c9997360e265c04f986713ee605c209982d28620b9c25f998528620adc25f82e7133e619c2ae89f7048a6c1c4cb83f3013e0934c0b8ff7008a4594ce28413305a41d488085570ab6188c3cd93bb09960ca41929af32d6a61e47c98489310966164ca998530c9665e95c9702b1b312fca6f8e8d278e6362a18c99f30ce15744fb8245360e265c1f9809f049a605c7fb804522ca6714209982d1f365b04c5a8999134a4bec369943130ca0afcccb97b327d1665ec3389f7082660b4c0b9b07132e027c2ae89a5049a3fdcb608f9b133e09141f9804522ca6714c5a89990da650c4c3282b5220204bcccb92fb2a32155c2ad9a7d357a4a7c8458e872f1a5dcc39e85352b4a533c265848533b54a7e94f85352016599294fc20d25964a7c77294ceaccb533c9655431933e2654a189664b38b104cc1692fb0a52057cce29733057e5f3c7bd91faa2cb6c1cc33824d302e3fdcb6098b51cb25bec4fb877d0f0245947c7923b30aa3f0c8ad84db27756c1ed8384d930ce12742658a0f092657944cf86312df615744d2824513ee155c2ad98171c920adcc0b87790eaa45947c7852902be60b47bc9aff32825c7481f8fb9132a0854bb5982f1f6a0facc3a4e499c922664318959b35fe3dfc4ca4e49a5725c0ac3ac3db30e96c1eaf2986713ee605c9dd92b924755796c3395e505e26c1cc0b9a11048a14a4bbe97331c924ab4d86965ca55b57944ca986713ee605c1789b070a526844122977d2e663924956932f1f4a267c31892fb09b6124c26c91c109b22664c3395e5132a267c2ae89a510f64c147af8f7ea383569c9e3879d2b3e4702724c99505e23e5c0268e491332405c4cf863130ce15744d2887b228242b47bf5017897e405aaf2d867360e605c1789a11048a14a4bbe9733056a0afc4cf86310aae156cc719a7d010e48b410a96571c925794b4295cd0996541cac655cdab9a53acd385b079c626c1cb6f98670aba2694bc3899eadbf693c4cc5b07b0ce15744d2899f2f0e26543cd98670aba26943aa92fb360e4fa44cf981705e268447cb8631049a27dc2ab855b1332136402696df23a26bec9979af92af268d42f394652152196c25f82b729c25a9c90995a725824cb47c997591cfa5542bacd759134a5d8c525884324e555e64d2875527d24194a0095792cb96c1e97d899f30ce15744d2824d13ee3e5c422906521225e1c4cc84d9009a6c1c7f05af9a65e3ab4d7c94f29cb3265c0258ff6aaf340fc15b82ff012e51dc73e9442b0cf0b9c4ce899f302e619cabc8e59082667fc4cc81af30aa3a1cbf88755302e5e1c4cb924f03c26ae480591fa9cb3267495c9702aaf32674c3397f10eaa267cc0b9579132a188c72c943f2b366b1c0258996accb267c4ca8623213221ec2f39664aaf338d47189579342a2664bc38996b0cf605cc33899504c62674b7d85292572021c7b498e32ae648b47bc825f042a491cd458281221e6844265973120ea541c15a9554b30b0ce4cc2556789b655c2c33c99d05ce619cb7d9817257239644cf97f12ace12fca6590911f2e5c4aab3cbed2ace2ed4ae394b92fe24e8c600935526ae605cb7d92b92ae639648908d1f1bc2441c8978d45245612fca65923d1efe1d746668db71d6a456486b969117ea56c465c8f8718122c745d2935d2ff23fc49a28fcb313e4da4c7b8cc12b163354c8b8d2b1a7a5b847de97b7290e5612c33d6fb302e4ae4ab98529133e265c1f9809f04fe619c927926b1fbe4404b84826500965c0c91d982d30aa3a1ca2b975d2cb25a3c7c984bf2f72569c1ed96e8a60b267c421974f215a3dfaab3d6fb302e4ae4ab984d9221d3966b7d9817257255cc4cc84d9221d4486b7d9817257255ccbf892fb20864484bd38998a57302741b192b8a243267cbf8883b25f6257ca5c96fb0c46605cd1191370eba4594b489573224212fc15b8e59047a559c4cf9609111e265c7fb804b2e25559ead3902322da46ec9f68fc325d21fd48568f972e253966294924f2efa265cd869419911e5824a6f550f812e14d4113820ca02f0ce41598314aebb)) (q (ReplayFast.packedGroup 6 0x3c84996900524f24e5c7be900cac1b188ccba96c10e4a39d490a960d13425fa4ccf9915235a265ccae8f1905e63f4c04f8f3309b20fccb208f6f272e4e448e8965d229e4cb4ab487cb11325f3473d9279258e3df4b0493191f1a4e7accfc9970c46485439296c1333e268a73ad95d2bd22e9459a90210e4a2edcc9282f3205e5b04d3d89a11cea1e6c3bf971f129e1af44cb995d0c464854af4911f13463c647e9809f0a7e081cbc68fc3209a504c7988f8531dd39d631192152bd2447c4d182f334f62684d2f90431b2a36dc7e98c2932a665d47e08f852c0a3004d6a8549318a39d44d09a5f1a3e458c4a786bd1b06188c43d92c1133a342cb168cb91a8a3d448838c09182e5f5cd854e75933a0d8485e83f51cea453acaed95d134a188c90a87251fa65b049e487c10f6e19b483e89a3294e65749e4866d133a619c84254a793421af44a79017259a4b064d088a310fa21dca2290e1120a4a12842c9a50c4665d494453c9b2ba188c90a87251fa65b049e4899732ba2694311899d0e4a3f4c3cd96c1210a1dfcd7692c10d7a529c25f840b09a655c48ea9562a94f268cd5e9017108a210c7be895727ae3f0ca53974d30323d6caa2887d10ee3d4ccc652c1a10a6bb4b6092c12e42598ca7f52c1933a188c90a908535da12fc15b852925814f264d0960d279245241298ff6a2931c94b60995d0c4648544d0960d202e3df43cd877f2e3e63ba9e4c623242a265cccf89a2ac1b26944a786bd0c463f4c3cd960d32ea4f24c8a9aab1efa45242f394651e761dc2960d6c11fa6188c39292c0a10b65744d286230e4a3f4cb6099532c1a65d48429abd3556268c7cc920ca10b1c94cae89a50c4665d4b60966329fe4214af592cf29c2654c4ce82b7242a3f4cc028363241a268c9f4947725961294b1e923aa59712fc15b81e925956016a7095eb097e267415b8fd3300a4fa49058e6d34c61274252933323a25f24a6f5805932e60144d1520d897e102c269956321a5698ed3192cb0942483482d54ff9fa6529a960cfb3294e606496094ff25454b064ce94e1258241d4be68ea8a10b188c90a97a6ac7b392cad5566387ea4b42754cea92c9d65764ce995d2bd2431acaed95d0c46598c90a887b0cba188cb1e85e70bd21e6c2d79085133a0d843928fd32d8241f44d185af133a1e6ca13914d1342242477495430de2502c3f28f232d39598ecae899d0cda1edc3e083610c46485490296631346590c3bf94351342188c451997510e65ca443e8877288a438448297e0ac8726741b09435133a0d8431192150a7e654c3928fd32d8242e426c964305ce65eca2991d11d7e4ffc2799a752c314536d3d82f521f963be39298ef2d1a3d4ccf2595d8e4a14fc3119215132e6574c0c899d06c23f4cb60979f34960b9c8a7562d933a0d84c508bc933da694c28c86e520ea58b41589632b2bb65744d087251fa65b04a70914d0aba654c36c86232c1a156490a8997133a0d8404f999f0a7e268c1f995c12c2e59cc968884f28ca42e426c82e72276502c97b9a1f1d6657cc91a9447067a39ec76b514d933a4534815914d0c4648544cb83f513ae412c9275617ab8215642aa899706c2585c1e283c12e3641c48529a9d02de04e4757502b932e0d847e996c12056027c29f95c1294e5e1476c967f1d5e0ab47348e612c9d493e4cb853f249e0784a21514db2ba5b048a68623133a0d841fa92d132ea3a5a8a6c623242a48144d189a1132e26741b095c1286a14fc35e83610c461e6c4a79a5d32ea585cb94914d245e41d482697cd1f3e39842f49add2c9d4ca691593289d2f50d44ce5205882e4812caec40f0c464854b205563aac6416ab0cd79f259a0fd43369618a93f3c7c82e5017934a228cd33500d8f964c629d5d3ab1b6e40329e4c9a534ce49c442293c8b4ab0b2c1f99a54a80b0fac95f5413914e504a842c87b0c463f4cb608fb9210a195c06d80e50cba3eca76cd04b1f8a19b44cb50fd933a0adc28a92f8a33b0facab2536f9e0e3c2c7879a58ac0f30acc0b8c28a74f15248b891b8b47f14a4d1f583b93424604c1d593b976a2664a1c9589327556e6adc93a69caf26844ce94b91ca5635e600912f31ad5f6ebed899ab2b7656c6c4526bb24a1eec59a5ac7a4566482726d12f2d054b866048e51a25e5f5ad43da872b09394e0d589990362266c7298e511f764b847269ac724ed39367dd81b1035626649709093132e38d47198e311c9a5be44d14e4d9f7606ac4cc89a525c206c44cd9093132e3e5c8568c290eaa2ed45d28b35324a48f481799cd31422fb4d15912f1802627cc068e4d2a4a4a5cab798c51986664493599171f825c44c3c8e571ca2394cb0398d31a2a34b49b78ccd245632e46f08e351c6638c46db919d1332424cb7c8996a33b3654d638d15133630a4bf58995163e3514a7e93b11a7e5b847de9523350e5612b03c8ab1086266c84989971c6a38cc718880f2bee0b34b0382cd132e13441f9919cac0f268cb038ff7013e6b1c1f9919f133a09e414697eb21fa0ccc26597cf132a3b642a481fd0a6a5014bdf526b999a3352d09c9092e4a5334d098f949c9b06c40d5899925c23eec7cb8e531ca2393472b926b2126265c1f989a1202e266c4d290ad0eaa4bec4d2899b212643f44d084bf1086265c4589ac726165faca4f899522da4144097995d0a4a) (q (ReplayFast.packedGroup 6 0x342c6a28d1f1e3e34ac69e96e12c96367c6d78db72a415b5687982533169561692290f3133e61942ae89a5129e1d549f89017357a228c42288430d7a2424ac296d535be3e429f8db0721e561968799b071341594e25e852325cb0f9c972595d8c461d54422884321225124cae86db2ca543ce879875530ca267c9f893f7108a210cd068f29132d4fc6879899f27e268e4c32817b0a8a134cd8999dd132e26748d781a30356657cb0097d5264d46be4cb809f2cea1d543cc91af344e4c1cd50984d2ba14c1e82899011f2567769f890f3133e1e64c3287552f0e15148d799dcacf72c7c81653f1a1e64fc4b3d88a330ca267ccac86db0db21d543189091260e57a4b75567b933a6c4cc3296fd132e027c14490f327e2267cb3d8ee2a7e32684c079b12b0cb6c4c4ce83e321e66194cac86db1f76268c9f889a11146021cc2e90f327e226844d198651fda57a4d5e9975133d6176b46899f32ce4c3cc2e84f334fd4fc63cc90f30eaa6c4cc32899d1fda4fc417399590da63eec4d193d92c82267ccba9915335a01f404195b12476572c026914e9fdb18c44cf5803aa26600ac32d98f36253b8e3aa95d720161af4d5e884510863b8ab5cd6b930ca3fb4b02530789a64854cba93f723f958b604d97cea1e7431c4ce567ba79e59ea81ec99d09b20b9c8c99249326d4f6620782e72c8226749ec995f06c23c62d89db13133d5ebebd7903cab0b268448486d90db653ea9bed07b1e2e4df2d89c9950f36188cd8989a32b0a1d54879992f32ea3f4c9fb85453196406aac2db131346269420b92449ccf2cd49d25b13932a6c4cc9790c713396c4e4ca8623163a4d443cd8c291a3e41ec4ce8d0b220e6c4c4ca8e67133a188c90a8755218d399e4ce8e670eaa431a733cb1d176e2e949a282e7245626544ce83610a7e399caa9919318524d4483d9ad5318a3f0460095851342458c35e8d83220e342c26c86230f36347cca892db235e1b64b169307237a521c60494e709863944d7d97112c5e56ec87d80a126d253d465c8cc11e3e34ac69e93732a8e52cccdc8fa534da58daaa3d5471bc657a4cba88a3261e5fd4a2893f3288e67447ac9832b62726946f0875521e665d492599f932a23f4c6db9915357a46b44d08c0135aa3f04c629b13132a188c84c85e7244d6c4e65c964105ce5e9cb87932d0816104cd8990fb24f24da495595c106720cfc9d355c1856e12fca6f9af30cc25822955c9a1133a0adc17384bf197236148838b1d176e41ec26c89950c46265c59a98b51cce013c1f9809f25565f546a295c12f9e392cb6382bf2b56652c9e394f3199a1b94bfc8bc92a45551e6db899d06c23514aa34e6789b2265c02783f30512474485c95c11cce6272c9ec2ad327953d684c8307061653d2ac2d4b91339668ecd1903eaa8f360c68f96e12c96551c9bc95852a4247646d798b71b3e47a46ca93a52fbe2cca9e2cd1f278a661469550059a3e4db49b48d2b220e342478f5985b30a645a7aad6b930ca26c28c9c097078e58bac17c67f0bd260bad52d721354939ee66198d0ab5b48acc305ae78eaa6b9a7abcc17043a3052a7fce471c8a46fa7d9ce3d1c7e46fad76c9a3134a49c49fb85492ce939d64d2884135453b8ea11974d1f86081a83dcba520596216c429584a91f26746859107291d58166d38da92d72550447f94daa92714bc28655cb87e6572cb425165974a52cc8b252cf933e42449675201934a1a143419200a3576394728560d90f6267a791d83f1a2569463aa89a4a5c330049704f17974a40daadfd6c11346267cadf89a50eaa67e48de879b21e6188c3c887191e2e093426c82e723a2597481f9867934a1d544ce986713426af480598269e2f268cadf879b237a26943aa899f0c461e4478b99f930bb2694bd389a1357a1b64848514b84fa59fc12f5a5f8eaa697aadfd5bf133e188c8de879b22961e6c8de899f0c462674adf84d905ce5b04b2e985d284e0cf419d853f06c2268cd288f17260e539c25f84c31e462684b0687550ea646aca0591ad0a1e512c9f293fb23a2524a8a5c6d324a958363cd90f2b0bb3eec92a5a51933e188c8de8ef4ab7f0b9c26c96c1034e1574c0b94552b7e12bc210965d05fa0c0417c93db34a1614ec508f86a37b0b9c26c995d0eaa26947e996c1133a14fcb2e996306c246ac19c833b067a143c2889487237a26bc0b78f93012e614aa43c55933914df66048e50aa4748ac6ca89a31a3e342cc908d2b1a7a5b84b2595231b3e56149be94872a42562c6d78da71b5223e447d848d23ae6174beb8c0931425834ac4507db16e645accfd7072cfe4b6278cc99d07c601f487e5ac7b27e6b1a78fccc130794b86c5092e0a93f6284c7259d1a84667427c0cbf51f013c86790949e9e473c8c78f86f0b2bb65744cf583db32260f2caed95d218e2672caed95d1e32188cccf86692fea1c947e992152d8241f44d190650cda1edc3e0914b0efe58148488ec120f5581678c9065360e268435e894f27ea58149608ee2a297188c90a907d13464194179879b2296472426c965d32c60ce4c2d560db01e2c72ccfd99f32ba3c647e9960d0efe39d4422909120ca3b0483d4e75ac1a39d4ccf899d32ba3c6417986230e4a3f4c3cd96c1322a6af48d689a12fd212fcd768fb329fe0fd47ab96092b5656b4b6c9ab71f7239ec82e91931eaa) (ReplayFast.packedGroup 6 0x468ad82c99f132a1e74d8290992ca221ec89691a11ee2401c9cf938d0bdd689e58e935117da4dd4ac2956f18526314a938bf5133626644ca899d34361b4c3ce8c01181244bcbeb971113463b44c068cc3332261e46a28d951b0a268465c922b05ce0adc25f91fb23d2422cc5b91cb330a36dcc698d1535ce44148e78f3f867e636479f9af2a347468cb96584ba25e30045f68b1d1da26032a59dabb2966612a993d22b30c14bae3fa90ac9ecb268c3f98f6525d546be71e9856b3bb5df4d865b139f8a3962768cbb51da22662d06cb1d2d854de658e8995132e2ccc9bc5adf84fe390c72296af13e2615a89fcb1d227e2652c2cd7cf057e45bacb9d22b1f9547966c289a11b2a5b848248fbd26f64dfc7e4934d23ca531c6c4997321f1632e897994eb2bb1b4cbf54ed1974a48f476851158c4650f273dce7b1a253ece7ad8f90a9ff06bc95a569bad3653fc7d98f73237568beb708d8526d643e49b99822ae5b369caf0842f34930864d245733aefa5ccaa90c36706d255caa59cfd31fb9610e6d798429e2f0214a3b5379aaa64cfaa52cd8b33356bf6ab98fc5212d46068c09afcb2b736bc8b1995ab0ff36dcc3f8d892d7a666c4d18d952892458ca524ea1a03e3a828d5d23d23555126b25937b22c6365ac3fcd89333661fc8b1964b289161fe4d18d9730fe4dec6cd937f1b624de2cebd1d7267542ee33f90baad8b42d4b62507b9982361468f9005278a441c69396c72dc243e4c11cd8513423624ccd94c723ca4d34c1190b0b587207cd6151338d4644cad73d10735cd56169a899cca8934dfc6d79379a6f242c2989c9a510864c4a81ed4412add4fc66d78d891b36610a82acd9b216236c49bc5821b58e6beac21d64b30856bee68f910735f5563615a958ca4034d348585281998240149e29516b5f74da4d7d52c1a6fe4b02bcdd8652f3568b625d9a2cb05f0fcc04f9a249cf35c6c73c9074b2ab45fcd085adb974a40b2cd1c2233345676ec4f99db250556ee19d83df063548160d39204b2b7365c4d18daf1b62369c6d494b11b36120ccad5afbad8e6beac32c99f30ca268487995bb0eaa6b6ccc795bb0eaa1e64c3289a132aa13649dd55bfa20e4dacc8d93732b7d3a869bf8ea0a5834de48585ae7a6d6646ca8b55bba18e2672c9bc70b176d619e693922b312149265d29020b5f75214adf56d5a69a3f22c11d10b2dff4decb2590b51b2963066c498c0b2ab069c7dd9954ab7f4ddcb70937f20923a868588daf26f1545eb6396e126ee41249bf8daf1f924de68f2934ca76b4ed46d6501fa03e4de2ccdd01f1b41592eb259378b183592c6d0536d9a564db29accd2b1a7d40d681a9358a6ab4d549ac5357a06a4d5aa89d51326ad693e9aa9356a6ff37849bf534f9bc24d3a9a6cde1269941666f1937ead67378c9a756b19bc64d328fcd1f9134159f671f967cad7f5afcb5896b2ae9312fcba4548789aa521ad6dc40f35b55fd630e97f4a8e751cc82c57ebafd6266acddd9bb13354cc681b9330aca7155cb295a1185e26842c56d8ad134554f681b953ca8e33eeca3853ad8eb24eb29f0c2e527c138c67189a4ea83f18e4a0f543b9f7650ea81bd02d206d42569969094a907520c7c74fbf9f7e630293ec88724f96bb687d936aa71f4e3c40a53b38c625c1cbb45347a68e441c9d95779932e223cbbc5433a9ce12c2c32d86528666bb2ae8d5d133363e4aa19cf2913456bb6c3289a309a6267c87989970c626bb4c3289a3082e4912d76c9a50eaa253c41d9569242a15140bd94ab35da5e1ca1995171d4263ec7c95865933e43ccd2f90c7133943ce4cf90f330ca56fc2058417134a5bfc3aa89a1129e134c99681a720d25e1c9fb899d2a5a5c84c1190f330ca56fc20b89a52dfe5e1c2a2817b04fa106420d988f013a66f2c11c54502f62684269968d0596464cc1197e0adff56fc7948996ab7f26744cf95bf13425bfc3aa96d520165e1cc32932d129e6a94d7d56d5adaa43cad7dd0f304fa56fc4d096ff35f6268cc32932d034e1364173968d2326658cbf088f3314e49247c955bfb60e43cad7dd6ff13466bec4d0875530ca4cb4879894f354a1574adf8087133e129424e824d034e663cc33978724920f8cc9b5afbb60e43caadfd0f3133e265431195bf30ca129424a849d04a6155c2ad824d0aba1e64b7f875513464cb40d39b07316a619c4d09787129e402c35e9017357a4924d7d9aa512b6211442195bb2c5e658ca1180a1313a3e4cd7383f505624b0492d982f25021a0490089052cdd5b56c0b98b4adff431c4ce5865b0ca43cc0d384d923f96196c3290f30aba09344d2899f0eaa253cb7f96d52f0e6084c3290f30aba26944a787552dfe094c1268245357a2674b90905521e615744d2899f2daa6194d5e87552e422674bc3894f2dfe09340d393f1010e0f8c81e53f1a1e661942ae89a50d7a405c4ad894f27e2267cb6a9abd108a210ca119ae725821d5431894492aa626748838d0b2f0e2edcc0188a30f325bfcac28cb91a8a37841268d831a3e2c74a26935120f66b549ae99d716663c5c7c3970f21f64da4b638ba5296654846ca972d345e134c88a944b2ae20bcccae5055932a021c1f194af20a960864d198213196134c0bd82c3042654b48b654b398024074cf69a5329665e64c2c59d78d7a5dcc3318fc333ae53caa90d16326ee)))) (q (q (ReplayFast.packedGroup 6 0x15744cc923d360a4d749b190fb17ea2ed46db9a2f1a4e344cac59a2b174a4d12d13c9a1133a14a4d0d899f132a3f3c30b8ef9111e5c6441d82f32c12689c61582452efa6c34a6f5a27932a267c7e786171076223cb04971905e63514d13560b93420adc7ed8d451b0a582cc3984fd2b7d689e4cc923d1df248ac6858ccd19722c749a88bed26ea5614ab798c52ff26484d82935d26c643ec4d0899d056e2fd4d0d8bb51b0a26546db90bf097e1574a6f90231f5a268c6ca8341344e2fb4d158ba52689689eac58d132b7e473cd34c6810e724b4ad82d37526ad3f3e7e782cb132e0fcc1738999360a268425f840b09a269a4d138995133e027c2a296db23f24f16311879d2d253f3e7e78d95163a4d445f693752b0a55bc9ab8ef919724d74d138c29318a5c3cd0d95e9245636144d08bf51a8a3334bfc8fcb225e300460497d71982562c9e296e1209240149b98db7298e62146c4513396962d248eb86a122653f3e77c9a271852686c8978bed163a3004af48d451b6e4d449ba95852ade63146858cb917ea3024beb8f1f26ae4d74b8790fb133a36544d18d852b16344cadf8da71f9e6254c695a27b60a6c1c4d051fb934247ec0af9a26b60b266c4d0899d360a104c9855b05933626744d091fb02be4c2a77ccef9218e2672ba7c99f2d225d3c8484fcf9a1626746c289a12b7e36a447d848f1f9e4dacb6397eb9b0a2684c8d93af2dc243e48248d89298f4deca6392c09df3266477c89951336267c31190eb0da6492cbf599bb0f7a6c1277cda1b1df215744d24ef9933a686c4ca8ef9163a4d445f693752b0a55bc4d0899f0c2e597cd838c2b318a549c7f891071a3e33348978db71a8a57a46c28bf518023024beb993f32e64da4b638ed1301a330ca9293c52dc26214c114ef993423be4209930a9cbf265c0228e5f065d3be64d0930b02be47ea77dc99f1df63be43109226a617265c13f96fb3626689ad0dc9a1277e686c4d0930b2605689e8ea9702a617267c5f68b1d2b0a2fd45da8999132a44bc9858617344e5cb4940965f17da2c749a893752b0a55bc4cc899d343648f45fa8bb513425decd1398e531964d5c9ad912f2e5a5c44666993f32e66c1c6db840f1a8a347c88393693096330ca9293c523ca525c693584b9856612ab96d23d31ca63dc600989ea50326544ce930b2502267c447883b13420b9c30b85292e5a5c24ca0977d207e5824a6f572db4362684b969b0718555cb64ca89a1133a268cd0d930b133e185cbbd8a1b05ce5cb458e935117da4dd4ac2956f26ae32e49ae8999247a2fd45da84110826689cc7298cb2e1e3304cc898791b6e103caa98d451b2a36148f4998535ce3454d838ba531a66464599827f23aa6bf2940cb1d26a22fb49ba95852ade4d5c65c935d133226544ce9a1b247a2fd45da89a12ef6104cd1398e531965c3c15b82e71436103c4cf930b0c2e35146ca89a31b0a6c1c6159a2b19826644c3c8db723d24a048d1972d20460cfc5d28f651d1947a665c8cc1245662dcc2591e8b44f2c745d29344ae5b0adc6d38da92e5a123c47c88fb1e0a689abbdc995133e4c2c4cc899d343648f46ca89a313422fb458e958517ea4d449ba956f176a5decd838c2b199a2e94a9398c5268a3fc4d15993f32e6427c41d92a905e66b0c4ce9a1b2e1252f2d61d30b132a5dec6668bed163a56145fa8999133a686c91e89a1133e6c1c6158bb513462e949a29a2b0b5e36549a893752ade6314a938ff1327e65cc84f883b25526b0c8fd509f999a64fc4d08ba51b6e347ca5c910726d2427cb8482e7297b2684b7d8529097e47eca5e96e32ae2057c0d8957309aa132cbea807f03e20854bb58fb507b668fa84fd107163a4d144ca85af133e21ec30b8d45134214a46c28bed329a5944896909f0d0e44147dc99012a2e5fb48df948526be635ca92577b933a686c4d0852905ce12fc8fd815f2ef65c24ca094bd2c160f6cb71957103621354265976b245a01fcb81577b934226748fd815f21160adc25f92a50a525dec4cc9a1b13460b9cab38995334e2e944cf930b0c2e472c8ac937912be613c8219571047e13542659941361a52f4b0598d907b63ee4c5e5379963a4d445f693752b0a55bc9ab8cb926ba26644ca899d343648f45fa8bb5268a6394c65970f2c0e68ac660999130f248ac9859553225e35144d096fb29723f14599958723d262dc9bc8cb91982664468a8db720f545664ce9a1b134212fcb7d92b92ae645627b2ccb9198266441ed89950f3a30ac4d09709297a48acaa98d450a5236145f68b1d2df652e4b508b332b0e47a4c5b8f651c965c0c03f918903e2085484c91c7222e3dcc79f50999b6e4a0279fc4d533913d9688481b11ecd4de660093789ed70cfcaf0867f35e53d9e95c9702b09f613cd138f671ed63d92d13cf95232e3e8481f9af2ae675c24b99530bb436265c13f899d13425becd8391d52ae6425c0648fc52476057c8fd57419b4e445c2179740afe317d486c5a1bb4364efc4d05a1bb4365fc44d05a1b933a2684d0d840f22a9686e4ca899921d636544d18b1d26a22fb49ba95852ade30a4c629527132a26744cd9a1b1b0a26845fa89990da61e7498587bd180244bc60497d72e223514cdd924b360a32e4d13922b05ce0adc25f8cc1332261e4768980d23d262dccc298d31a2a36dcd73972d1e7e) (q (ReplayFast.packedGroup 6 0x46aa922c99b04fa268c0bd854509a60b9c92299632d4e62e4103978f013a480ac1ecccd358d480e02696ecb42f685cc615a399332268c794899d220e347c6858b1d133226544cb9553347243cc9a89adb17da2ccc9018c2935324a5ca93956f318a5c4487d93691b6e556c6cb8c01225e4a0cc068cc3307a41546a298d12d89480e4cc81a7133a268cb7e84d3347209f4901902708364ae4cde57d393324c6c0bd827d31725f4aa95c4d3034e102c8fe52039332268c2a2817b3172480ad1cc99b1332268c26981a70a8a05ec13e952d347254ac10398fb29ae027420d99bca2cb45947d299da9cb339644cb5af5933664bcd7a56e5934a228cb7250559a3e441ca424ea1963a26544cb8b332aa64cea941c995132e554c941548f9a3e523a938c9a524e249e2ccdd107201d5b16be59479adc251e47de96c51b06666ac4ec54509a20b2cb6d989cb3373624ccd8ea12892458c9bf8d9720a94bee6cb92fb27e1671e9d79a89338d41362f380a1209a4112ce3d91b2c165b847de99c72d8a360ccad59ef84ca67ba878d80b2b05649e4cd94ff212e649c255527194b249c2960d22b3241656eb05991b2d8e5b84824937b32b64b02804c681068240229f8d8db1b064fc2bf9c2cb2db551e6b708fbd338f636c7505029b482268a9b7d037181150461f99881313941a6c0e9068a8bf517c4d0894f132a50449b790292d2d4dbe444889128be4dbc4ca887b1342253cce39411232e42ec9d694f30f4e1ebc2d290e72e6e51e4bf956bb8a8a0bc492381792f69536630b94d92d75640e6859a88a17742ec4ca531b84fa4c6aa3cc7e528f14aa6954899ea17717a485d58158eaa1e6c30a90cd30293f5668f91071fa96bd68798998a053265443d93ad0cfe4514a7986b7103a206481459fda2c62682d15d91b2dc1524e2879492b0435c3430a947eb3bb5b146c15a89a75e6a22c8dd1073235582e883936ab46f1cd435c86d3346d51764cb888f28b9477e26d84d923bd436e210842321b544b671e912ca1b755cc78bc99b1f8a51ead89c27f22aa4754210842336266b9288dd7090f3a446a896ce45282e27b4c2d591fb01a647c7d29164a5072c745999282b0a361444cd56a784fa50ba869c07f360560ee2a48206b3af1d744209278b23f2fb4600912f323d67bebb599ef2db945965d28b1d132a4594ceb591fb3b660328d0c545282d3f3e13e91baaab7556c7e791a109be0b9ccb15081a102647aba0c40b2c8146864ca8fcf2ab626748d097413076268426f840b05ce12fc86999b704324c6ac1dc9a1056e60eabc7d78f1f255d064d0955b217e266ac5cc54504fa05ec10c98b8b077268425f983aa343556c7e79a55132d556e7e7955b23422c749a88bed26ea2e94816956f360a2fd47c3935b1fe23004604912f199a342c87d9741133630a4beb9ac7134226742948d451b2a268c6c289951b6e0b9c26c96a705ce36dc4d0899d0a520adc68589a5133e185c6a28d951b0a44b441d888f2b16582468990232b7e3c5cc3956a7b5f6658c8e798730d0216a404283c72d4e436aba0cb1d26a22fb49ba8ba5205a55bcd828bf51f0e4d6c7f88d0b21f626844ce85291f9e556c6a28c01181244bc6ca8ccd1b0a36dc17384bf09b2069cab897a70ab6155cba08fcf1342069cbd382e7133a14a4aad89a5133e26548d08617174a554c6ca8b1d225a20ec44796092c16537c12299dcae836c1ccb18c2b2e825f5cc105031932a185c81889b0b5332fb45d2953d35315d064ce82b730e60214a3b83db2e81582e9158d0b199a32e49a88bed26ea55bc61598c52ff26484d82935d26c643ec4d0899d0a520adc6db84bf09b2069ca6f84af2ae20cf419d855b0aae104c208960b1a26562cd158b3304fa013c7e2908933fa5b7481f808535e9582e4d085291a8a26946c295bf2c160214ba0512d933e185cb2f555b934252e44ce5a99a25e5f5aadccbed166a56e2d15cbed20422fd4812953d34565f5cb5b9812b4f70d84b195af78aba6bda8d0d1a1218e2672adcd02117ea30247ab97d6a34333347e78b1d26a22fb4d828c0126ea4e8c8d08d0b166a2e948108bf51f0e302489795b9034e30a4beb9ac71f764d6c7f890fb133a26841739a7b1b6e265c6ca8d851a8a6a646db8fcf132e0a24027955b22596a66ac58d132b7e369c6d4848f07e66a62d3dd5e934f556e67e78997009e0a244d084bf09b2265458e935117da6c146009375274646844ce82b70a5267f4bd395e91a162cd45d2902117ea3e1c9ad8ff121f61e746db922b225e33344cf8d450c4656e417389970512013c4ca83f32ca2640c87855b999725fe4c9083f3353332e459a902117ea302426c82e7132e0a240278ccd163a265487899fb207e6a64adc94ad2506581cc7b980d2b1656b2cfed9fd134146864d097fb09b212fc1738997133655c42088fc5316956b668995aca25b26543ce89971b2a268c6c289a1133e3514311887b33760fccb28924b225a4684c1895e135f5556e4d085171f9e57a420797fb2ab6651aad6cd8526d65b1c6ca95ad2fd5686ecfc96409df352dcadf5af7881e6bda7e7c99d1f9e431a72cc0c91cb1689e600912f1da263da7e7c9951f9e266487589a1344e6c1c6155a279a8a689c4ce91071a3e3be49158d0b199a32e458e935117da4dd4ac2956f318a5fe4c9094853436) (ReplayFast.packedGroup 6 0x442e6d7910aa43f36bccc5536d9b16366acc8ccc3332141666db9058a6ff36dc9bf534b9b6e4d2a7e5cfcb26d943ee87d936ca6d33f2c9b45839b0724da29b5d83926d540de81b921eb143628490f583fb07e645ac5bd8b71a294b66b84826325b15846b0889949cf339e44cc53c5a78a266ab3ece472cf95aeeb5d89a2a3bf13448ef5a378f3a68dacebd9d7134955d67229574b45306bcab98fc53451395e4d096e31cae63c2a60c369298168e64d29a39133e20ecca9955b2a5a2654311912f2ba2265cb2f888f133a342c58e935117da4dd49d19b0519724d74599924917ea3e1cb8790fb2a8230049418c0931ee3c7cb059271133242f443b887d1a8a5ad46db89a512ba265c6cb89a32b165d046898d832b7e5ae47aa87b71e4d582eb0589991a8a365c4d18db72b16344cc8d94793512634cc068c290efa5d5c13e99790142406aaa0da39132a54b44cf86232ba2265c3dd8f1332a6556ca2e95411a162c749a88bed26ea4e8cd8289a52cbe32e49ae8b3324922fd47c3970f21f626748978d451b2e268c6db8ccd24565fe4c908ba521d63f1c85f972d1b063be2d67c9a5128e256493955d1aa5a267c4ca8623134657444cc9acf02f60a2426993f932a62c749a88bed26ea68e4aad952d133e4e8cd8295d135b62fd47c3935b180230246db912f132a188c4d2883b1a8a365c4d1875b0eba489c6668ff1197248acd3c97f918523f2c4ce8d0b2fae4b04ac599c6a7f315149fc82072b9e026408a811702125bb4b7a55d1932a54b44cf862305ce268cd62879d2ba2342cca98b1d26a22fb49ba9a392ab654b44cf93a3360a65245fa8f8726b63fc487d8c0118121b4c4ca879d134613449159ac5199a267431189a505ce36dc41d8d450eb61d749138cb92ff26484b0a8ed102f60a24adc967f35626b7c0d38e9b0e7a557c7ad932f215a4e847ce922901325b3483b91e1234a40fc1f78e8d23223b8482b5229adda48a49fe55b9a4563334d1c99532ab62c749a88bed26ea4e8cca48bf51f0e32e4bfc9921360a4d6c7f890fb174a30046a28d971346265461490eb2b72562cce355d18a8a4934d6f83f3293548a6a199228ac2b2674b058d0b1b6e44bc6cb89a331ee562c689991b28f26a24c69980d185242fcb0a59c7a25e300468999c731a660347948ed0adeb0a244d1817b09a65bd4b3a95d12c75647e58e8ba5268a30045f6991eafa73e94be95953aa5a654ccc089a50eaa26543cd899f265609341289a3905ce55a44d190bf09a22684258931329ce1b4c35e9545209967e64cb809322023a048225981934a54b43aa89a3133266044d084d3081612fc4cf899533f20b9c2585981934a654c4ca952d0f361d54d1c89a3129e6604269932d115622b4ac082e7242a12c426286bd302a26943aa894f330222ac45695810db6508c73a94cb28ca49c44cb80a102f60a24c1d5815a5b25514126904d133d654e4cf89952a5a26943aa9a39134655a41739953134a54b4d1c89950c460b9c3aa9569302a268ca3489990da650fc7e994f7134212fcbf484b523e64a92ca9d92f32a626642699ae2a9ef188c4d28755287e3f4c98986bd209a53dcaa25815933e2694a9698151342265c4d19787133265644d2952d132e5e1c4cc89a3302a54ac4d05959b2b23eec17394eeb02b265c4cf9a392a5a26943aa899510764c4cb7598152d6a5aa44cc5ad5835e5b8ad6fce3d35bd44ae8ea96fd225554b64cd89a3217e54b2d3cc99902f63b9aa96c99d133654b44d184d105ce0b2c2a296fd23aa467cbda81792df15abeb579a78aa5b36dca96923d1a1633349158c2b132a68e44d28997253e32e458e93511666554c924929726ae40cc9b190fb1b0626844cf8d45133a266c6cb89a318026b54c6297f932422e947e390372946562c68995bf32b6369c6d494b1275e2404c698545232e4e947588bb5014209f40bd8206ac2b09fc6c189a12b7e369c6d496152dfa027c8ea91bb2ae6461c840cfc5210141364d2894f0f561af4bb19aa3209a5fd2a96c9a3133269544d1899b1332137ca968db72456342c4ca9a39134a265c94f8cb9199a30ac58e935135b64a5c59995532a7e487cc6297f932424d5c819936321f609f46c189a11a8a26746cb8c0126fa562c6899a172b7d532e4d29763219a6a8a804c5b520115db6023976cb27720ec4cf5245a9e23ac2895c2e709a20fccab994ff095e3f147c7804b27420c048955a39933a268cbec8995132e68e487589a33472265c92289a5133a267c85f89a1327644bc6008b1d26a22fb49ba90cf360a35146db922b0f76265430a95531666441c6858d1f1b2e48f4a65943d1f7e33343ae8bf52e9e3e1c65c935b1fe25fe487d992126d24154a3c97cb2b165cb45d28fc6b2775e1c4d25245934649144d090bf133549166a28db7163a4d449229585252e2ccc4ca89972aa664ec90f9357185663149ad8bb5227e266c4ce91071a1668e468f8d97134642fc6c191ab1336268c85f8d83132a265c4cf86171a8a36dc58e9351248a561494b8b332aa664ec90f9357185663149ad8bb5227e26748838d0b3472347c6cb8ff121f64da4a51983d20aa6beca3c8da71b5252c4be589012b16465cb2d51ab97da46acb88983d21f64154d7d936928f255acbe598d719866342a51cc0118124b84beb91ab33da528cc3d51ab97da))) (q (ReplayFast.packedGroup 6 0x62446938fd51f7a54f4b7d899f1a8a43e4ba090b51f76394c6ca99b721a615148da553d933a3334ac38f7f1a1626544cb955316662c749a89249252e2e9481b950f185263148799a99358e415481a8fc11fe264fcccd922b21d62edc897991f313262447ea8fbd1a3e349c8839a3922c6360cb25937f21624d3490f98c11a8a43e2a87cf7f133a543c6c1899d2b0e351458e8ba5132a265caa98b331efe43cc5f6953d1a1640d49a89249252e40dcd1c91633146333460098b9225e4cec6ca994f31ee4d6c7f8993f33366b1cb63905526ee5b8482499172162487c9a64f7fab0e40d44d2899d220e265c4ca955316662c749a89249252e2e9481b8fc73472458cc51922b199a347c4cc8bb5247a43ac8bb8f7f0eaa1d746009853266a3edcd83935b1fe23514ba7993f33366264c698d832d8e41f4c5b90551a4e3f5487c98c12da9561e4cd899d2b0e4dbca87d035134a5bec29484d905ce658cd1c88a32d4e09f4869804d2cba0ce419d833d207e46e49d399412a1e150cb6e536f9b06266cac3899d220e26544cb955316662c749a89249252e2e9481b98a3185663149ad8ff13472458c66690351a3e3004897936f1a165f5ccf59ac720aa4dcc6a296e12c9662e46ca9049322e42c490f934cb17309f426c82e732c60b2c98d98b91f9e05ecaf682150436670c19c8479273226bc8c899ef0aae5c52ac3c99d2b0e26544cb955316662c749a89249252e2e9481b98a3185663149ad8ff1199a266491e8bb5310e64fcccd899b245640d460093a5313242fc6ca8d0b1a8a42d2ac3c995132e554c5998b1d26a2492494b8ba5206e628c61598c526b63fc46668999247a2ed4c43993f133a666c6858c01225e561a869d7fb0a52434cce058b989b20b9ccb196a720ea68e416598b91f9e1144b915201a092592c90050b5a20e347c83e90552dc23ef4c4890b4b5eb40d44d2899535ea52949b690bf1b295d069da97411b293aee4d29a391d76210cd5e5859813e0fccc2c53a7a74e58ccb9097c6a7eb1d649fa5587a20e2ed44ca89972aa62cccd1c89a122c6360c91590351a3e2c745d293a53322648482a93732b0e349c7ea964b26fe42c49a6921f3182351487c5587974a2ed44cc8995132e554c5998b1d31e2624465c958730222fb28b7d10522de42c2869d7d521a53f26c608fc8adcf266c87996e7133142d669390f927695b5680f9201a43e645c9004fc99f925b546ca90b533f94db69b6937b269e47bc85853b5b1b64dec9bf93b521615b9e81a89a5132a64bc4cf516fa43e4d327d8c95b1f613aee4ca8617134a68e43cd87551d766af2b6ad01f2da93f26c6d937b26fe3f249dad34d33bb487ccc599dd295166a64cd875533515b569bf921f2da947be9a691ef1b5667749da5035a06a57a4863899cb2c36584cf1916ea06b40d420791551339658602299609db71364173899d06c24e2c03f917d009a597417c8edab4f726741b0851905ce1364cb19a7b36060ce415f82b100fe597402696e6a06b40d4d2b82e709b26c12d2bd035013e14fc4d0899f132a26644ce90c726ca45541b0842108460b9c1f9919334ae61241669a290c461e74369908126563f5c9e289311f86085c8b692f1207e0114a085a29933668a478b541189b65972840c09f345253048409410a06b44bc6009a391342458c6c18d1f163a4d445999249252e55bc81a899b18523f04c62945f21e62fb4a3597d72e2226746859365220e3654cf59283301a6644915992120aa4dcc9bb8ccd313262446938fd52092487c8858fc9275636aca548d4521f1517e4ca8997206a43ac4cc50358a7e40d489696a704fa267428c915506c2108c17384d9207e658ccb2965d30b66c0c502804d056201fcb735035963a4d444ca89971666492494b956f206a44bc600945f17da51acca7935b133e185cd1c89a11b06347c4cc9a0d245663dcb88899d218e0d848838d451a1667acc1e96c720aa5b84c3f90f91a4e62446669899296a603465c8c2b2c1a3cd43dd95bd2229517e29f945f21e6069c13e954930a263f413281e703c205d4a21809d20b62674d16938b1f6a0e448f8545f963a4d444ca89971666492494b956f133e185c89790351802360c4d08d1f347226645da923d227e614cc41935b133a431c1b091072f0e228c61597d72e22342ccf58ccd24566b1c6a290552d8e5b84c3f90f91a4e6244a5a8cb91212517aac5d049243d41764ca85a920b96776cee8d84aa275504a89560bab8e544aa20d4412a255506d6d94409f0f4714a20505d8d024172bd0d49f1ca15d864cc804f2ec2117cbd05b0585120fcc29f9964b337347c883922b26d14ebe9d7991b333569a62d49a68aba3223493d546f9e0a51ba81acc01225e40d2a96c99b018e425a72cc27f1cb145965db8b1d174a4d148b25873a6a2492494b8ba5206d668e81f816f3346083aa79c68120126bca792c9a10d7a26543d59a39250a3c949fd85a929e53daed1c89951ed661caa08c3610a7e5042ca9c9970cfe5fc2c78d2671e455ab64ca86172d5968e64d19a3926ca267292dc4cf067a0cd29b5d10726d53c86790925a9c77533471d8f94a3cf5b847de937720b2479c85858cba93e632a8f3d049243e5ac2ac3d3372b0e330c8f350098b5240229a7cdb1269d662e6d8998aa3df36c48f759179b5e4d3ab59cdaf2d65) (q (ReplayFast.packedGroup 6 0x1344b7e939d248a030c8bf96ed277149169ce89a3059643fca878999132e267c41d90bf1342253cd51932d092a5bb4d6792731f2e257442a93f51ec6511c9878905120e4914aac5aa3934615149ce96fd0596267c44790ff107627dc4d086bd09a20b9c1f1950f133250cc9dc978335463e3c01c9a1135ae3e4c04b92b10f56185c84e864722e54ac69588f2b04764112a8cc9050e761bda831d39d2dfa55ca9fad0ff133e543c4cc93f50eae402c77f57639f2e1af44a790e32bde3ebc8488f630eb25d8c831944711aa54627d7d0e3212264529d6da9f0fca20944a786bd275a3b3cd4f8faf2e6e6964a66882b31624b4abb8c4c506214a2e2fb9aa8a1ff26942ae899d0a3243fa72bc04b2cad6b564d289a1081e6b52ce2cba5338960be05e827f305d616660098591ca14f461b693d0b23b04b4c8e5ad5934a15744d09ad51cad647601d833f3239662e90f998b22c6365ca5454e9905653a28f5dac52349411e4cb80bd208e265a9accd091e3e52d4c33cd0930ce4d62d07d9252f41597eb85965f132d5a26b449a0eabdf269435e890921c654444d288a3129e4244c8a92730eb25d8ca0487e52bdd3b3676691ea9dff268435e894f13461344a8789991dfe3e6c36888ad0eae4a2cb01977124de3f0c20c96ed304e655494d58399a3e5fe488394b5307248ac85a5955b2aa5472bc8c0952f224c42984c08307a64c22921c2cb2485479e4d18d9522c6479ad15d26731e24dacd1551239046448a908c9a309a248429d6d3ad21dd6ad62689ab4b3b316b4cec5a2bb45663b2984c1432611624ed1089969f97347c83e8fcb31da5b8482a93591a12624ac44cd1f220e6222954c99f255243348a25859a8722ed44cc8ba5247a6494c41550faa1e2672bcdd6e131db5b1c900550faa1e268c0bd8545273a63b2d51c9a5129e597c317862b35461d5ca7d58ed9c625ed2a87c99f1a16543cc7689a12f3626944a788a330b24e7471897ad1b2a48ac65c925930ca30aca428b3320e62e9481092972ade6314b8791071a3e458c6c18d4533d65b1c90096e120aa648466697f8afc357b4ce757ad85ce13642a282cb2dda5eb4ab888f3289560fe933983eb1db4e74c76550faa1e2684c2c939d220e347c8b1979b134a228c4a78d831a8a4964a428b3320e6265cc328c2b174a3b3c48490211a165f8494b956f11e66314c53905f33862edca7299251b2a4b84b8899eb2d8e4804b70983d20a9543e9ce98ed834e13649dd8e312475670e4d289a11146438c9fa54e584fa5394b7699c2b0b35e6c4d2894f107665aab72d6e513496296a3598a520f95216c329a20adcb253cb7253f5934a253c35e9511121242449fa94faa6cf1b0c478873526cd3aee7e98f12b4cf4dacd3357afb47205ec22b97aeb4cf5b1cc489a2b240140d6c78926720693c864cb89950d02561c2f385f71e4140d6c8d936b23cd5b9e8b19200b0b7103cb7150f3932a265caa98b1d16664cdcc788c012671561eac383f305ce43ccb13938909b2678ccb1899d0512616ca17854307463e4cb199901026a149cd3e50f3999a48ac8798c29163a5504ac29587133a5b9c5f6952726c655bcc6290352fb236548838d1f180244bca3597d7327e4da4768980d313248ac6858d45216943ce8799587133a351481a97d91b2a2c74a8995412b0a441c6668d1f34723004ab79b071342360c8b19a6717da44bca358d0b329e4d6c7f88ebb2d8e4804b709485358e3b44c7b4fdf9fbe616275dc99d220e347c68599eab4cf68e481a89a521e66c1c4d088a32b0e09fc1f9899d133e605c4cc809f357a699c75d97211fbe63b2879d587133a35146158b1d2a825614883922b199a40d468f9351180255bc7e097d9318a4d8c6ca8d0b33d643cc4ce91071a3e33349158c2b163a56149a88fc126c6342ccf595871a8a543c6c296c7134226543d58999247a5f646ca8bb52a8255bcc628c01133e40d4d1c8ba5268a4b84c9f9ac720aa5b84d7a887b0b5e42d490098991b4e36a424788f911f6488c7335af5933a561cbec8d952a1e36146a28ccd1a1630ac58e9585176a5504ab798c5133248f45d2934525c26b1c82a96e12092441c68f922b26a23f049b199eb2d8e268415b84bf132a1eac60082e7133e40d4d1c8cb9296a624469390f935ea52a4a47984331a6369c6d4848f11f223ec91193a5166a185c8cb8f6b35e638f480491cea1e72fb4897946b2fae64fc768980d313242d2733d0e51ccd543e81a8999247a26748838d1f199a48ac6158b1d2b0a4d447e093631a1667acac397d91b2a2ed4aa0956f318a35144ca8ba530224d1465c92e12ff252d485a5961813e0fcccb05587a06a0b9cac389a1097e543c26c955b21e6266cc51899d2df614a4cb196a704fa434c9d3804d33e9628e9969570aa1f3514ac38d851332543c4ce91071a3e48f458e8b33132a265c9249351252e2ed489f98a1314630acc62935b1fe2342ccf596c7206a43ac4cf86172ab61eac4d0922b199a68e4970993f358e4154b7090bf1b2a42d482494b52dfe32e49bf887b217665348b7550fa06a26944cb95872ab65e1c4cf4f7faae65caaac3cb1d26a22ccc4ca89972aa6492494b82e72456333481a8d1f174a40dcac3899d220e3dfc26c996321e6342ca878c2921d663147e09a99176e3fc4c9f999b358e44bc82a991f3132) (ReplayFast.packedGroup 6 0x269441d9a3912be268445197c6b147561c4d2899b133e20ec1739a3909b2628cac389a5133e20ecd1c89a1129e65aac51c4bf31466a3a824d36b323641229b2d24513364d943aa90c713394d96922899b30ca4d944cb863113321eec8935365a48a266cc3289990da64d92beed7dd13354d96922899b26ca3b944ce8ef532ae431a9b2c99d26ca268a772cee513394c866669ac69dcb49144cd986513321eec772932129722682772c53f013e0fcc1b098491dc96b269159368a64349144cd932134be431ace2cbb5338a2662990c9a309a2105c4d1853d248a266cc3289990f763f4c99083f3013e65a4165804535922672744ce89301e2682744ce89248a266cc32899923fe267cb9095d7933626943aa95d7355618dcaed4e89a3fe0d844ce51f5a3ea3a248205359a0aa4d62824d6c72dc24ddc82490592f0d52a6c6d921f29524d2c6d593ab21613b964cb83f3013e3f4c77295d932d239dc74a960eaf0f487cb5890b0a6b3347c9ac51ff933e2674863924513361e648ff82e7133a0f8cc3289990eaa438c9e195db2f0e5f6caeb90911fa65c1c4cb8faf357a027c8d6906b2aee2684880837b356e56aa8ffc99f23fe268cbef8997248a266cc3289990da64b128ffc99f133a47fc4d296bd134547fe4ce91ff35b226728ffd24513361d544d1883b27ee134417383e330ca266436987992786576cbc395d723fe3f4c31b97691f06268483f82b72046501ad6cd24513361d544d1883b27ee61944cc9ad9132e659cc9783e3277e3fd44d084c50986402c35e87992786576c043999f2dae3f4cafc92af2ed25e24b355269a4d226929d7c99d1a1662449d756eba16e1bda922d2452dd643fc3aa899f2a1e26644ce9047360e4912823c9a134be253c451900b354a5e1c82356ebaa1e266492286d313465bac2ae8417217e0b9c2689125134265bc12499e521fe267ca878999248a5e1c4cb873d323a268c26882e7082e02f4cfc853d289e69dab75d0ff133e543c4cc92452f0e265c05e87990da6268c3aa899d07c65bac17990bf09a2268404393132caa3d3413f97d93562402c9fb9571098a130cace99e51e2a1cf4826991d2cd66a52b75c99d07c643fc4cf950f13324914bc389970f321b4c4d18755217e0b9c26889a1010e4c4c35e96551e9a402cbec9ab127ee5bacab888ad098a130cace939b33ca5b5cbcf873d0c8e6474b64966bacd652aaa03d4072d1149164ce92450aba4a5405e931f327a51ea94ad2952ce2674c4cb57f78996135419483272fed674e87f89a1129e49144ce94270aba0f8c1b0939d327a5984ce9827305025d24a2391cd3362098c211899b092a6b82cd8c9a121fe253c45183e333a6512c47688eb284e5d24a2384bb098613142ae82e7133e543c4cc99b12e86524c7d89143135e4eb418b8fa9007a41b484e593d836206bcc9e9572b3a743fc4d088a30aba0b9c4cf950f133212bc25684db22fa3ec401c9657275a0c941895295a48a52e44ce5671933a49142ae82e7134659c4892939d2ae552ae4d194ab252a05ccce95245a48a603c4d05245b44249145d2899d1856543c599985929fe3654d578997133e543c4cc95ef273a43fc92c950f176a40bc4cc923d21aa40f4c62971105ce48ac65c95b11b063f2ad57d4ff1b2a26749228c2b2a1e2ed45d2902f133248f486a903d318a265c5999859355e43fc92c971111460b9c915899f273a4f84ab996e32e86360c7d893ad19723f2aa7fc99d248a30aca878bb5174a40bc4cc923d21aa40f4c62899716666164d5790ff1146253c87182e7133e1344a7f966d08324e748318f8f2a763e5ca25909111aa49cab36c4d120c647f2d57d0ff24b25c44451894f05ce48ac1f1899f2a1e26644fb95ef355e32e49ce966d21fe267c9ce950f133257bc85f9827092a5d8cb765827a1fe228c4cf85450596134435e894f05ce0f8cab897492896511c46a88f3267a49ccc53846d304e6382b36cd951f96360c15b84bf2cda408ca6f97032b4e48ec9dd8321063a60b47c9809722525f3c2a492729f97228c4cf9aaf29a6458c6a28fcb199a52d2922c9a309a20b9c922899d27ea418cc0453f5a7ea1eaca87899921fe268c26882e7248a53fc97f841922fe4cb485f89a10d7a26741f1930f213a511cb6c849904c65caa9fac9a325fe1344173924529fe10648bf899d273a55647c752ffa48a268c268899d20c647f2922cc2b2a1e2ed45d2902f133248f486a903d318a268c85f8d831342365c173922b133a0f8c87f92591a8a4914bec82cb2dfa4e742a2899716666164b8892ff265a125420d96ed22fe3e5c01c965734224fd465c831329a60c8c66697cf296a025cc618fcaa5ff43fc92c8c2b2a1e2ed45d2902f133248f486a903d318a26744d192452fb22cccc2c9711132e15149ce82cb13ee42fc4d086bd129e13446cb82e707c635144cf957128664ac4bc1929525fe3e5c0618039342241d4c1c86bd05ce025c101951d1f26422493a9ad72e1253a2c1cd80b076e3334c1c95831dfe18aca7d58399972342cc1c5245934642fc4d090ff129e1344173899f1076491405e8e5704fe6a8cb2a8f2b265a5bb4a40809922025e140969a769e57491472b899d2563268c26896fd273a4ee47c75aa3a48a395c4d1899d35464e74b765aa3a48a02f44d190bf35462672922c99d1346))))) (q (q (q (ReplayFast.packedGroup 6 0x6734a35994f2ff2342cc9057a9af52507ab41d12f17da30acd1098c516665a0cd634f01934a49144ce808704c6228c8c18f791e02210cad287e51212660cc6f8d0b174a49148978c011f362fb4817937527465dfcc62994f185651acb48967aaeff33349228263010e460c8978c011f362fb4d63977f166602f4d10827f07e6027c1f182e72d226894b3c95fd02066232ad2cccd248a32e49158ba52b4a26745d2922b197233349228d0b32425fe47c08b333442472436991aeab4b677c5998f812ff2342cc90577fa04251acbeb98f718564cecb488b1e9f0344bc6008bed20e64dd49d18f80a35f605c922826325aa156c2ab827d02ea0f8c0439183231246bc26c82e707c6021c158977f230a6b5c26284952b4a00f48c69324a35f46bc8c551c9a48a44bc6008bed2b8e4e8cca7946b339a2e948175847a48a098c5f6970b0c62185ca948c2b163e5614ae3956f28d6611cc628d0b358d57f6c0d916d2bf95dce3c089a511463e6cbb986db239168aeb858631211160fec1f9a2aaf37347c82a910733d65e6a964c781344561ae26892b4b17f4914c5f952f30d64b22c5fc15b1d0e62fa74ace951d225c72857c47f2119410e99682e7208642bc8fe562db4720b9c8215ab5adda6ad2c32d86524095a0e8e29682a5b75c2413192daaf23268c26882cb07e65e44b16919f2eca5b6cb76978131aa4a629dece651cd24ef28edccb924565e949b15a01b4020d148ed5a0fa04226645da923d341d58b61f9962c9f0340847c05aa5933a0f8c1589a1d30566a92a60d8913111611e7ab97d6b1972fb48399375287255bc5da8999174a48f4c9298cab10740b4a35988317da4d14c328bb4b5ef4d14c928b1f33562cd280cce9d2031556e902955aa493021c135852703e16196922986513356b56ac39a39240a556c9fd961b0fea50b44ca879d1f65407680e9146a40b267c902899b132a6b54924855d0c2e265c4ce9af73472611ca6081b1035e436cab9945b1f3a438cc755ad5933e6b54902899d133649242ae94c122aa436e4cd855d21b56b56902899b2492267428c855d05ce561c4cb888f35aa561c4ca9af7132e223cca9899d240a266c924855d05ce68e4c049587132e223c4ca87ab35ee4924902899b0aba0b9cd1c8f071e1255747898f210b523eec36a87b90f8a1c34389940b21ca4494a2292e6b013602420784bf2a4242fc45190f6b0132674ac3899535ee265c447995330122ed49029553166648f45d28c2b163a4a5c60093a4a52f561c4ca9af7132e223cca99a3927f648146158ba52aa62c749a89949252e2ccc81b98c5302232e4685923d133a60245da98871e3e534c6c1935726b65c3c4cd9249284e1eac2ae82e731e2499cc8d936b1a8a43044af88a3129e438cb8c90cd28964bcc7ac946d28fa3ecad6ac9a135aa4d0420784bf30b620ec0f481b12c1247d487e50c1a182479ac04daf7132a4814d1c899b2492509c3d5855d05ce13640d39809213a16a4b3790c6b5ef48144cd8999034e49242ae899535ee53644cf5af7933e266426c9249240a266c2ae81a705ce6bdc14294ed2a5a03248be9454b5ef342c4ce899909b24924902899b0aba069cd7b89a12b321af44ca87ab174a68e48b18d83176e0b9cac389971666554c44792691f4217a4a2e90bb0cfe5134a378fd319723ab49e396c135ae474485c9a73337240fca38964f288e4c3c6009872a4d3561c4cb89952aa62ccc685899d133213649249205133615740d39af71342566435e8ba53472458c6c18bb705ce514c99692690ede1db4d2e940f1e4a67a443d8cb9180261ca934c999249248144cd855d132e13640d39af71342566435e89950f5668e482e966f218e2672902d205133d40d6ac38995132e223c77b5049b24262448245205933a492490295e9218d48164ce924922aa4924ac39a39081e2684d2f90c6a03b561c4ca89970f765172d37d587132a265c30a9a6ea66321dcacf4fb3ab0e68e44ca91472c361cd43fa8fb2a1ef0b9cac39a39096a43dc8ef9146b0e72c74c39912f2662653c80e8f1f29a64d44816929726ae4d6cb8792051b2a30ac9d28d4520695486207985b2a4249a28a3d587228e68e2a37d587132a3c2ca375249933e49244d287552c8e5f744cc9a392b0e257c80b89a1132a55a4d0d57dd932a5f744cf5647b4724924ac389a512be405cd8389a0a49326744cd9249134a561cb239a3912be39644cd9587134a26548669a8e9cb33964d77899b249247544d295872c8e68e491d9a8d23f56bbe4d088a32f8d6a3e4d295872492591cd1c9a8f35de4cb44518f9723f54926d1c9587134a257c4ca899724921d54b5a90171342628c4ca9b073351628e4cc96412ad2267a924d587132e26744cd899f111e265430b8c2b163a4d445999249252e68e4c518999176a654c89f9127217e3654bf48f07292a441497098a11a16631458e89952aa649249a889a52b0e3f04b88983d180252546a2883b34722e9487193a52552664465c9a2b1b0a5b943b39366afd35fa425f899b217e3654ac38995132e185c4479953134a20ec4ce82e734722e943d590e3247a4aa465c94f3220a3e547728d851a162c744ca89972aa62ccc615988726a2492494b9037318a534c9ab935b2e223514c1e9a2b18024e92772da392b0e26944af96e51146253cc0e5127ab0e) (q (ReplayFast.packedGroup 6 0x98c5e48bc703ae5adc26c82e71c624f7c89697d5257a0b9c26c99ed34a641d4c328bc9178e075cb5b8373056207c40f699b9332a3a0474594532ae2155c2ad919d23214af6a3b982b0a42149c95e82e7134a069c9399043227a156c8c8954d23394af6cdc82bf257a156c143951528c2514a95ec2e709b257b44d7512da9b24f7c173899d010e67b4d29907527162694c0789a107c6069c5e48bc703ae44b4d8192bd2f86410c89e85210ab6464417c954d28094f7ecf6899d34a641d404383e327be38c417384d927162694c0789a1034e5e64b9090ab2e025f0cd0e94472906417c71b9807134605dcb76941b2d0250cca8495c4b00f26844519806a9b32674d29958729b25c844cf883b134a68642119a7aa9b3561c4ca899f29b2561c4cf914b111e265430b917305ce556cd1c855d134a65ac8d6899517922f1cd1c955b1146561c4af86172f321d24cf699fb34ea3f0c13e8ec1206a3e94a615a7589b268e4aad88a32b0e257c0d3923d2f322f245e3874934ea5b0481a97d32da169d626c958734a667b4cbf9a74b3f71364aad95873472069c91e8285009e3b9c7e183f333f5452e173955b2b0e68e40d3923d132e0a148a5855d134a257c45184d9009e3b9c7e183f333f5452e4cb82852ab6561cd1c81a7247a13640278ee728a63f0c996914b132e514c91e8ee71d1e694cd3d514b934a257c1f999faadab069c9da96d51b2a630426990831b053b2e15f83431d954f4e1f593d2a9b30b9c26c81a729b25e645e48bc70e92075cd2999ed04fa452cce4826534fa5974af996c1009e06dc81c8ef6b3f748f4cfd97612da2417a896c99d07c667b4d299075010e5884be19273a4e61524896538987e64e22a41d17f2faa520ad83d55d2e126c1c75dcebb24c942465f698d733216376a2e98dcac0f41f44d18d9522c6699a8a5c1a722965522a33d4672e694aee9fd94cd1f2a1b0c95d54b3a9662662879d205247a2e945f6912f21e556cead99586aedb5db47c9573db472556c9fd91472e7a5664b925a37b1ee6b1ad83d11b2ab93af66148c2b134a3af44cc86d3360e24240d79a37134a3af44cc8c2b1f3630a4b039091283e5444b60899707e658c2b03cc2904c630ac4ce89a5360e021c75e8999035e24247cd960727ae1e0c3ae8779228a588ca5d9079305255fc4d188a3239265ac93989970a9209fc1f98fdea7af30a413189a51d7a6c1c615927127ae30a46159b07133a3af47198e372dda1344acf8c29248a269475e8999360e06bc61592712afe422c0bc84d11c6e38ccb76899d010e098c8c1854912121b4c7cd96071ef625744ac96752a1a0b34afb939b244a21d443c93cd2dd548960bc84d1244a66748b9899707ea09fc72f9856ab3f5f649dc91c9132d4f5e4d19915239260a44cb8e8727ad68de4ca9a392b0e16bc3ce887b0c4668dc4518f7b12be6114acf9079215a55fca319146b60f26846149b0718553af64d28c2b2ff626847cd8ebd1852619413e96070342098c12f81751f3630ac4d297fb09b2155c2ad89a1133a021c8c191ed10f6188c967914105e6451440890ad108a49c48b98549041e51ccb2e8ecb008e0afcafe52cf90f6188c96797a9316947b661497fb134230ac4ce89a5010e242413e96070342098c12f855b0aae13640ba8e331c6e3e6c9f698b5043251cc31897a9212248fc448888923da1d7493885492f6a6454937895712965e74d599b092116454415f9ad31d96533cb0851ed934a3e6c13e81a104c6097c2ab855b02ea4fb4a3997fb134213647c895f705ce47b275eda392b0e3dec3ae9145132a3af4ac355a5aa226aa28e4c99d134a472441d910713323e6c8488d0b1a3e35148b18ccd248a021c1318f791b065694a8882e720aa476cc7696e133d60fd4b63988ea393605c31889a51332228c922899d010e098c8c491c9111e5c649649acf12be65acd11927b22e65ddcbdf894b0ef24f1c10a98cd0c8e5842c66ce8b05e606bcaaf9079216e6334a198fa90aae156cb7751c98c62266466691c9302e26644ce926f11120fd46a289990f76605c31889a5133a021c1318f9b0f021d743bc98ed2b7a4514ba793c710f24f34959950128120b344cc88a3248a098c4178305298a41e4b6094212eed472691f91db23923514ad2899d20aa5b848838d1f0c62458c666924504c6021c7bc8d83247e4a2465c82f324565fe49b496c7311d63b64ce91071a3e458c6669245010e098c7bc8d83035e38cc71b8cb923b648ac17395a523924154bfc96e126d263b46ca96ed0a8a0b2c26898bf066949be44488910f761b4c31889a511464914043826327d649bc7818ff303da252cb79908b2a3200f48b5588f835e38cc71b92011b2a5bb40bc854505961344c3598bf311e3f34d1855a5999a49148978c0117da56946858f01134a30049228ccd308e228c0d78bed33e209f487084d902ea26947cd97a921226824b4282e732c94386d108b3320e64dd49d19682b3e3269466689091e023004922899d010e098cc2388a31ef23e6c5f689992a22571c84893a3247e2244444968333e242b4369894b128e60a49388f03216e422c87090e72852448c37b55a5997248ac5d2902f26ea4e8cad298a5248a05d44ce8ba5245632e46668d0b32425fe47c08b332ee646bac52cc2b3442631459997f920426292ad2cba5205e) (ReplayFast.packedGroup 6 0x274a21962f042e658c83a5ae5b2be6b94026913507c64b0cbc9971aa63f2e94685899d133e4d945f694a1176e571c4cc912f23a2266c6a29677134656cc8b18c291b2a4c7cb348cb918024e8c88997a5318a4574b8797b316664714c92946b2fae534c78f964506d24f6c78c82b11b06599427c95753372635c9338f2326d6646cb6396e126ee6a244cd966931a56a26d4494a8accb2674af49154ac8b444c8ae899d29422664af4995f35ca0b9ca50899909b257a4b228501095559164ce94a11332136402691352bd25e4c04385192c8a4bf4b8d57b39332677c9e797b2a63f2674a508999132e677c98f83e3279e5992a50d1d113361b4c4ce94a123a2266cc249669197259dc4d19957133e20ec90d8ccd18524d945f6888f22e6424c3248b1f26a24dd49d198c52ff248acbd2936322265e4cad988a312be24acc0e943105e6592460090db1b0644bc6a291631b2a57a428c808732825efcbbb95a9211640fc5d2923d31065f5ca5a907d26d65b1c9bb8ec31a166244c8d96e129526a24c69980d26763b44599962707f60fbcb674ec396962d247618693257561264cf967713464d948e8899b32ae57a4c24899caccb45747c756cfaf7e638c10a95392d9e00ec158916cb093265c98f85190a7e027c1f99ae5309202ecafd9664a943267ca5093652bd24c8c4ce5665acca5aaa991c99707e64c8c04f853f0a320d84c249ae5349602ecafd96aaa94314fc86d899f26ca47444cd9677134656cc451995729425e8490d9649125624c43ae92f92c7e267491f95bd2d0a5a4428c836132825efcd3693c72c4a5754ad4916d31e64654aef882d256e4c0472d990928114be697c851913394be697c808713394be617391d11336267cb3b89a332ae486c49593652c92436cad988a32b5207c410c903f133a4e2c1b083e32bce4be474684c531e5436eaf4840f22aa2672bd0c9372435672ece58bb5133230a44cd9a0f2f422cd43dd9af6ab67268420795e922aa26728e8d1d113394ae64d1955b11462654c1b875d35a96c4e5d2902117da2ed4c92949f31ee3004ce251d1a3a257a4d8956a3974a2ed458e8c0126716c4ed898996a3a326748e896a32ab64ae4ac395b32cfe14fcb3b89a31146267c447895f132a185caf4915535ca436c72799531f3e3e8c10b91471e261a04aab80a11d613e7e447861732a6268c7cf82e70fe6214c86c91970d0e477cc809a7a9f3f586c47788f111e64fecc6e98a71f3e622ad3dd03f2cb9474695c95b32bd226640d3827d09b226748aa9ae50846393c8e89a7aa57357a4b5195872b6659fc95c89992a92099429f827d1cde664c0d38e6d290e13644ce8e7927154ae6ad980c70a7e59dc4d196a32ab6228c4cf9587111e257c41d89950c2e57a47d899532572031cca98e6f1f32268c451895f1e0e3c3c361983511e2136c97687f528da1ae471d92bb2b32091c10652b9a28e3c4c34087b91d62214cb0d944522e556cead992b9133956ceb5195e92b6659dc4d1955b1146561c4af90bd28fe26644cf9587111e265430b955b1346108486d957332a6428c98e8f13228e4fec361983525da5cf438b925ca17b45544ce525d90a64972ad9c53f2cee268cb51955b1146267cac3888f12be20ec4ca95e92b6642f47a293c7133a68748aa8519257245f4d0896331f4662048b89a6f13315a8eaf496a30842108c8bf93d12ae63dfcad99208ad472674af49154a7a303049e85677abd2105cb3b899caccb266cb3296a2ab7b267c4cd86312b7a485a9b2d36524094d264af891326915fc64cb888f2fe156ce13f899d047a0924125899f1fa657a44cb863105ce56cc173899d0a3208f412592452f266a9c1f1808731363a9c1b092c336065afcaf3833f01ee396cb2e8ef329b956ce4ca9a392b0e4814aad95b32c5a51744af9a5b1f723c74845971d1d4e428c35c905d1f2a4fec89287f30da6659ca1292ef133250ec1439a2d09863ed476d4f1d932a68e4ac392052ab6265caf495b32c5a267c318945d34b63ee44cf95e90c62561cb8c962d2ab668e44ca82e7214641749fd91250da61e0478e86d930b62664a2c8f912d1a3d649435125aab668e49fd89952bd2428cac3895f2c5a5c9c3ad875d224a4b547d98998b4b7267c4cb8631107645cc4ce9609253e1464d2d81ed2c72422c173899d133e57a47cf833f2a16537c8519af127b65054b27917d265e659c76256399e8a4be4b5f9638b5e34fecaf4944735ba4a1c495968d35e14af68449661035e45fa8aec36b22b93d3e2619714b5d71e74d755065934a4194b7850ada15a26927bfc99b04c63dfac49c6230c2e624a99bd70b0c62185caac899a9ebb266491e8bb5174a3d7461586310c46265c59a8b1f29fa4cda7aec999247a2e9481799cd176a683cbd08b351eba4d12a50c75b29415fce26897f2af6303dc34392b2a7831eec9e097b0ad6f5adc4d2501d9c7a390c7229730b4df2654311955b34de4072763cec71076267a763d6a730ca2674ac380872e4254bc1f18eb92f855b9e6c189a113463654b734eb989b23ae2734c2e7267939967328e6901ed5366a6c923d13315d1eba38ec71e9d3ec64898fb0acbf267c05e965ea25b251c4d253df90762692ac6d58d13395ade41d996aa587267428c8361258553664ce94d9010e67b4d29907527162694c0789a107c6))) (q (ReplayFast.packedGroup 6 0x431cba6573fa18e5cfab8cd0c72e3156de86395b6abef431cafb562ba18e58aaaa5d0c72a9555ee863957aa843431ca105437a18e50da925d0c724954fce86393f313495f8e86397e29eef431c7bb50a7a18e429a856d0c721594a3e863928eb5ab431cd6a53dfa18e4f7ace5d0c7339566ee86399baa5d7431c97555e9a18e57a2896d0c7225963ee86395b2acef431cb3b51a5a18e469293fd0c724fd49e68639278ac4f431cb495a51a18e6942895d0c72b0e0b9c4ce827d132a455ca29955b034e5a34b929a392b6641848958fa105ce0fccb1396a7207d44ae8959146a2e3431cd1c955b2b66561c830914702f6116422b917131f63e547d2976c9e27556cac389951e261c54d835725a18e68e4aad95b32b0e3c1c78592bb2e4a1c6cc1a817b08ae083ab73d0c7240a2fb49a89a4f274640b4897994f26b632e4b878d0b133a3eb46c18b1d293e3c7cac5922b176a5b9cb9990f332364dcc5d28c01132a554ca6c8b331f6e499cd1c98d3275e3f246a29902ae6744ac4ce56e7997248145f68b1d293e48acb738d0b26a24e8c816912f329e3c7cc8d9891199a52d2b73d0c7240a2fb49a89a4f274640b4897994f26b65c3c6858fad1b062c74a4f8f1f2b164dccb738d452dc13eb68638fad05ce561cd1c9733132a5a5c410881f133e21ec88c955b20c256cc85f8fe9097e43948639a392ab656ccac389950d721cd4c1a943b1fb143968729709218e3eb44ce958734725becb9989952d2e205cd34899f10f6185cb3491192ab64184ad990bf1fd25ab48a38fb91e123de4b505733ab0e223c4cf56fbadf626727d6d0c7133a556cac38995133e4f7c30b888f1f5a22f445f960920453eb686395873472556cb5b899ea0470b9c9028529056e12fc8118fad2b4e5ccc84e5389aab62654b8494cd0daa3d6acdfc10f02260caa816d20517da2c745d2902d180251aacbfc04f09b2561c04f997f337e4e24d3d83af332539767ab97d6a18f431c4ce5a01b4023974c095a139f7a636ad13cbed180244bcd1359d998563932994cccd265149962d7909d1fd65c2488d9265132e3f4c44798dc9e13265c44799529e0b3c1478459a5b5a66694aaf4f0992121b4c78499d93426669684599a4b1b7636c9bd99dd20b14afe1f599b3257d4ca665c9328ac1733345f6960b1a3e632cce2935b1fe243ec7ab9a36a66b2ed45d298cb266a6b1acc5c73d32395126c60944933164162c8dd91b1339423e1a4804507de423a766cecd06694aee78786b9257564d6ce29934aeef38fc72d9a7aadb70fd416596dab21f643c1065aed9e3e6bb29bfcf430de5619e68f905530cd645ece2980cad674c7c99a55d7810e0f8c07b569b9f72191490e5a679b065b84861d37326ef36544d189a11b06458c9bb5137a48a266cc328999226e430c7bb558b9a1626748839aeca4d72e94369926a9c9b30047265a27a8d6689acd1c2631ef148c61f99a76acfb021c10b95a92cfa553c9185a27afae63dc61494d9313d3f8ebd88fe2a56326549ce89a32ab25bb4958549f974a40bcce68999247a2ed49a2949f344d58869ef972127aa561ad3dc2e734f542c6b9090b12c4245d29f2c33b067a4f94cd15377a6ee562c82c5049b2424124d33576d85ce5db2b4cd6992d354d969b292452bad4d369a696b3322d41669a6905926fd6c1ec1b9b06af8f5f1cbbb89a4afef5fdc4cb591fa40a647a95ed2bd1335451e8a3955aaf5f5ebc4cc51198aba44644d25747b04a5d1ab2fd65f13494f064cd93c113494fde20b93f7134942c6b9090b09ef349147bc5137a6ca6af2d2fd36534be2692d7bdaf7226d6a7e7449a9f13494f0e92293c31349618e9229862ad974914b6556b1a48a46228b3d24522cd54be922952ea163511cb8b5a0f974a683a9a6d34d2161491692292049d133a249025351a40a2fb458e935126e94746d1c91632ab54d369a691d12d613b1e76389a4a6934d244d25049a3a241227d8cfb1134941668e89058ad674744b59593bb276269294fd29f1349431e8e890c6a86350c44d25177a2ee269277ecefd13495716ae289a49e9b3d344d25addb5ba2692be2d7c5134960a6c1489a4acd359a44d2574dae9a2692b9fd73f13495c66b8c89a4ab6f56dc4d255f7abee2692b15d62b1349552eaa589a4aaf755ec4d25421a8422692a1bd4371349492e92589a4a14f429c4d2528f90862692d6ac8ab1349672e42289a4b37725744d252eb92462692af4c75d134956ce45189a4acef252c4d251a5929e2692d7bc8b313495a4e3ad89a4b3135d9c828809f22da3e4c86599892d2549ae4cd926b35ed69ded3b8e3d1c82469298fd4d9185147464ce91d11852267c9b28bed263e2c749a893752cee268c4cd95b32bd24bacab798c52a4e2ed4ac3883b12be48ac4ca912f1a8a228c8b18d95174a60dc369923d22ee43acca899bb33964d14d6a928f31ae300459a892b303a5c448488f0b1972634c9338ccd23ae44e4c5b907d26d6646c9d896e121f23ef480f94a92972360a975c99f32bb268cac3895f132a266c45186d30f3a6574ca887270e0e1c7c9748f5b25d557a698f899909b20b9cac3853f2bd20f0c1cd839907260f1ccd08217288557a6af491550842266426c82e7271601fccaf89991db612ba98fd5e9133a4c7c8aa84212942266497e82e7010e1364d7283610a7e) (q (ReplayFast.packedGroup 6 0x44bcca78b1d1f5a2edcd6d8ba5268a689c5f694d91856635ccc89a4f26b65c44aad9607199a6262bd7cfad133209f40d397af28d13f26d1c8fc92eea636a7d6cfad21d626527d6d20517da4d44d2793a3205a44bcca7935b132a561c94f8cb92e1e26746a28fad1b06342cb7386d318565f5cc1e958b2d8e48149a893a3205a44bcca78cb92fae534c5d2922b17da693c9ad970f18024744aad8b1d199a52d4c48960732365b84b259059243e6304d4398d3301a3b447948ea0adcf556cac39a3931f65b9c4cf93df359e3ec44ca888f0c2e45cc43b97332cee267494f922b240a2fb49a89a4f274640b4897994f26b632e4b878d450aae156c7d68d831a160b9c95c99492e121e743d48a29185626c4a2297d71f565464a69908b2e3a3334bb594b52c0e1344b0e95ecb293556cac39a3931f6267c9ef9acf1f622654447861722e621dcb999677253e42dc58e9949174a48ac783920517da4d44d2793a3205a44bcca7935b19725c3c6a28fad1b06342ca6c955325724744aae955f22724cbc31f8fc7133a561caad8995253e48ac9028bed26a2693c9d1902d225e653c9ad8cb92e1e35147d68d831a162c7466697f932a6134426c99832c0d654e4ca96e72b0e4a7c4ce899f111e4f7c30b960905ce6b5caad9a3931f66b3c7d8917310ee5cccb3b90b72572654c13f9587133e68e4aad9733067e0cec19e8e550ab65964b6e4e559caa6a6aca9ce8d2eca13147ec88b92c393f1e5998fc732a63ac4d139147014260f4d7696c7199a52d4c48991b2dc2592c82c921f31826a1cc699abf2d453c1e7839a391e16556c4ce96e72b0e267cb998995253e223c9ef8617257663ec8ef922b199a59dcd678fb122e621dcc9492d1257249e465c8d4513ee3eb46c18d0b05ce3c3ca1993b72d26116c22b9a92ad272c74ca4920526a24e8c816912f329e5fe45f69a4f26b65c3cd1c95872572556cb03969333b252d29dbc99f132a561c447861727be45cc43b955b347263ecd6797332cee267494f88f11f5a4b447d899291e1e24149db97c51e0e3c2c95d920526a24e8c816912f329e32e466697f923be48ac7d18bed349e4d6cb878d451b06342c1738b1d1d6219f4d3b9607352e660ea4f94b4b4ef5b34d6f811934ed3c3eaad86b91e1e68e4c7d9983210e3d64b7b938f32255b9e7d69a392ab663ecac389952dce16bc48497f1330661bc88e881b0daa429c4cf888f2f815fc6bf8958734725b9c7d69157327659fcc1b9a692ab624244ca85af31f6267c447887b2a22499435a95a52516465cd1c95872ab60b9c7d696e73276267cb3f983731f62654bf8890924ca1ad4ad28f9925721fcc4778fe92c5654ec95a9ab52c3a0c0c7278330a32f465cacb92deafe368e4b738fad306e556c484899531f63eec4cf97f12ca23fac3d886eb2dce26547d695873472455cc9d9a690b5e556c4848fbb30de267c43d8fb1048e59fcc1b98fb1fb21ad4767955b121226542d79587347223ac48892f51066205c4128827232e3e54b268efd218a463a767d5a525be3b3c881912d20615fc6b73899505ce2674ac39157327669a42d7955b12123eecc37899f047e06bcb3f9837232e3e54bf896a127c20b1424f99bea5bf26548cb8f950bc64b7ac9dd8372ab65b9c48489950b5e3eb4d1c98fb2b0e64ec7dd986f133e223c7d896510f623f747e9827f28ba6434c6e8ecf1fd6440c89686eb20622444bf7593bab0e64ecc1b89952dce16bcd1c955b31f64ae4884931d26921b4cc0f955f225a1cec39b97c529924b7298ec2e72dce455cd3495872ab626542d789092212427435c86b5263a60dcd1c98fb2572425c13f899f1e1256948a3977909a254ecb6099e6aca3265443d9a391f62556c48485af31f6557cb2891690e765f147675837932a185c4cf5a69aab62424ac39a39132a69a440b88251dfa60dcb86861128da52cac1bda39132a69a440b9587104a3bf4b268837106a209c39c86812ab660dc48485af31f64ae4796975f231e446c7dd9abb1fb24edc35a8f2f225a429c93f511bae12561c4ca911b1d75455eb73899522ae6084a2986812ca2267aa29d6e705ce561c4ca955b1212455c13e94532e4a608489591710cfe5fc44cf56e7a18e2654b73982104fa069c1739a392ab656ccac3906109b25a34027912b306e4024d83992732ee1c4438d92e8ad1b0b9cb73827d132a455ca29955b034e5a34b9298212b0e3c4c8b8867f2fe2267a95cd0c720c158868639620a26f431c89b595da18e65744d25693a18e5a4c95c89a49d8f431c76356b7a18e5adab99d0c72d6d5e6e863979aa0cb431c8325607a18e581ab6ad0c72da9597e863965eaf23431cbc889a49d7b431c75e53c1a18e4f029a4d0c7269160fe863983e9f63431c7d84fc9a18e3f229dad0c7276948068639200b59f431cd67593ba18e64ea834d0c720d149c68639270a5f7431c97d4efba18e3bec4d259d7a18e675aba7d0c72e9e269294fd0c7253d394e8638e52a863431ca185177a18e45da77ed0c71df9571686395c4b2d7431ccb54e55a18e39544d24f4da18e3d327bdd0c71ef56bde8639af6b5bb431cd6e4f35a18e3cd44d25abda18e6af2d4fd0c7353d5f1e86397c6af8b431cbe2581fa18e607ab78d0c72de14f0e86393c2b22b431cc8a5829a18e60a2bd1d0c72f4559a68639668ae9b) (ReplayFast.packedGroup 6 0x3eb44cb828535025c249bf8cb9296a6244c8d8d452dc23ef417391d12daa5ccc4ce993f34aa581c6c188bf117a22eca6c8f471e9230049738fd9225e64dcc4f5999b1d61fd4ccc961b1dcd4dfe4ca861d0c42556cac39a39308a16bc4849aa91e364dfac1acfad306a561c819967f316940ce666922b240a2fb49a89a4f206632e49d1935d26c6342c816912f329e4ca4ac58c0134aa36546a28fad166a30a4beb94b53122646cb708fbd276a6a1cc30980d22ca556c4cf9a5532ba60d6666922b240a2fb49a89a4f206632e49d1935d26c6342c816912f329e4ca4ac58c0134aa36546a28b1d306a561cd1c899f13325744aad96b72cee63ec9ef9acf25725e8cb1399d7132a188cd2a87790f0244ccb0d87f30fea3e44ac293891eb6168c99890b6ab0b68e4ac392b934aa556cc7d89992266586c3f982cd133e5e8c3bc8b1d2b0a2ed48198cb9199a48149a893a3205a44bcca797f924562fb4d27935d26c6265431182e71a1626746ca8d451f5a2cd44cb91d123be48144cf955b2b0e2674d1c98fb25725adc8d6994134aa2664899961b0fe653648198cb9199a4d449d1902d225e653cbfc922b17da693c9ae9363132a342c6ca8d451f5a2cd44cb91d1163a0ce481f98c92efa527cb51983ea3bf5d948ef84d50996475cac49a27296a41246c194df31b20f6c1f09896b06b30a4beb94b53122646cb708fbd276a6a1cc3096c33019454e8eb9153122260d2c1fcd83307d44ceac39a39133e2664ae88b1d2b0a2ed48198cb9199a48149a8955b274640b4897994f2ff248ac5f69a4f26ba4d8cb5b9677132a342c4ce9a551b2a35147d68b3523a223c489988bb2b12360cd1394b520916956d2a9983197240cc6158f57330632e48198c2b240a44bc5f68c01163a3b44c06899b1f5a265c9a89a4f2ade40b4ca7935b217e360c268922b05ce68e46a291d12e226644a528ccd31315296a528e512dc25b1c900964b1f5a265cd58827f09a20b9cd1c84bb0986474cbb2845d1ff65abc107908f2ed5592eab8845908ae5d9419f96aea067561c4cf93df3472556cc7d92b9132a675cbd196272d21660e9028bed163a3334d2a9983133e40cc6158c2934aa42fc6c18d45240a2fb49a89a4f2ade4d74666922b26c6561cd1c955b31f64ae4bd1962733ae26549ef96911a1640b4897994f2652562cb6397f91f5a265cd62827f29b22cd48e89891294a5b84b259059243e6304d4398612d4643b48dd5033a40a2fb49a8956f1a8a693c8198f5734a63334a5a922b26c66314bfc94a526e2394683e958ab4a73334816935134a655bcc6297f9294a3944a5a5a539a1644bc6009a53176a3eb47948996b4a73514b708ba534a53d5e8168f572fad5296915907d3236342cc48501fa05a44bcbeb5a559f5a69544cb5a53ab0e267c9ef8d451f5a265cd1c955b31f64ae48e8899534a6407c82c921f318252946c182e72456134485f908313363eec93c862333ae589cb4899f3133a6b1415b9347081612fc7d689972d3e43b48c097e6a68f4d1ccf699b922da1e74049975320894d1e7d68b35240a2fb458e9346b4a740b4beb94b51a8a3eb459a8997240a2fb458e989f33da694cd62922b1f266244b4f97e5350d627e58e9345205a5f5c9028bed313e603473d9327350d3eb6aad958734723eb44cc82e7132a267c9ef8617111e5824b9991ad28fe2ccc144997ea8ff4744a3f8d832b0e48145f69351349e4e8c816912f329e4d6c58e8fad176e6b6c5d29345344e5c446858ccd358e562c6a296c72456265494f8cb9296a6244c8d96e12c96554cc699a873182487c9a6547fab0e48145f69351349e4e8c816912f329e4d6c4ca929f19725c3c6858b1d1f5a2edcd6d8ba5268a689cc1e958b28fe30ac4cd94d931ae63c4c8d8d452dc23ef4173899923a25b54c699a86a8ff51fc4ca955b2b0e68e44ce899f111e4f7c30b9609253e0b9cad5932f056e12fc7ed9733117e22f445d8fad13324814c7d92b933ae5684d6994232c82569c3fa8435086245b4ccc9a492bba6914949547faab668e4a3f9587133e5ccc45f88bd27be0b9c4ce888f132a185cb0482b7097e3eec4fb95a1133551fe685899d1f5a2664173922b28fe0b9caad9587133a3eb44cc9205132a1854d7b81ab249612fc29493e7247610d403f9a492fda267cb34903f27be5062925cd83249551fe4cd81a728fe5e9cbd78d831a8a51a2925cfad13322654d7b8615034e492c7dd99b72ab6561cd1c920517da4d44d2793a3205a44bcca7935b163a2edcd6d8ba5268a689cb888d0b199a6b1cac598fb2572675c91582e7133e4f7c44796b72c12681c8d68cb9296a6244c8d937332fe556cac39a391a1648ac9028b1d1f5a2edcd6d8999174a4d14d138ccd111e4f7c4ca98fb2572675c30a9af7034e492cd038cb9296a62449a893a3205a44bcca79ac71666554cc6993af1f923514d435af7933e3eb44cc97a71b06556cac39a39240a2fb49a89a4f274640b4897994f26b62c745db9adb174a4d14d1397111a163334d63958b31f64ae4ceb89950c2a48ac9ef888f35ee5adcb049a07235a32e4a5a989132364dccc8f8fad13320b9c144997eb23f2cccaa99861275e3f246a29a86aaa72e947d68bb7240a44bc60089952aa62c74c8f931f1f6d57764cc84d9207e3e4caee958ea8d348149a893a3205a)))) (q (q (ReplayFast.packedGroup 6 0x5ccc82a8d4534cd66ae6a29a66a95b52b4666922b19721eec369923d174a44bc6008bed185249accd598d3163e62dcc8d93b126e6403ca248d4521f1411690283e3010e46247c089a3358a3e4c8b697312932024c924904507a60de413c828d339d635e26882cb22f549ae91e8bed185249acc6b4ebd98523af48ea96f8b01f603c9024f81a40a0f8cd2f5a99859615141e39193012e43c2c20c54506c60274d569840ad672e94b599a98a79f3f54c449448b0cb4814c32980f13416196c328bed279e2ccc83993752746265c8978c0126aa2e947c0935b1f7a26746858e311a163fc4c63958a9c63347c8838ff133d53ef65d28fbd279e2ccc81098651f023ae44ce8e31279e2ccc81098651f0248149ef9865133a021c6858eb9279e265c5f696692342333465c9329134648acc8d996b312246b4a5a94d51c9a45b4b658c289c634154902899d07c6342cc328bed199a4ca4d638e4d18523af49ce96a71c624d447c74fbd9f7a3514b704fbd9f7a5342c63d66926515346a689377234348140bd84d3133a3ae49e789970c6261948d08545318e0b9c16595ed314e085ca17941d24920a2c1fa925b2ba63ed4857541da40a0b9c2a2817b30ca46842698217285e5074924820b05165b04b2e966727ca148423f8fd0b14f481416595ed133a021c7c9953329aa629c1f8852724a542be29090aea9a3603c90255f1a40a0f8c261923f06254f3e902899d07c64f3aa3bd205133a0f8c0439477055a57c4a6857bba40a5eecd0e5aa5a40a63ecd525a1dae426872d2fd205301e48149e78999353e68844d091770da626740439a5f1eee69841e1907520a239a4ae1998b0b4e557ad2fd3cf13326a7cd2f89a1240a267404398fb34421b4c1f9809f30565adcc0f85492f9e0afc8288f931f1260bcc8e94032b864952d2fd20529320f1c4ce5a9fb53e268415b899cb53f4814c369a21353e4f7cd2f996b133a46b415698252be25342c12d20531f66884d4f899d27be65acc1282b134be46b4b3f920520a24ae49e7899905ce68841f9809f32023e4c81f86d3323a500c02295c32f16578c92a83af2b916a7e902809f07e64f3c4cc9a21353e267404382b120a264047c986d3305e6474a0180452b86424ccf092549f1348147e98f890f760114cb45a9fb1f62674723986d056e48149e7899934420ab410b809f07e6511c17394d102d6056c3699a9f042257d48af971d24923f4c9c29205010e085cd108fd304fe0434080918d22223e3c7cd816b02b64f0c36995f522be49542a491ad2b6e607a9c2c53506e60de4b24938530be5fdc1dd585fa40a085c04f83f32cba0cf417d8e8924921b4cc2f828d04f23ed4a9b85210a6a4064846585fa40a38fcc2f9a9b2c923a52c36d2051ca661b2a68d2051f1e5f54a6853cfa40a013c14493cf05ce1364cb6996322da2674d21942f34f54f3e9e79716acff4814131967f203a61a29e7d205133a4f3cbca970904c65f549029a2133be1b4c849998eaf2b481404393cf05126194bea817523065e5426c804f34f55c5e144899d2e2e0b9c26c809f32c641dc83a5351a0ea4fba902d20517da4d44c1a8c2b2a4e55bcc62902d2e2248acd2a8d45133e68e4aad95872e6626746859a81117a360c666993f2c0e52d44848cb8b503556cac39a391a1626744cf9733240a2fb49a8983518566a04a93956f318a40b4b88922b133269546ca8d4531f64ae48e890c70fea6114b0d8cb9199a22eca6994b5275d431e4cf8995218e5c34aad95873472342cc1a899b27be63ec95c9279240a2fb49a88c2b163a6a04a93956f318a40b4b88922b34aa36546a28fad132e63ac78d8f4318023334897827f358e4224ac596871da232e4c069860a75f360c8245861b0c24eba863cccd218e32e4aad95873472342c4ce899f2e6648145f69351306a30acd4095272ade6314816971124562664d2a8d9527be3514c7d92b923a264fca5a90491b0622ec45f961b1096582481150c7a18e556cd1c899f2b0e5cccb3b98fb27be6b3cd408bb5133260d44cd94d9185669547d68b35240a2fb495c8b1d132a48fc7f498d7111a454cac450c7aab6561cd1c8d0b133e5ccc9028bed26a260d46159a812a4e55bcc62902d2e2248ac4cc9a551b2a3514c7d92b9132a4c84ac58ccd1cf64ebcc8d98d334ce21ec45d961b218e43a44d253af9a1639ecc4c991b350e4ebcd09502db06a30ac8168e5cb50333347d68b35163a2e94aad9a39350223bc4ca88f123ae40944cf95872e6622ec6c1922b1a1626749028bed26a260d46159527203e55bcc62971113365364d2a8d45327e581cc6b9898b5036a047d68997009e1364ac3899f27be0b9cc1a8c2b174a407c4cd94d934aa48145f69a392ab663ec95c8b1d199a4eeca5a9899197248fcc6b99f7268a586c5db53bb999a48acaad8d0b09b22674c1a899b240a2fb49a88c2b2a4e407cab798c52e22069cd2a8d451f5a265cc9f96071b064eecbfd84111f8a62d2d40d8351856407c4cf8995199a561c9ef9a392ab663ec95c92791336069c7d68997050a6a04b84937f197252d49028bed26a255bcc62993f09b248ac685899d2e66549cb889a551a8a581c6c193bb11766664aad9587347248145f69351306a30ac5d29527203e55bcc6297111a16267c4ca8ccd358e562c91593df31f64ae493c899b034e) (q (ReplayFast.packedGroup 6 0x3e5e9ef86391f2e6944c3289992c92265c369980f1342599c4d1899d31f65bc47c091ad28ed599e90283f305ce1344d6285450596599cbf999612936496c0869989051a09e4a4c83cd2c256116b249845215a507cb6082e73416265a856c99d240a57a4b139145301e2684bf19649132e6114bec8ccd215a57dc7ce8f77355261945da980334a22fb4ae393a3225e30045d2902f339a51acca7935b133248f4a7e8b3536265c446c18d0b358e562cb48964907e6265ab48cd452d225b1c58f93391cf6646cb7088511d7a212cc0f93a9359646b4d4395fb1e0a61c497d5aa9b08a2674c0789a131f62424af49627228a59244cb986513321b4c7a697d935525bc4d6795d10c72169c8d6967724fa42dac22d649132e589cc22939b30ca266485683f3199a57a48a294372d82169cc0789a1134663ec4848bb5300669445f695c7274644bc6008ba5205e6734a35994f26b648f459a9b132e221b4c4ce8d0b358e562cb1893df24fa5bc4d6795d1235a59dc85b5631a40a360c82a963126e649ac9bb8e7b1fa942de85b99a4b08b61944cc980f1342268cd28923d2c9244bc59a9b1317da571c9d18c01174a40bcce6946b329e6114666899d1a166b1cb0590551a8a699ab24d20530ca266436996272bd2603c4d086312c9241148a294672a2224249479ad50fca57dcbff8fb1240a1344c328bb5300669445f695c7274644bc6008ba5205e6734a35994f26b63fc4666980f134241144cc95e92c4e4514a3387e535aa4a3c36996490c6248f46c1899d1a1659f46a2943125125d3c68f97d907ea2c7c88399eb1666527cb639ac720aa5b84a2498891cf64ce4a4682e733c53ec64d18fb1133a5f1c97588d12c055f1ebe3981f21165714896967711d66752822c99d240a6194c019a5117da571c9d1912f18022e9481799cd28d6653c9ad8cb92e1e26643699649301e360c4d08087208a38fc72382172b523a548d69a9b16666714c7b94d3303a15144d197333336342c99494b720aa3f54861581da40a6944c3289990da659248228e95042e4fb4c0e912f17da571c9d18c01174a40bcce6946b329e32e471f8e47010e460cad491ad35362cccce298f729a6603c4d0954f24923e8c1f1918930064d6cb8787bb0c62082c050809d20b6333491594b520fa3944b5b9867234e481482d986513321eec318980f13423e74d6a8f8f1ca600e493192051d565d140a6940f2a72131426a8ef1095d498e931925f07ea69046a29a66a34f42b47cb85b7234e3e3cbda925f11125bf4c7d9abb0d1a5d14aa59069120e5082b5bd86513321eec318980f1342223cb5b83ab205250aac0ed20534a261948228e3f1c8e085c04389990da6592474a95a9235a6a6c7d1981d240a6944897986517da571c9d18c01174a40bcce6946b329e32e48228e3f1c8e085c04389990da659248c18e952b5246b4d4d8b33338a63dca69971d1d3a390cc01935b2e1e603c666922b2bae52d401c907d1ca24fb41028f95240a61944cc86d3301e2684d2880872c92553c05095d7007a546401c83e30f7618c4af493df111e5adc93191a7134652acbf196ed359e5efc73799bb231a47dcb6b890729e13e56c33809d1f1e5bf46a29a66b03b082c2a48545240a6944c3289990da659243dd86312c4e57a4c0789a1134663ecd5d97bf303a575c9478f771f2a00f4b9a85b710c63ce2d4dda9b01fe041c1085a9bb53648141f1808730ca2664369827f022246348495045a40a0f8cc3289990da65924173904535ae575c828920505ce0f8c8229ad730ca266436996492bae606c4d184d121d64814d2898651332411431886d32c92021c8c4981b13465b6c447901d0a4e481410c82e707c66b5c2a29901012e522ccd9949d321e54e41f89666a1d75ddc7c955d7a40a0f8c04395d721d64adab6dd2053036268c17383e3208a6b5cd28986513321b4cb2480872312151416596db203a64041e380972326149ccd9949d25ae0dcc1f899ceadb71344173986513321eec3188f93207e3f34b6d920530ca266436997b10296605cae156dbadb6495a875d81721d5606e90282e707c64114d6b9a51010e61944cc86d32c921eec318980f13423ec4d5d981b1c7a39a48bc9447098a12ec26198f3235a44b4b3b982903e2571410e93fb11d6536c7c590e71f522224bb584d51f0265f2c79d205098612ec2629447067e38f4c3289990da6603c4d098fb07c66944b24808723125cccba498f32116553c95f81ed042a5dac1b993d309aa150c1dc81fb2eee48e4ae1d5c32125606e90283e330363e4cb98908b1f4246b4d6e97712a954116902922b30ca600cd288bed2b8e4e8c8978c01174a40bcce6946b329e4d6c65c970f13321b4cb24980f134200ec66697f9208a2cccce298f7296a41f472898d3240a1344d28912f30ca2ed45f695c7274630045d2902f339a51acca789990da6592401d904516666714c7b8039007a0b9c1f1808723121eec318980f1b062684a568e451f4a0ac419c82c12b4e54cc8c2917b1f9a13142618f39299a1bdcaa7821527a552b690284d119723334bfc980334a22fb4ae393a326b65c3c91594b51ca241f4173948d30363e4c84594ad0ef24274262957108323a2ca4158d39346634c15899ab27265adacd5d0553355634e902986513321b4c4d1980f13426944b249731235a) (ReplayFast.packedGroup 6 0x155c7a752e5a5ca4812c44d20504c6491421e843903d957fe26595fe9e9f48144ce82631e9d4f569ea9204b0d748146c1899b1a8a347c8838ccd23b667acb6382e7248a2fb4615956f28d6631499490552dc2699ca2484d105965bb4c3598892ae2156c2ab94b709766804beb55a3a40a5bb48bf95732b454d0e9a19204b4a36944c0789a130ca26644ce986d132e18c43dd91c52cd2268cc7d9abd2cd2268cc3689971d12603c4d098651e6a2662d5edabd240a4b6c04393eb2b5159a6c3689971d1259a490291c5133a05cc71f9865133261b44cb87bb0c623a24d2891a5010e4b6c8c19841248e48144ce91c5234a085cd28986d132e18c4c3289990f764b6c0438545059605cc2688e89301e26840fa8f353475491e9239685240a26748e291a5042e6944c3689970c6261944cc87bb25b6021c2a282cb02e6134471f980f1342690419a92712e424f047b696b11e225d54924824d0502092476a953aa4e305cc26892712f06236446e90a0af074814043978325364fcc75151a5a38a1514165986d132e6944c0789a130ca266492291a5278264549fb9782a38b4714c3286d313314716c32986d16664714a208f871332265c318986317da55bc8978c0128d6653c9ad8ff1199a560c7e6986530da2ccc8e294411f0e26644cb863130c62fb4ab7912f180251acca7935b1fe26944c0789a11c823914a0098c31a8a6a94897986530da2ccc8e28f8717da55bca35994f199a342cd6399c531ed6a96d52899d301e360c6cb8d0b2f353f367e690d9242e342ca4f9ac6a42f4814c32899930da265c3189a51242e098c3dd92511fe62674c0789a11ef64154ac580971a8a3e4cd3382e72855560ec3689970c626944744899d301e2684ac19401057e53f41e1854521e26ab2ac1d86d132e3a24b349205133a61b44cb98651332694490b8631010e098c3dd92511d124e74ac1899d30da265cc32899934a2485c6a28b33238a51047c3863130c62fb4ab7912f180251acca7935b1fe25364666980f1b0626848b18d0b2b960b2c6ca979b36266b1aac1c9a32d761344d4c854505963e4cbe79a1107ea5bb4ac193b92c5e3e3cc3b8375222a52ba7e6d86d132e59a474450d9a40a268cc36899730ca2664d28921704c61eec9288ff30c623a244ce9a99273a3e4cb5d942ba40a0b2c26880a1132e5fcc1fa942b21b23f3432193bca9fb6a944d15401b0da265cb348e88ab972674c36899730ca2664744980f1342572cc0789a131f661b44cb9865133269447448f352801572ebe78f352b9561b69028e89133a6944c0789a130ca266417383e330da53f42689ac526ca021c7a697d924e215147bd976720a248c4d6f821929324934902899d010e0f8cd28986513325c1c9d9918d2ad9493692695f52e123e7416398ad29c61b4cbb28fc3247e0dc4182884d03d64874b4d926121163becba65231b01e2684d28899d29fa5f647bd85452ece13441739230a6cb53f4c0789a130ca26647a69364a9fb48144d194fd22ee2674c0789a134a2268c7bd8d0b30ca458c6ca8ccd1b062ed431186310c72351458f8b35226e2e94a8995412d6640dcc65935b1fe26b1cbcd5177a2ee603c4d09a51354a48144ce80871d126944c0789a130ca2664369890932a24b64d75982f335d45de902899d010e603c4d09a5107c63a24c3289990da645dc96c921d061260acc8a8f351eee507cc7c96c132d13a269028ccd301e61944cc8e8923b62fb4ae386230c62351458f8997166a3d74a7e8d0b247a52dc99a958b3236699cae38631132e2674d28980f13426b14afc97d90a8a3decbb355f9a40a61944cc899d2b8e1b4c3188997010e57e4311970707c669448288f93231a419c93b8fd32765571e9029865133a021c1f19a51301e26844cc95c730da4a3c9388549353e268cbb39ac520a2580490295c7353e268cd62980f1342694494792710a925d9c26882e7133a5e441f1821504360864a9a916d23d640fc01d908f07f657c4a9c5601adfa57d690295f502f23e3cb008099231a5b349265767aece268ad4fd205251e571c4ce83e334a26a7cc159914a51f4814ae3986d133a3a2404383e334a2603c4d0986513325c849ef99cb251e3d34c85942d13464b64c7d9a5f230651dc7c7973f058a56baae3d86513321b4c902980f1b0633348ed8d0b1d1244bc5f698652b8e2ccc8e2956f180251acca793292b163514b6389971332694490b8cb9133a2684ce2972731ee3deca5b9359279d5c9e4cc89970f764944b9392b0a93f2fb4c328999247a44bcd28949f1f4e6c4ad28c99d34a261944cc923d2c92265c8978b353626611465c8ccd296a2fb4ae393a318022e9481799cd28d6653ca69922b20fa589cc33980326b65c44728980f2fb23514d335627a40a59244cb899d07c6589c7cb8f772bd24cfc8329a9f30554cfec3289992c92265c99f86d32cce268a99fc99d240a3514d289865133248f4b24899729fa44bc59a9b13308a32e466694b5176a2fb4ae393a318022e9481799cd28d6653ca69922b20fa1e0c6148623163e4cfcc5b991b2dc2603c6c1980326b65c4472896c71342640ca244f97b08a48ac31c9a51225e61945f695c7274630045d2902f339a51acca78999247a59244cb8b35362632e4a69980326b65c44369980f199a52d483e8e511f2e4d64b338d4534cd))) (q (ReplayFast.packedGroup 6 0x21c7bf93370aae3e6c71999a31f225ed4929920532d6511c77e5253af9e6b241f584d10836494c2365337a40a69444cd9a21132e4e7499b8f8ea88f511cc1550cba40a6944865908b34422ccc4cd924517da30ac8d68e4d174a40828d6d20534a268846a2899b248a44bc5f68c0126aa2ccc8399375274630acc62935b04c6021c0f891ad31f65bc491691072e226b2668f8ccd327e6b24d3390551a166b1a845d205133649145f69a21166641cc9ba826331f65efc04381f1235a5bc4b8e908b245a4e74600931b11aa50e4b9b928525e61314a2396fd1ec6342cab9986b1f1d432e9029a5113364914131971d273a433c4d190cb132e4c34b5d8e87240a69444cd89a32196265cb5d82cb248a098c04381f1219e0dcc1bc950325a24ac2743ce87240a69444cd924504c6268c268908904e6672492498e3256254dc01c964e9d0f5ed4b768e8724315aee90289a334a2266c9ce970b01865bb4b5d5219a4323e3ab5dd205134669444cd939d219e5aec26882cb28ea4844b8c928907ea5f3c04b8ecca4774814d28899b04c6021c7bc9089018603048bf923b055e4862867d20534a2266c9228bed219e6884599907326ea693c4ce93df220e35146858d1f18564e8cc62935b228a3b1cb53908b2c425eecb879205133a0f8cb1089a13396204440f97e31d7241d4858570f99725c3ccf59328a28b4814d28899b248a2fb48679a21166641cc9ba9a4f274630acc62935b180226749ef91071a8a342c68f886310ca672ca1c8e4d2e2267ac7a79145199a3e6cb4190551fc54ca69948eb920aa3f3cd334fe3a40a6944d10899713362674043939d04c60f8cb109a672dfa45fc7c790891fc6595a7a7d205133a4f7c8838d0b1a3e6944615899b248a2fb4d108b3320e64dd49d198c5349e4d6ca1c8e4d2e2267ac600912f197258847a78f1f13425b1c93399c530193f8e01c8fe2a19f433c4ce563fa40a03040618263248a6ba2867cc01240a3334d288c2b133649148978bed34422ccc8399375219e6314b1f84d9287251acbeb993f09a236544d19a4f26b63fc4179922b1a8a4b94b85972b097e64d4824572ba40a266c1798ccd248a2fb4d108b3320e64dd4d27912f219e30acc62935b1fe24b9406080c30996351491583e309b250e4a3597d7327e13446ca89a309aa098cc71972b093a127c91d97152cc241247b98273296a626465c980d247e5b0c1fa8b1f07820364ab2572ba40a48ac4cd924517da6884599907326ea693c89790cf185663149ad8ff1199a5cac9028c2b133649148978bed34422ccc8399375219e6314a1c946b2fae64fc04399a320926264ce2980cae574f848bf52e5a40a132c6a2922b1856266c922912f17da6884599907326ea433cc6284d9287251acbeb993f09a236544d184d5010e098c84492e52e56668c824991731315cae9028d45245630ac4cd9245225e2fb4d108b3320e64dd486798c509b250e4a3597d7327e13446ca89a32e56124cce2980d3132412415b95bb0072459c7b389a0ae5748146a28c2b133649148978bed34422ccc8399375219e631426c943928d65f5cc9f84d11b2a268c131972b03626714c06989922ce3d9c4d052e5a40a09cc131924531c646449728f72a09326846c19048a2cf48ac8248f671b0541268b18d0b20914b96293855725c958feb1f89a122ce2672d08d20501866842ce4c55b050267228b3d20534a2266c8b382f3248a098c04398e3273a3de47b4922d042a5c0cb2980c33422422483a8f9305020afc15a9473066a4a9c24293d2ac7f48141799a5113364914131963f133a021c8ed8f69042e56a474a918303ea46b474e920513364914131808703ea422c924939d31c60f8c9f68273050254dc74680391f1e0b1415697e09d1b48141f18e8d062e1314a23974b212a45d28edd20534a2266c4ce8263248a638cb1f8087245633348ed8cb905e62fb461598891b064d0c81f9a211666351483993752ade6314bfc8d0b1e9e553c10a95a709764f4ccf183351f260b2c75c89a31b2a683c8b194b52091553e9028263207e0bcc922808731120f8c0f8954f235a5f0c01d9777267a38fc7348e8d01ee5d248ba82ad22fe4cb49dc57c3a40a4914131808703ea3d3cc7183e31f265f0c15f99e305626b5c8c2839f2bda0e7401c8f732d4a5f529a1cccd240a69444cd934316660f1c04b8219273a0f8cc8093ef28725b4cccb5901a40a32e4d288c2b133649145f69343166641cc9ba956f318a5fe46a283c7010e62246c183e32456476c72694b527de64042a28d0b2c0d640690292453202050410c809726124924a978e451c7a098cc7183e3282e46e47438281290600e4a9c5889a40a098c9229167311240fc907563f85e626749029a513442265c4cd963f264248141f182632cbe4a7c95892b332d60c24c155321a40a6944615899b248a2fb4d108b3320e64dd49d198c51a1633349908ba520414c8672693211e9e35141319107349e4d6c7f88c012c7e6c448978d1f33d64154b639a6731326034b7092052dfa69444cd939d3442265cb8580c32d0a678cd4c97f32b463e4ab70d52933895b1e9028d832d8e098c92298e320aa5b84d3394492d325302d88d20504c64914d8898892ae138fe902803b1c7e38f440f84c522f14cf690282f3288e206c99e55a7a40a0f8cad395909e9f) (q (ReplayFast.packedGroup 5 0x4d546159a21166641cc9ba93a3318a4d6c7f8579baf364814d28899b248a30ac5f69a21166641cc9ba93a3318a342c915992120423934666993ea0432e9481056eda40a69444cd939d2a52030c86596ed0a8a4f7cb9082cb09a23a548c983f505ce62728c9d20534a2266c2a2939d2a52030c86596ed0596134474a93df2e42464c6a2970b3442265c86792cd278e69ec17380df2d2e6b5cbb68f4eb4f748149e393df2e42464cd28899b010e69ecbde95e71cb53a56902924504c6085c74a971d1d3a11b272dce5b2d9154a690290cb34a2266c13192452a52422471a8f7f1a8a441c68593df1a3e30ac5f69a21166641cc9ba93a3318a44bc600935526b650e4726971133d60a041399721273a638c666968320aa699cb7684d124864f848c882e72ae612c27bfd20534a2266c9ce924504c66ba271ad205220e432c68593df1a3e6944615899b248a2fb4d108b3320e64dd49d198c5225e30049aa935b04c654a4a1c8e4d2e2267ac844828104e6265c9ce90cf1c6a3dfc6a285572c4248b49028d451c664e74131924531c6416caac9697307a4154a9b98d734cd48b69029a511336098ca948f4ea1974814d28899b248a021c13190cb134248b47bc939d219e6884b29923b132e0a04a82930d315e4814d28899b248a098c0438f790a5221ec9ea958d2faa030cd0250cba40a69444cd9245219e098c86585490a8a268c6ca8d0b31f6458cd1097bf1a8a265c10b821903fa48ecd158d832e324814d28899b248a44bc5f68c0126aa30acd108b3320e64dd49d198c526b6641c66696832f35432e1739205219e6944d108997219635144cd9245225e2fb4600935518562ccc8399375274663149ad8219042e441cabd970b25125c641fa99072c7e45b40ff97cf05960b14d64917f1c9a58a4a1c516da40a69444cd9245043244bc5f68c0126aa30acd108b3320e64dd49d198c526b6085c4cb990707ea441c131916d240a6944615899b248a2fb4d108b3320e64dd49d198c5220e5fccd648e4d174a40828b6d16d20ea46dc15f95ff06be602c0fd92bd0ab6155c80994731d96635ca1c8e4d359155ee90290cf34a268844cb90cb1a8a266c922912f17da30049aa8c2b166641cc9ba93a3318a4d6ca82939d220e021c131952928723934b88957b34223994a579ae931264b44b8c98d7359155ee9029a511336098c84481fb03f2433cd1089972a0a085410b916d20ea0afcc0592892af618bcbf1933706be62b4ba396f1076d4cde9029a513442265c31782bf1856266c9228bed166641cc9ba93a3318a44bc600935526b6098ca9494391c9a5c448448281219e3514a82939d220e) (ReplayFast.packedGroup 1 0x133e267490296ed1b2a268cd28899b2a52351406192452196342c9ef939d04c66ba44d08d8322c65e6c9029a51133649148978bed1802)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400001040000040200000000000000008000480a00000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400001040000040200000000000000008000480a00000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400001040000040200000000000000008000480a00000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 79, 87, 90, 107, 173, 182, 206, 212, 234, 250] 0x4000400001040000040200000000000000008000480a00000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
