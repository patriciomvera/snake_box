import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x79072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e324638c3)) (.fork (leaf 0xce19431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b45588d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x1aa15429845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc21742a81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe15c29847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ce38c63867)) (.fork (leaf 0x106a0b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10616f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc33857) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642b855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61bc35863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1622bc48831)) (.fork (leaf 0xea1742a853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644a889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3a473867)) (.fork (leaf 0xee19c2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619431823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10f1b3)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d85d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e334658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d432855) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c434831) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b819) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0xf61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x1822c457831)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439855) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c861) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2544681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1942a835) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619c31823) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5388f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d452895)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc2b837) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x17627c4d81b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10f195) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0xea15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d439835) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642a849) (leaf 0xce595242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xf21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2844f81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39857) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61b43584b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x12789e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0xf21d42a835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xda1ac1682b)) (.fork (leaf 0x10d1a7) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215c29847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc33857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca33462845)) (.fork (leaf 0xd619c32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642b849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f87d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x115197) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1822c457891)) (.fork (leaf 0xe615c29813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439865) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45a899)) (.fork (leaf 0xee17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1b435863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219431825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc31853) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0xea15429815) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161bf)) (.fork (leaf 0xc21742681d) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c437869) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc33837) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3184b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x16629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346284d)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4d897) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61ac32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d459835)) (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb212422809) (leaf 0x420740c815)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d432835) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10f1ed)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea2f45a835)) (.fork (leaf 0xbe1642b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a473869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x114197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1e22c457891)) (.fork (leaf 0xb215429845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21642a849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d454839)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619431843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x11518f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b899)) (.fork (leaf 0x1da1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19431825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0xd219c23827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac33863) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3785f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61cc35863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462895)) (.fork (leaf 0xf61b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0xd219422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62744d893) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1131a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61d439853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1642b853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7506a)) (.fork (leaf 0x1422744d895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043f879) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e043bd432d9682207c5748aca865705f41434329966a1e5c3f5432788e611bc0dc4325844a09043f643218f5a0c1210ac21516690c7e4948c0512590c765098a15036d0c6e49c893303750c6626883178c7e17da189c99b06250c564e889cb169906760ce89830627267c0dd430986fa06ca183c63f014209f2182c797142a1dea181cb350fea2fcc3f743018de21bb4597810105ff04a409581b885fb1904052827c85eb2bec57485fe85e719042fb42f18bee0bb6201840103650b6e1438b9705050b660c580a10c9a09f20cecb3912fe06744c142d787fe0ff40d942d587ae0f740dc42d39ff24022105c20b1c710b461058e36859f082c71a42cd841638ca165c20b1c6107760ee8d4e859307746a642c783ba352a162c1dd1a910b0e0ee8d46831b06346a042c1831a34fa15fc18d1a790af60c68d3a8577063469c41e183c2348a15cc1e11a410ade0f08d1e856b078468e42b383c2346a154c00b1a250a7e1098cbc8537084c65d427b842632e213cc213196d09de0b88c9a840b08146454275840a3222103c20718f908ae1038c7a83cb31b411581e518bd09ce1158c5a84e32ca4379425d917e2cea12ccb31014e129c08d425786f2163a12acb350fea2f843f942458f2a1fca118c7f70f0e1f3210dc11f1661084672688d71c9d082e71680011c5d07f61088b34805b2cc408d802d024107ee042807c83cf324c64a80958dde025459c41e19a2e071c68c418d9a6a34dc0c5c18b0f32063459e418b83162cd20efcd25171e349a0eecd43039a35120edc727166d044e6818d0119aa2e1c66b410799d6041c676400b801633f46758ced02ea002c0fb821319fa044c6568cbd199a002c109817119fa044c67f8ce319ca335466b8cc9197608c46554175970a3302089cced19d6328c5bc8ca4801709140898213197e07dc658820b19420814648817503ba077c0f081e703b6002c80390051841002e0058c2e83b7076c61e41e783f6311a0f0c1e718a9077e0f08c6483bb077463a417583fa320a089c21303ee05c4102820719a2334c6608cbd195a32bc6518ca5193a322c63e811303ca077c62e8c5f18b231340ba8c4a822731b46338c690226086a122c21303ee05c46738ce919aa335c1168ccd197a32bc118cc9b19262dc464a422d99ae33545c08cc0845708ac62481c1189508ae0ef8c4c84371d3c59842139966072465a41f782e2082c64f41718426086c0fb81e503be31bc6388c6918ba317c62c8c4d02e2312a10dc20718fd084e1028c8c8417082c10381fd1901082e1028c8e840f31dc0018c78840b32140e28c8683fb07740fb8c7283bb07840ee8c6283c3079c0f08c5283cf07ec0f38c4483f707ec0fe90052006307a0fec00b185907ee0ed8c3a83ef07740f28c6083bb07840ee8c5083c3079c0f08c4283cf079c0fb9003200230720fbc00b1855079e0ed8c3883cb07740ef8c4e83bb07840ee8c4083c307840f290011ffe306a0f2c00b185107860ed8c3683bf077461f81df03c23ff47fd8c1683c3002c61241df83b630ca0eec1dd03be3ffc7fe8c1883bf002c61341dd986a076e5958c3080172c9c611400980122f5c00541d980122f5400541d580122f4c00541d180122f4400541cf80122f24005400780122eac0054005800a2d7400341cd800a2d6c00341c9800a2d640034003800a2d5c003400180022d5400141c780022d4c00141c580022d4400141c180022d3c00141bb965a2ca45a441b996562c9c5a341b796522cb45a241b3964e2cac5a141b19646002a0d5cb170015069e58a800a834b2c4c00541a39562002a0d0c9f90015067e4728006833b237c003419b9136000a0ccc7a7000d065e3ba8002832b1dbc00141938e1e001a0c8c709000d063e383800682ff1b4c00341778da2001a0bac6a3000505c6350800282df001c34f800482db001c34e800482d3001c34d800482cf001c34c800482c7001c34b800482b7001c34a800482b3000c349800082af000c348800082ab000c347800082a7000c346800082a3000c3458000829f000c344800082970024343800a828719dc00441418ce2002209fc659001104f632a80088273194c00441338bb20022093c5d50011046625c8008822b12d4004410b8966002207ac373000903ce1b8800481e30dbc00240ed86da0012071c36b000903861b4800481bf0d9c00240dd86ca001206dc363000903661b0800481af0c9c00040d3864a0002068c31f0011033e18d8008819b0c5c00440cb86260022064c1a5000903160d18004817b068400240bb833e001205cc19d000902de0cd8004816b066400240b3832e0012058c195000902be0c98004815b056c00040ab82b2000203dc155000101e60a9800080ef02f4002407581760012039c0b9000901be05b800480db02d4002406b81660012034c0b10009019e057800480cb02ac002406380ee0002030c0750001017e039800080bb01bc002405780da0012026c069000900ce03280048063018c002402f80c20012016c05f000900ae02e8004805300bc000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16760f78b3283e307c4599458d8b1a2cfa2c3c587167d162e2c58b3e8b13162459f4323838e1dea003c0070645163e2c78b3e8b3728e459d459994762cea2c9c7cb166516163e28b328b031f34599457f8f8e2cca2beca3d167515ae0ec8b208ad32b445a0400980122c922b3cac9168115864328b368abf28cc59d455d959e2d022adcacb1681047608e8b308237046c59845558bf22d022a2c0090cf50ade2a2854b1695081e59d8a9109c6127a0bac2b702ea342c6868d031a02044c2aa81751a16044c6808d031a1a1d546768cf119b6081c0ed8cc08aab2cbc0988b3119d633c466d820704f71cdc66041758aaa09ec6768ceb02ea09ec675855d0aaa156c1038cdd198609e405481e704ea08ac28d827318ae2d8c62c455d84f633ac2aa8b2f19ae336c2ad820682eb335466d8175040d156e0638cc088273bc42098ef283d707ac599438187020e0c0d945599b0e1ffc6c4434986922cea090c1211661091659a87f70489146e28d8c6a84f709ec67a450d8a1a3f322abc50d1f95155613d8cf683cf079c64b40a98152329a2a1c04300ba0ec22a0c0a7061609f229fc7ed16690f7e74f83df1d4114f677889a11de514ee1d780e1076114c6404823f037614ae00281b88a53384c0f08e108a4b378c6df8dc68a473a7c49d8ea08a432cbc07c8b7d01ed147e55385c3167914761ae8536891b0edc5b083b280b7016c3608b3086771704188421984322cd218bcae115b62d32188c58d17761612154c99d13322d3214dc317168109de37686f1045b2cbc0808b6101f9086e053864904f9084e145828483ef17240d7859083c32cdc0f0831111162cd20f0c88d1661077e2fb8b4083bb0494223418d9666049417181ea82e712344d08b3882e314c459e412582e60cec599410792b6255c0db41059662086c5bb812481ab11c42368b4a8017077c28e81dd031a081469981e1053609dc005817103ee084c6898d011a2a330411681051982340c6808c93192a035439f8b2e820b326c65781071982340c6808ca3194a04143a58b30820f32f46558cbb199e338c0838cf884ef09dc66482a90226337a14dc2a902260a6c6718cfb0016345228ec1bf1ab9077e6b88d6f0a3a357c0ef8d608a3b081469782c105920ae60df8d5a840b0ae428e827b19f6081414d8ce48a3b344413d8cf519d633b46878d031712340213dc20519c2337c116820783ca3312102c1e504ee332a0f2c27b0a3a147c10282070a36079228fc1e7193114760548ca88a37146c5988c670d8231a228dcc6700b631a228cce1f000e388228bce5b000a397228ace6911ea39aa288c51116623cb42558f2a8a233cac4fa8f2c8a1f143c59d8f9d152a3e7a287cb331f3a16c47cf450d96763f242718fc68a173fa40ec8fea853f3fc40048ff2853709dc667829f015207dc65642778536142c0f382768a1702a465541e79926079c5978091192906fe6a881bf1aa22cdc3dc8d52837f2ccc6a981bf167d08467278211167a0d7c7264215966a088c02782148153328c0548ca48a133a647568eaf1d3e3a847498bbf1d15141e59c83f5066e10da282c1bb039206e2281c35707020cba280c8b9130d13fe35687ce89fb24f44a081ba89f73e042a48f8289f32cec51c8c01147513de4be8b3889eb09045a544f387e60fa40dc44f1891213be04f81b8891706042454257967e16fc12b44ed89c62cea275c5fd168113a622f80dd08c9139e3e48b3289cb1ee459b44e395ce185c5a044e195c6281c56944cf8b2a16845a544cd90da21ac4388b2f1666011407d44cb96960be4145828289932cfc2d281b50b0d131e5b9826a898b2ccc0d78b3302d6087c0f844c3851a05ac13644c1808a2cca25fc61d052209a225ec18704f912e63a382eb01f9016e361805b166912de26f84dd036512d62cb85a3169512ce59c88bb139e256457184a489632ce44c18c01130912be16a83b0894b25fc59c449f946a2cea245c28d0509122613e82830166117614781b888af023c07c44519f0229dc7c1444b936626e40dd444784ce2db41354443967e16345de8586888314dc5ca8530887b27944f68b4c88770d5423f84608853190430042a39ba60a8c6ea434192da0d0220ecb0703fa2cf220dc725166d105e47681b6882b3f3c3278fd0882726a44d281ba88231c5c59b440f9b1a3682206cdd305263752091c1231661102e59f84d10b7e0f82204c98716710d8646a8aa506c1101e3da83fd8f061dea1f1c79714c10f862c28b3e87a73ec40e88fb287a33bc423a8ef2879b2cc41858124878f049459843bd837622d44c343ab87ee17ea08fcb3116ea047a1d4cec31db10e9e79c81cf1e750e667e98398874b13442fb43a3978617fa1d0c725166d07560ea8fdc873307547ed438b94e229bc5a6438794ce2cf21c2c6150bf90dee40c877a86ef1ebc44187f90fe50dce3fc87fd16990dc64978be1125907567eb81d51fb10dbe4128823036d0db6475834286d724d449b8b4c86d3235c59e436796661f1c5fa87c486cb2bfc5828b4c86c7233449242999ba60a646ea4361924e3024492434991762b8c51a419d833a2ce21a3c533176e14d21a1c96313ce27221a0c96b036d0cfe0ea865a86771e3c59d43398bf62d0219ac37b06ee06ca049c0930de22ce20fecb35031217040fe430986fe0c22199c1c7103e) (ReplayFast.packedGroup 6 0x275424c8b388d3f27544e789d3165e169402283b08d3b3bfc78083d11dca3b1c768469b9672273c2524699966e1ebc43585608d2f1cec59b4695965e04045b785a8857b2cf432481870a5909d631486591bbe18cc1058df304ea145432f8dcb057a3a0432886671bc214647558687075237dc75f8ed304f20afc7418e971d5a3b0476a866f1dd619d477f86771e2619ec16686831ea607547b282c11ef20a7c7c483990a2218da349c08b01f91a467ae8f768d1f3d747b842c79e9a3c84163468d9dee3c2a345cecd1dcd1a267668ee08d0f3a9475d468584223a3a328ce7b1d1d146673d8e94857b146415e45158a321452319cdd91bdd18c66ec8df48c57143c6e146299b5e370a313cdaf1b910b0e1618da0837f06fc6bf46259aca35fa311c1bf1af118866b28d788c3f18743198ef88c3b0b2c3188ee285970b2c3158ece85970ad43148ebc856b09cc3138ea684e708443128e908423084413982b50596390a108c2111cf909ce30d82730c46381a30dc6190c4237c230cc5310c3e376a298c50f0c3a3712287c50f0c3636c2287c2c30c32368a265c60d0c0e132a161c2bb0586363a15dc1bf057635ea0fdc1c500260b5c0fd41bf856606fc6b3450587e624fc4a383e90a09143640082370a610dee3dd8a0b038e1e5c3c2837a880f071c5088823080d076643e81d913b62a5c57b8b208a172c744de41e583ca19420f3c1e519e2079c2878d0885670794159850b19e50f4e1e9850c8c6b18d4286464587a61912341c6350c891a067bf8f8e8cff3df47c7467d9efe3e3233dcf7d1f1919e67aa8f6a8cef3d547b446759e2e0b3a339ceef1e0919c67768f048cdf3bbc781466d9dda3c0a335cec31db519a67628ed88ccf3a6c75846659d3a3ac2331ce9d1d65197e1628e86841737ec105465b9bfa082a32ccdcf1bc9195e6e88de68cab36a46dd400b8016366a329c00b1b31194667882b283cb19440f28cc68ca3330c66e429f9fc20a7a164cfdf053d0b067f08fe485733f7c7f2417582ea360a115c1751b01002e0ba800b1b0908161158d6882eb194415c82c9058205d41028d308ca308ac6b6464d845635aa14fcfe3053d07567ea81d48a1b3f1428646459f8614322abcfc10aad18de7df855687a73e6c1e946359f320f4a28dcf970a3514467ca851a85a33e4c16842cf9e520b3a166cf2705990e9e79283a70a223cca1d3c3a71e8118ce76f86319d9618ae75c86299d46189e7468625842239e2162ce4b05890afe72482be857b391c15e45179c8a0af228ace410569084616585150a2e38fc1088e508a2f145c72f45158a2a39b2105ce0f041509e6706827884eb382c13a45299c1209d228cce0504e50b2e31182cb0a32380c2948e148a33146471146239bda18866eb861f9b8218766d6861b9b3e18666c582c39aee0aee0df8d628567341c0f341bf8a1e06fc16182bb1a52341415941bf837e3552287ccef0a17330c66c40a998b202a2169cc5701510a7e169829f0a163fba14fc29f1fed0b4e169850f0a163fb2287c29f1fe90f4e1e98faf0a1e3e921e9c3d31f71146e28d8fad0a1e3e8a28dc3d31f6d0b461688fab0a1e3e82168c3d31f690b3e16785111e6d0b3e1d38f44859b0b342888f34859b0e9c7a142c7858e144479842c7874e3cfa162c2c5058e084472c42c78a2e399a162c5151ce90afe15f82c50422395a162c5171cc90afe28a8e72857b0af415f82111ca90afe28b8e62857b145473842b5856a0af41088e52857b145c73042b58a2a39ba105c20b056a14a470e42b58a3238aa13cc2d104f214a470d42798a3238a213ac2cf04ea14a470c42758a32389a139c2cd04e614a470b42738a323892115c22b058e05d469682be845706fc6ac41e783ce0b1415e82b51a55079e0df8d56815309e405481e704ea08ac139851a8c2f1acc0238b2e89af135c59e8a0d1675184e7d3851f1f5118465088785103e0c8a255cf1d1e3612ac78d84991e3912ae4ea8b3881f727d42558b3081f32cbc02280fb01f20eb45b584f285e32d0431e82f08c1f2d0432082f082bb071c0e1818302b9182600088f1119e229a03ec1c5010601f2302c733166d180e59e863d0a39140e000850289ff2ccc3fd84fe8143071406080a100f9131e146816b098e130a1fec1c707f913860e280a500f910162708b40846308c459942f39682101417945ff96822b945078aca860b071c1824321838e0c8218cc31916810c461888b3e8bf711945db84668bf311a45bb846283df2fb44e441ed966607b45c581ee823f047c091437786ee2cd205fc1c9017d17de3f78b348bdf17fc5a045ed8bee2d02296c52d167917a63f88b348bcb1fcc59a45dd8f9e2cca217c42f1671176e00088a68bb328dc59d45d794c62cf22eaca6b1679001600288e68ba7298459e45d194d22cf22e7c1d90cdd03f607e8b2e8b9b261459c45c393022ce2197c001065d16ee4c18b38839f073c50245b9838e0572216c42d167110c62188b38886710cc59c4437886e2ce225dc1cf097510d621a8b388b6307343d545ad838a01f207bc0f7165d04060808b2e8b5703e459745a981f62cba07fc0ff165d00d60e08034842f085c59a4375800a0dd2297c52f167914de29b8b3c8a6b14d459e45338a662cf20e8c1d10bb507ce0f98b328b3f07b45994071800601c20f4c1e91665))) (q (ReplayFast.packedGroup 6 0xa0c053873316610bee08281e105f61fc23f7c08f0fde2cba402c15f064d200e50387f5960e2b52225c7250e66112c59747f390d621c42cf47f18d322cd23f7c725166d1fb60bd81b50b711fa639d83408e6f1fa401684e90371031e063873716611fae7458ea91d56148c73b86508fd32cc4094809d02411f9e2d5806b0b5108fe6c38d89046e08fc0dc47e5894e1b26053845e8a0f0fd419b86c90a0d1f8e0f580b70b3d1f7e13280b904d11f76096812f16951f6e0b0817b0b711f4607a81b88d872d043e884df0d851f465a086150bdd1b0e16b86c28f9f044c159813119d51f360f082848f972cec45782068f930eb45dd83b48ec72ce42168bc1085d1d2624c80fb13911c860e681ba8c471a9436a4613953e24dc39044ab96721d8c2e142c38e4a2cda0a6c2d31ae62cbc3a48cd70c462cd42078777058502a605484ab0c263abc7608ea902990ae605482b88c6b02a431a4675895619d2163c61309560b1a168c0a905a10e9e25583a68c9b0b4c32645158e261452108c2d30e2601241088e948a2f1c4c28b461985a6012430c8df4857f1c4c15f465f8e26197a115c2d3045508161698204837f012416981be82eb0b4c0ba42cb80921c4c16982cb1dc109ce1698713009209ca342c04905a61c4c342462b85a60124315453185a60124298461d80921c4c169861c856b01241698713056a3aea3e3c04905a6188a30dc2d30092186a3e2c04905a618646f747c385a6012416142bb85a6012415d42b385a60124159411385a6012408942758c261c4c05484ab04e9143e16980490a1e372232ac00b0ca91a0e054868287a702a41e946458152191228dc0a90a35144605485108cf3184c33c46778c2619da166c4ab05990b3e2558f19059d1f063098f508f73184c7a947b7965e04ac01f81008f67061c2dc47b186b6117a3d5c40d1bc10da6425884703750d7e1af836881fb03fc5af80fc8f53170c5fe85ba89cf2ccc2ee8bef09cd1e9e74f85051d411d964e987648903078416d447988f212045a545fd968219042fe47559a061d5468041e796723b241e881e68ca71a9432981b68f4b3e247c584511ede3dd23d1c87b0afd1e8602482d30576103c16185591ae91e7e2c38bcd0b111e761ec83b08f370b8c2d543d987b20f6c5a54799811e02442524793965e16a45b680fe8f1f2cfc2d281af0b151e2e044828f04d90c365978045092e0c323c3c1d50c6e0e643bd477d94ee154c59e477990e6023c597465396762b8c458849e80170b4c329877d1ae6185c3bc800a8efb08ac0054617844e357a309cb3f1e8e135c7a442d39a4a049469340a98c262cfa024c0490152185c169404996660b4c02480a88ef73f9c14f4779840a05d23bbc5591ac11dd659e835d0ee716fc296477196721bac4dc84f68edf2a1c54281ba8edb0d5423785f88263340c0988d008ed722bc24f40e781de039c217476980aa1d9e01c80348ecb1bb4252476397c610223afc5c10b211d765498b3a86cf2ccc548878d06cd0d661ac832e8e2b00f401a409981321c520a6cebf1dae3ba40a647598a3e24a23abc63f0c011d4e59987f70f0e08c45ee85dc8ea30214050474f8fee06ea3a6c8a90bb508be6c3822f1b111d2e2ac8d750c41079e76881e59dca3bea089c1e50226079a3a4c2d3008e02a23a3ce7f1d251d166c3880d1b111d0e7c08a871f0500ce07e80330b55089e6c382271b111d0677884851de51cfe324835d08be2f1c2354735967a05c45da85348e633d847ba472d9662029c08d472b824613a417f444b82562cc20c9cef108963bca0c7c193031e16ea394c40903221292393c35b0a591c8e04d80be8e4324a4601892a8e3f361c4008d888e1f1df4191414d8ce61a7433a8f130cee0b34387409381261bb42d541479a0634040a3814d03711c7619181b68e373ba477f471580fe16b2389ce3b04ba38f2388c5bf0b1d05fe2bf817f0b011c3e33d8f5305721c367b282c99ef23e220b9c17303710ae6341851103aa18dc15c839905911c2e6d98dc688af115c59f47098dd626220ccc49f033215f21decb39033a0c4c37583bc8e0f2ce445d8af909491c1632481890a810d1659c86eb0db1097612e834516711c0e039806d01fd1c062d28045075d1bfe1408b9305051bf61af899308bd06960d28b4c8df72ccc29d86b50b3d1be65a0864103bd0a1e146817d050d1bde3de87bb036d1bce22b8b350f7e161a2cdc1b503650e2e59d8b4d07162a2c2cd46f1915623042ed46ef966a2a7c3fe85f68dcb1edc3da81b6830b05940c285b88dc705940d485b88dc30a3c04f82808dbf2ce43738af90db11b760c582808db71ed41fe46d9967222ec34d46d79412282c0db46d5915e176a369c8ad0c111b1e50486c68da3190432785668d9f29cc53a81ba8d9b135c2688b3b15ca156a365c8af0c11025604a8b2e84472ccc111804303d91b265b98434850f0a145bd828689c71854271855a8d8f22c430444578b0e2e842c7430d965e0b8c22b42f785ee0c345a546c586b60cba361cb410c2a13aa1c2c38516811b0659782e3010616aa35ec21f04460c9a35dc4db09b206ca35ac21f044606e2220c4411679138e2718b3a8d672ccc17186ad82ca07aa354c03b039600d2353cbdb165e011c24c89cf0b56023c59c46a5941e28440db46a3941e1a8646685da8933) (q (ReplayFast.packedGroup 6 0x2b2a369c9570da51b2e50486ca8d530dfc35441fb801a07ea0d6c0530359218649f84f3128e1c82403c96b100d1ed67c08f8309f621823d4c7a916711e0640c87810f6a0c8a363c9570d8d09c604882708c4b193431246938d262cba468cb3101360482464c1271695134e26984d50365231e1bd8b34918b20742ad44e78e9e139a45fc32f036522f65718b40916f134459e48b593a622a2459cf13059916be2d785ce91532cbc01d80fe86b31aec1ac48a78f0a0c8a452c7fb0bd11c3e02a812283b71e4438740c7818e076c59748a3966204845b38122914319d433b41ad818606b43b3489f87da0fc45a5489d85761f0c20782271ae50f1e598812116d20f1a032c06500ce09a244dcb2f011208b23e0cefb074f1f0478783a69133008400c845d01361bfa44bca811f051e96037807704d101ae035807304d11d3e3fd874e828f008400f801908ba1c8a09bc021003e340c6808147026e2cbc3aa8b308ef72cec7ab8f611ef61a0434181d50ef60e6431b87a50a210fc674f83f11d410fb675083ed1d3d225674f8bbf1d411a3634682c69127114c76e489192ba0fdc59c488d967e1694446488f87ee2ce220bc8ef082d22362c5878f0f7e2cd22aacb410aaa2f142f741f3966607cc5b281f091172cdc5f3856081fb03f4597488581e206e23d1cdc71bb91ac659986b10f451f3e5978cd70f9d1c363dc870c90ff2fa41a1476597d22722151cae90ec90a66151829916951c8e17f872288bb0a3422e40f7965e011417180f690f3185430040df8a5a037c29a453f966a1e54552853f17f217a243bc96112ca06da439cb370e7206da438c12d025e0adc17f486589a61b12431c337077121862a78b4a90bf05940fa485d8e662cda1b4cdd306d237523fac31d0fe90136026805701ed216e11c823d1695215e05185ac90a7030406181b290a3124c5a545438a76150c0dc484f9dfe3e247898f79059a21363dc8f6490972ccc0da84ae909321bc546856a908f023c2594845975a10ca374c6e90375210e59e85c10a5921062a88a77167920f639d8739036d1a6e04780910d35046e08d8b7d023920ee24c89cf086520b639d8b36805f00bc59b873b0e721a9459d402f805e071c59b85e10bd617cc3f487330e761ce459881b7105a20ba419c35f0bf120be47885db119a23442fc482d8e76071c39c81b70e4a2cbc12e882911622cea415c4651766118a414cb39086e2dbc218482781b617e22bec57d1675205e05384649027014408f4095814e2cc2048c091012912be59985a5095d20462a08b34901b1dbc00181b88fdf01440dc457d8bb22fbc2be473d93721b3c2f8c00308fe06e2257c04503d5032e1bc84ae805f00bc59c8959038e2cdc39d8739036e032c2f8416182c20a3422345f18d8e2cea065c0cb005e17c42f58b3d166e1cec0e38739036e2cec3528187167222c44ac852d06be0a0647885da82f301043c940cb966e1c94597802f0cba19842f885eb0be615e42bb856502f2024459d873b038e1ce40db87330e4a2cbc39e8b3912b212cc35288b115c6160c25285c30932270c2ed835f090611ec3048b31165e2cf440685b303720bfc5a580410b520ec4065880e82f305e459c8959166e1cec0e38739036e23b44e789c901f622b43998b310e4a2cbc39e87ef167a16cc1a1828101f60d7c053845e8503176c55c8409090611ec3ee8b4b045a032c053812082f32cdc3998b31102205e405385b901720a02408cb370e4a2cbc2c1873b038e1ce40db873316621cf459c895903720bfc020822d01fe042c24c88110906204c09385b3167a0c74304825d0765204e16f8b4a90232cdc39d81c70e7206dc59c89590f9a2cea407c0310209203659e817b0b72202e05d81708fdf256418e86d28f9b2ce44588ae30811160e07180f1091900be59b85f10bd61fbc01785790e662cc4225880b0b72201405c83268427234c2ed407b95ca2b52017c02f0fde2cdc32e86610bc217c42f5807b0b061f34599821308960c9a1b0c9e706c1112e392873d089602aa403ca0f019920161428b750501085e59a821716ce0862109c21302c216e4059826684272cdc40e81790b7202dc10986990e662cd410b821916ce2cc23e6c7cd0e4a2cda3e6c7cd166e1cf422580aa8f9b201440585b88adf0594171826485bb125c380414984ba22c421740cd91da1b52055cb2f0082125c07f407b80f602ac2c5407b966e1cec0e38739036e1ccc59887250fd2162c0e181b500f62cd459987bf00f20b745978ac5103a052413380d5051a0c9c0668b3b11da1b541af86cb0a590b7634c856110ee0992068c2eb04c903361f7849700820ec203cc1e1100d00be3f78b370cba19842f085f10bd615bc2b282dd166601e42dc8471101a052c0a480d10e4a1cf43998b2f16621f743e680b7019a0c9c01781048f9b0be459b8219020a1ebc2b0887702c21f3434a480d88da11c426747cd80560c9a068c21301a21f32109c1e10432221c4038b3082932074109828b019609a203cc079101e0b745998b37103a05e4193859502922032407c26704ca033c2ca80d4901b1c94597476b967606dc352876a901705e419342dd8b2e059406a82dd051609ba403c0a704f91fc6392873d0896040217dc07902b9052606a8149166e1c9439e87331662035417d8b3700561a5406780cb0c82) (ReplayFast.packedGroup 6 0x22c446785da8a7f2cd4400853e833b236c0ce44058c9e19042024a2f91621292516c801101206ea47fc16511fd287e45881a8855b374c1568dd4936705942dc493f839206ea464c037143d227634286868f733bc423d8ef28e2724fc0dd46698d1a012431bc3d11d8d140e17685028c3f18dc1cc4115875e0ecc08a88c8882b23341b843fb85f20a0a169c3fb082a19a2163cd9d13662272024c3fb136636743dc82c70e260124169861f1e151dee20a877a81530fec20a80a8829b26cc6ce814c8f4336744d987a08573105415c468787f61a1a108cd9d13661ee410846199366367430c466b87f619aa1d4c3fb075106fe4d981be85970fec4d98d9d0f720b2a342c9b31b3a1a12315c9b31b3a18aa298c9b31b3a14c230ec3fb1b3a26cc3dc861c8f8f26cc3e3461b9366367430d47c5936636743e247c3936636743e141139366044a13ac41507f609d2207cd9d081d143e6ce89b30a1d19566ce8654801736740058da91b79075620a81d4873310541cc4a2b87f63afa514cd9d1b4d28966ce8da494470fec7604a2180b6047a4eec9dd0e0d287e0258034934b2cf43ca8a7513490ad638b8b3084e736741fd89b304e61a1c4fa82b48f0f1054322878694372ccc0b581f3141f02f4135476f928e07243b74a0d89da27fc3b14a05882a3d5c3458f0111662134471877a9407061c03c4a0184ba12324ffcae3011e2ce24fec7850cf118c6318851693f727bc49d49f981da10b2462cb4115ca2312231c35b08c501d603a8057110905ee45d89a882bf05ec0af85b893ef08d40dc49f5912a3a2a325cdcd0a490ac60c5864b14ba1cd2156c2b1055a06e24f8cb3f0b4a115a3d5cdbf1b961eaa4bfcf751df625fa4f5c0430195278e4268f7893c323c447981b693bf0c54204459b837a166a4edc65113b318cc28a49d18d121a324e3cb3b14e615f214ecdd3053a37524decdab081a36cc3d142bb93662cc46768131057526d60db88770bb51f3e3208540856726cc15987ce9367330406349af9b6a371c4a149ad85d63a5a1c2c64107ee185419c8bcf070926ae052845e8eab206440d81b6854f0b5415383d885670acc089875519d926a659c89cf0811269e2d28588934b0e1c60385d09347049424f413b82760fac25d402b806200ac1d94983813a260a390c47f13661c824cccb2f02562592364c6490d91265e1ae86490fc9265674f84f31d41264e053897c931b145c6ee8df2930f3a7c4c2c8611d41260e24285fa87eb0fd40d9498187ee25d24bfc3a71ec125f622f8bc108c101ce03981b892f32cbc3c9810109321e623edcb330fc61f6c01e81b292eb0c9c3b68465013a06e24b9c3c9078a0eca151c2a3167110de217806f086d145e3dc85168a2b1ee428a42798f7209e232dc7b90cb5082e3dc820a84e71ee413946858f721a1215ac7b9056909d63dc827492e32ce457484a48e431c840dc47598b7e1d624b7c34d065d25a624b8b388c172cf41ae8603016a14b22e7c60b0b9d259e176833892cb2cbc01f869492af2cfc268858a92ab062429c470d88d201a422f46699cfe3a6428486631d8219a476a866d1dd2228477f867b11661c3415c494d9682258c2b3494b8806028c03e49498a7a3b724a3c8410efa06e226bc4d7167d229659a86b91149157e2af8c110bad20566c388151b11251674f89471d41250e2068ddc92472cfc3d789230d451dce3be8772928318342e7455f92e225bc2af45d792e225bc24f45d3967a174c60885d69277273c47589c892632b8c401440b967e1c445ce840a925f208c41e492d8bba2f742c0492590d221d45a645f78d721fec2fb489b923e0772406c499139e1c020cec19d16711dce420880c80d701ac44d46e9967a1dcc2df80ef816a14da075c0eb01de0eba0cec6e90339051e044814691b72ce44cd88da8ee71dcc59e49238b4a2cca490ca1107f9247e148828b1695245e04d83c685eb0bd440f8ad490172cf40c0880a922b0b9c2b0490d851a0604402482190ce220c2b0481f903e20840db45b18fee16c2485cb2f0252226a428c49d10a11ee670082e71bfd05d63dc8175121235f20bac1751b2924266c38d891aea2e9c6b943fb9d6e3ad41fd895d16712406352871c8ec3157c608849e8eb71d6c3b081ba819f0994067826691ff13543d948fd811e0b8c132434f869e0cba388c4d10e2123be0de86fc8b332cbc24b80450a4107ee42981fa844b2cec2ec8bff0b31088611282211695239e009800f167a1aec31f818702e11e960dc845d011a019603587a500ca02fa472cd610c4a2ccc6c88d93044e35cc31045bb967227542dd48e3874e238677d8efd0a7a3b7434448df811e099246ec3fb12b22ce246dc8b9095523666e982ad1ba91e7659c843516e610da32bc6571b7e372a33ccb3b15ca127a13dcb3119d609ec0894677899e1e7233ac6750cf10b3e16786788a530b3c33b45178a52145a115c22b1b291ee60ba8d968cf31ee433c42c58f723d9a15fc2bf0e260b147444881857e3a12175c2bf1d050b3678a82cc85cf0b9c59982eb11022cba1acc01506b11c8e010872291af2cbc095885301fd188e0ab86228ca7194c59d42db8c92027c16d807708c522d624c88b48fdb22c459d476982be1fb237ec0c30ed11bce32586fc8d471bcc59f41a992ce1a8a0c2c1a90309234e5a08ae3140e)))) (q (q (ReplayFast.packedGroup 6 0x16cc6b98e8b1afa1c945978cd7101a0acc31080c70e661eb45988ced1b721eac098814d0cae2a1c4d782bf1282220474b8663047623ac291893b14d23ab44f3866b04be0b8c049425f814e3b7431f8fbd1b7e2ccc6d584d5081a29f431487b1121a0e144ec88c91d8e3a047ab8a3110023a4c3378ee914f6228434e8ed1076d024e3998b3113ce031c049423b967e37a459b8725165e2ccc2bb8733166233b40a085790aca19747838f91018e0b8c597848d04762ccc02281eb0fc6097c2cf451386f61e9212fcb33165e011431f85b3149e288c512890b04be144c4428a0502011f6e5978b3305c613543ed890b0736221402e8aab0bf12ac64f3893a9537028c091482796622ccc2cf87e3044207fc100862d020a0bfc03a882694cf1b1c41e49758e4a2cda3c3c05100e10e7e4a58786823336ac6d986271535024e31e8b2f166601143f1809307ee26644ba409391761c1c2e682770602024c096887102320d541cf8374949f2ccc1718261095d281619f87dc8f4b1b1c41e423b9ac208140ba85c11ae635f466b82b30c421eb46dc8b33165e04c41638db51b9a14945438dab0c4e2a6c4a088810016195c15f85bf1d163a5c33182e30b6639dc380848d05ba01144858e7f07363b1c3f185091d26017444283a9100213cc7ab81b91de219bc75080f3114229ec7688eeb140a1a1c32885311b1208ec08a863f0f4a181c19f4a459dd63bfa45fc1ad117d28ee6c3823b1b1114c66d58531081a27622e6c9cf13522f942e64a29813628f2512c80514470a9c533891e92a30be41f5c233000d0a9e48f83eb0f490a9615382a507b1196e010809b091114362868d8683f73e043b98f828027004c00a81fa857f196c15f420b84160afa32fc65b0cbd0b06105865e83ab0754160466b944619aa4a5ca231dad20065118ed4845708ac514417582ea28a213ccdf904f11eb66c98a2484eb195413a43ab87562d023b4ca0910011c8e5278b388d4325443504711948a2d021c2c3851681157e2af8b3a8ddb1c4459f4637803e1c8a283c5071671188e0a986228c671bb459c44d58182252a0edc7ad03b50d1e1a38b3c85f713543b440ad815a0bea0f3c63703cd1456319851490272cc409588128f8b185447e477b810609921cec08301410d2e59d8f5708a2213433d8f790739025e1a5832e8103025c04044958f8a14521dbcee50ef50e7622886191f123ef41db424984920a121cdc39b0739123e5858a3a884f125430a8427091e247c5304aaf9bba18c2537cdbf135d1e96537845c800b0c4c3678005037518661b789308a2f186428b44c7898e18543d24aad8c8228e2164cf6d167a2cec7ab84510591103e2078626931f18a4427840e8c6718ac20686329197263c4c885d2800b232c45c800483cb07941664a8d93320c9a2cec04b037107c60f88b5f0b3923964728a2494573aac51544cd899a158208cc11915192aae1aa81b893cb0fac0dc49cb939627944e44aa990b606e218dc23f1289073659880a70236016c22f873706be073418d892a86d70dac4944a7994f22cc24a2c9450a292a9e04288568237046c5984aa18a2a0a643194a9d858a3de24a2ca590c651c4e74f8ea1128a1c4a44acd6116662cd46ba822714d91fae51588950fd52a6e2068ddc953317841324a979de23bcc549c47b151b120c5a54a879bee09e24a3cf81128e3e0a390c4850e411ec631e81b305da1ec2442c05d11090d666c88a24866b0cd41ac4a818be21a3253fc5530be21f0253ec1650f651dee4598efb109a0e9c3bd43ab8c2a0eaa286c50d1b1126ae20189aa86b30bb41ac81b294f73aa45154a798616096213dc0a704f50f261e283c9091929ce02681b894df0f9448f4a6d8c42103a535c06700ee20aa534c0fb1391299e24983b494cb3bc47798a31090611ec42d498583061502054ce970cc60ea473b8edd1cfe0b4c7498ef11de602a44dc8e9f1d2e198c1d48e771dba39fc1698e930e8226140544a63849613aa15ccedd0f4e17c4756866d1446228476a867b1dd20ae2530c267171609a252fc40f1b69297637f8a5b89d2117252cc40f0c51155e7788ef30e821c821ccc5570731276e4ed868694af19444c3868694ab3a04749472193721c82529cee514a33aa45158ed0870f1b3c1c3484f9b0e362411f81c914590ae642782b889df3b943e0446988d211941a884ee928337cc28b47d1881e36d46e34081810216b2386c4690e1a1f42021c04307ba0eca3c3cee90ce61a7445088b30cf621347bc8f89076f14443c342e585ca25021dac3b716ca0ed230dc61b0a290b2633d884d05920ae2527c8bb15c61ca2526c2f902411dbe7c0876f1f05292e20088648bef17dc59a46379da63b9447086371df51aa602980c30d51140e28181b28237029c08d4a49818e1ccc08f8b3105fe03ac3f142e985d212744a046858d0a0f7c3434a458c5e181c2f74a43887a2722520c6510d0d28fe4568212947b046c59842a19ba60a846ea4a3b9112002230ec0490c3a3b7429e868c94730a1c27848c18a26086a3a6c8c10e9913de45d84f6946f2c045a64a358e4a2cda519cde913b1236e6b988db166927762748488873b0e740f648db8f8e236a350c8b10d411bb637689dc94631d040dc89539de211fc779493192a624c246dc40f0eee0b1a2f8cef11de61d042f881929003) (q (ReplayFast.packedGroup 6 0x50c7458237044e10341c28ec7040635d46be83591b663734292820f112a046432f82791b7e0bac31486311e0e02a2107c113056633ac66a84d50d5212da101c6410aea137c59985a5041e080c10681ed007a12dc17680a50bfa0a241238a6303e508de599805d167e0d1459e81270216050c7458fbd08a235841028175001636ac6db86571f2239dc59a8d731afa10341c28ec71b7e372c6f0865f1bd22a1c1758f071d2e3b747ab8f6d1cee02a411b89410e82254c4de823f06b1050e2d283cf12e60f2c01e84b70c8226aa085cb3f024e15d426b834511ea3e4459985a50a3e01746df810b1d1637a415a85b70b8e088c0a18b3f024e15d459985a500ba147c7c883451b7e042c15a820f040608340f6803d05fa12da0a1cf071b7e2ccc1138d61040a35d46be8359137a250473b81751b5636dc6e5840d1bc22a1c175800b0cae197c74b8663167a235429e8fbd0b4a09ec76382dd084e33541d782b3007a188436181430c8629d42ea427b9ac208140ba8db71b7e372c2068de1150e0bac00586570cbe3a5c3318e7f0a1219ac7498f57100219bc32088a1059222cc77f8eeb1da229ec5158e9f1d4219441f489d908ba18a437f827b11290ad673b8d61040a05d46d58db71b9610346f084d71bd22a1c175800b0cae197c7458e970cc62cf446a853d11ea2ccc2d28b351ae626946be82b50c423c1c0a142b582260ad44f98cec856b2ccc08982b319da335435f8045091a0b8c15a892682873ef43d689bd128239fc284866b02860e147634143881a3d5c6d587ad137a250473f85091d26200433788a1059222cc77f8eeb02863b4215ac7e30a09050e53d8a2b1d3e3a84389865107d2072418d410b967e049c26f8b3711ea2ccc2d2805d0b6a17141e483cf078a25cc1e58b2f076a00f425b82ed0bfa1904052846b056a042c2654127966e23d459f8b330b4a01742c384c9037a0b4c176842911ea18140168725165d00b659880a70c821694380848d0926031c09384cb061e050c01689dc85a70d1459e82d3166e0d2e47988f10c310b4e02e8b3f166623d42d28587037a132417686f8846f198c1d4866d1eda3d5c16988a112820b244de88b306b23bfc6c38d890e3e3ba411b88010f4e3ab21a2cb33167e23d402e85a5179a161c0de84c9166e0bb443281b30c0a2cc426a8725165d0a66170869484eb340c3ad8d008477044c31042099d5a20020a6c18b0c210506306849d0b5d04fe30a808f04d1033630387dc80bb017459d4093890a11ec554405d967e2cdc32e857702822ccc04985eb0be60534406805d041222ec1b688eb0e6603345348b31167a1b2405385b30a4e1194402821b027e0be45a580d508f61732104cb3f166615dc0a680930be62cdc32e85650af20504380848d008a124c0638733166208ec0538209167e0534599857700ba2cdc04989750e662cc42b2848d0e0208ec06385f30bd615c42bc8513167a21943ed4209966a1f3c413820901d60f3211dcb3f00ba2cdc049881d029a2ccc2bb880d0e662cc40a0865d0aca1234093873b0e7217ac1a1893111e2278459e87850b822cd437b8901031628920e6cf631eea3e2c28883d303aa0a7c1cc82d11f0e3d5c347405d967e2ccc2bb814d101a024c57185f30bc217ac59b82e300ba22ec3cc82690e4a23ac1b680c70e6629a459880a70f6e296a02ecb33029a0b8c59f8577101a024c57185f30bc217ac59b865d0ae215942bc81410e0212340228a1b0736049c153805d031a1acc134808901061e640dc88b10e661cec39c80db16620dbc45f8a25166a062c37b8900829b2cdc3928b2e81272cfc5998093167a053411d80cd081a36fc6b0820502ea36ac6db8dcb1bc2002c32c8b3f1bd22a1c15f8b3304760a6466b82b30c4a05340498b3d08a23db47de8b371f223c1c2b885790aee1ccc5988ced057604c416387ad135e18a44a089d911023a042848e990cc619ac3638523127620f44f381c71dba09d47458e9314f60e7c7ab40cd95f2273c59b865d0a3e15dc0a080c70e662cc40e68b370e761ce436b87331662031c45d89cf0cba05042da85c9166a0dec41e88ed019a29a451f835f0c82029c4be84610b9a120c23d87dd149a2d2a0e6c6c711d624ec289883d14d2279c59a81c70b6e0c2c0d682ed0c82029c09081cd08ca1f74238834485331c9459b42758dfa1354281423b966e1c94597414d81262cf42288f6d1f7a36fc59f8de9166e3e44783865d0aca15e42bb81411ac208140ba800b166639dc0a68701091a0b740228493024e3b1c14c8659058208ec39283c90d8e031c66b8e8b107a1ccc39d85130566071c5988ced05762cd46ba88950c4a04c43d682270d5226bc3158db90f5625044ec8a87110239fc32885191d2e142451586630cd620047688eeb0ce609d459e8f6d0a7a3bfc4598675069509d617682e3104d097e34588e28477050459f865d0aee1594246812716661c04249829905ba3b1c0228e771b7e37a459b8f911e0e15e46b0820502ea36ac17181ed1b6e1f8c7ab823b0e4a2cda11dccd70566189411d8e8b018e1ccc5988ced057604c448582c70f5a22142798db50c4e3bc4750827484771234599804507820f0c1eb8a48829b2cdc3928b2e81273ef46df8b3f1bd22cdc7c88f070cba15c42b285790aee05046b0820502ea002c59985c10b7e) (ReplayFast.packedGroup 6 0xb5225dc12f097514467c885108ae3225c7c0456b81120402032c08900c90e2e59d838b151e2cec1c58af3093d158e59e863d0ee914fe32083388a3f06bc4d345178c7e062413e45059b661e8c4a041f78b4a07da174c5a105d1140e31283590e961eb2272c64112cd12764e7841714d111ee06c80e107a911a65988129122d110e2b082e70459017e5978853036601f402f87df05fe08b2213c6a903650fa659884a702350f3e27283e08797070c0d943c9951e15aa1e2c81d10d60eda1e1c55d182a156a1e0cb31025223421dbcbeb0ac109e66ee8278876b065424f424d9dca3a04126439f8a3e2cfa15dcb2f19ae0aea1bacead0cd50c6e763868885970b2c33442cd8a4639da0f9c21f03e50ae645d8912853f2ccc17184ae84cb056c0c9424d9d262942124c86f0ac107560ea829e846f027409142258c820bb4300420f805a2cea0fcc7390fe906360378100828736fc28b40938b36161a016c02d167e024c0c681430ae62ccc49d89ef166213540d684b6828706340168b3f01262ccc0a181f884073bec16641f9956224ec07d89ef0c822cc418580a70236014c02782ed14b906365978a34828705940ae40938126092459e8b35005a1b2c59b837b1079024e18d86411666080c1718b3f04922cf46b98b35005a273c45d805d1ac23c1c0a1831b1666080c59f8249167a00b445d805d177a2cdc0498ae30d36063430a81270ade13742ba824d0e662cc20c6c8bb15c61a6c59b85c50b6a273c391817b06ea179c0c684a7041d06363998b3081272ccc02e8b3f005a080c18d85c50c820b8c1248b3d139e22ec1c2826509da1834303869b02f61ca426181f909ae15d42b185e3127603ec049809f014a12dc01c818d046e08920fccb3303f21694221426580ba2cfc5998203166e2ef42aa84dd09be15d412687331661050e74588eb0d962cdc4e480fb13de2cc467680a7022618840a18ae3125e1a6c392883d0986031c3db87bb060a04943c582650372179c27441439ac208146b98d7d0f5a2ccc26a82e31f223ef41c28ec71eae16940a18b33008a16942918d61040a05d46d58db71b663734292800b0cae37a454382bf0cce0ea426a8b3705c62cf42288f6d09ba137c2b98575096e214c3f181ed0ece016c6df853f137a0e7c15c414383f2050c2c3439f92820e6e4408e9686eb0b8c2618a0715c6190445d856f04ca298409289a3051e08943ae8a770e7a1b3c001845d06a20dd41e084690bea0bb40de844281272ccc41584e9090a06e40498391807e07b218dcab10059001e17c800685fb124c48f424980ba2cfc016831b0c7e2f3449d80fb13de2cc412483f7022a10843004249805a2cfc1018b3300ba273c17e87070c662f342d985bd15f20c6c0488248868b0bb405087b084df0b9c3db4249927627bc59880a701f622ec17181eb09aa09243d8816b051a030c01c826f019a25e218dcab100590bf60168b3f179a080c45d805d16660b8c55880eb0d36130c124c0eb024e05ec0f5863f127603ec4f78b31014e135421d87b105fe06f4061812300520922177c2ef0b9d0bd6176885685a712dc28142c987220e3c29042b5933e1c2213dc6f70e39093637e84d50365033630680cc849316942c342378d9e1cf40018468841f1904053811508f6132a101cb2f0e4a2cda0fcc1bd036a183a0f5c1b511fd050e599830907221ab2093c61507ee10a208ac641102d03ae2768ae30aa900b659f802d0af62ccc08a8045166e169435980ea821719044c240eb86121ccc26a8b3081531cec39c86a50d4206da016cb33167e045402280a90b4a1c04246880d092612744e480fb13ce27bc598802d09ba137c2ba88530216171c35484b705da028c41380eb1145042e59f802d179a2cf459b810b0a262cd2016cb33167e0454054880d139227bc4f3805d0059046659880c11535042e5998115167e16940228b37021615ec359830909aa1ccc598410b9ac2049c66b82b30c4a08140ba800b1b5636dc32b8b33022a0b8c0228b3701522cfc7c885a51cee017416e880d1d8e3c1c4e4810b167e045459985a50791042e74589e713de2cc467682bb0262135416387ad023236d46e685250cbe09e41758e970cc60ea40a18b3d1eda11443b4802d09ba137c2ba84b710a63d5c0f687e303821aa43b38b3500b614fc15c8fbd06de042a016c5a50b0e13240de82ed005a10a20a1c5a5179a161c26481bd05da21940d94141818e1ccc4858b30824f1c9459b4115965e1c9459b40a9967e04542ba80a9166616940a08b2f008a19040a181271669050e0548b3f022a2f3459e8513166d05063928b36824f07b40fc81ff050a092412681ea822b02a459f8b3300ba049c47a84c90b4a161c0de8b3713e22cd41618605165e2cc40228701093a050432082ed11ea1a8c2de8865036623c447981c50d4a20f43ab82f50c220b640c582f9100a04e408a41418a262cf2093c05d167e2ccc47a85a50b0e06f4264860e81532cfc59b8345024e15d405485f5028605041a58b3c828323d42e38b330b4a01743928b2f008a1c0424682e30282124c0638733104d050e09380a9167e15d41a28b37166a2cf447988f106de042e59985a50e4a2cbc022818d0e7220f437b830481532cfc0938f57068a2cf42288f6d1ac208140ba800b1b5636dc32b8f91166639dc02e8fbd0216))) (q (ReplayFast.packedGroup 6 0x29a408a41f98be617843808497085e10dc3b941ad81ca11cc36e417d965e030c01c8b4b0fba0a62073c35f119a25f205ac02b05862cbc072859b166e17ac32e866108e611c401788530366070401c88c9064e1ce45978b37103a1bdc05a40b781320b0c5978b37103a00ac2f985e10bd61974330895912d625b459c88290c0a1bdc2398471166200bc07288530b3606cc0e0803911920c9c05ac0b500f21a642b082e70d2a1f8c2cb87dc816b062c06b8b3a81332f3c59b881d166a02dc4ac8ae901321c94597880d0e76039c3998b310e72031c2f985eb016a150438280fb03162cf43ad831d0f1e1e0402e40e783f20f3459e4099818e039c05b8959166e23d43998b310aee1c945978ae9166a06bc40e85f30bd615040be87050616060c59e8215035a011418487c9038a02640dc80db01e21cec3fa85f8835b273c5588a690169039e05b8959166e23d43998725165e2cd42f985eb0932031c3a48343016903960518012816f0e842f585e10be62cd40d6879b0aee15b459c81af166e00ac59788290d7a11cc01780b715860394047842e816f2cd40d788f5016e2ce43998b3110a6023c2178749016903965978b39166e2dbc0728b2f166e214c10b8857031606cc0e0802706821e040f640e58e662cc205bcb3510522ce435e844f088a1ccc24b80c711462cc421780e705fe039405b81f48f372ce43cd8725166d1e6e597846f105106b60d683a1165d06b659c8b35166e00ac2f985e1105211cc01781ad0e662cc20d6c853035a2a9c0d94773810a1b7601781b280e72b940394317862e2b52135c81d036e0c743fa88370161035e40e81b70d4a1e1413d407392c6200a015cb3700562ce4039808f0e4a2cba039c02b167217cc2f08073066e2ce2039c42f166e125c3928b2e809b1c940638b2f05c61f7c3db81b8805717844ac802b04ba035c19b833116762b8c36e804d094a024459b8073008a1c945974073966e1c9459782e300e60504135470d8e4a031c3cd8b2e84d71fc40dc404d93a6275434f8b2f072e0b8c026808900e606e402b80c70b5101ce0b5828d04d5013659782e30fbe298407b804d00e50aa644188890551175e2528409106a175c0d185d88df70aa44ef46dd805609744ac833705462cdc59d8ae30662035c06980010bd62f3c3b989d5139e1b7437d895905462cbc59b881d0e76031c399883d0e721a94598878506f61eec453844103161df403c870c8df72cd40d78b2f103a169439d80c7107a1ce43528ad50fb6101c17186fa8dbb2cdc59d8ae300021b723b9cb37000220f44ac802b16762b8c19b825d0e5210242528b3701a628443c285d9108a2b8c59b881d12b2284456a89910f0a054437380010be617ac5e785f9090a1dcc220837b0e7a05f459a48458e662cc23edc18b148e210a386c2ff09991b7659d873b107a1ce435287850bb111062208171166a062c13d43cd8b821e3a05acb31014e0c2c0be873681631e5c13d402b8be617842f58b370cba19845e780b5002e005418485a5167600044b786c5167a1c945038b2f05c6123402280c70e761ccc41e873902820dbc59880a7016200ac1f783cd054e2cd436e827b06f60772058c45d03721b74402816b0162101c0f4469b85c61174032816b088d02d62f08b3b15c6256400085f30bd62cdc4e7892f11761c0439289fb11d620f45978b3114d2284406382e30d362b543db80b50fb611740538a610dfe231a05ac5f30bd62f3c59e8a4b06b615dc2968537016a1c32213c4d5084d1c264ac8709168110c659c88450861140e3268b351aea35f4281483f803e006404e832708c9209e03b806d08611f9e239809d025202fa37dcb33165e01143f386fa902f0acc3268d7d06b229ba3fdcb4112b2156a3a9cb330f5e1d4a10ccb350432037c35a46df8aa617c22c4c5970b1112566df849483e307c459945f5966233b409887c686e72ccc3d783730be908fe59c895b0dbd08be46786d4810f021c2d642299b0e362411f8b330ab22cd4117822884ff032405a827e82fb05f42a040b7815e02dc10b47db8c9e029c27447a596822c1c4a647a391ba11bc4144769864e20a23aec937153e24aa2cccb2f011e0b8c2cc475b93921d5e478883c8a63335c5978b3119da04c4298474b82d6283c0fa471f8b3616942c8471d96822b8c352855a8e1325744ac853e810302040d94701929e2ac2040c853010100d606180348d9f1c9436746fd967622e44e3417f9f06285c0bf46cf965e1ccc2b946c3814609f2356c3a90cd915ee22e857a8cd316541ed848c85d31974174449f96761e0c505849e8c5f18bc1488282854b0f5c1ee82a48cbf1854047849705ae10e210ec1af0d6a0872321c8ef03651606435878d0b010f2e59d878914ea13e21c5cb3b07162bbc1e5463b8dd620fa152c2ab054918c631d84ad0a8905fe7c1876f143205fa305c7fb0b2517d649285dc86a70d4c0dc45e795d20f0a032c45d00ca06e21a4cb3b15221e0c5088348883b0c2c20e4229845206e22eac0ed01b214ba2e7c3a714a63bea2e3cb4b123e0b7c13443c783c20f1a2d7ca6b03710f2e59d857d14e20e2a14ac29507b107f618581fc855f072c1e542ab855e0aac0dc457b82fa0a221e6cb310dfe0f34095845c8a07140c30b83588aeb2cf431e860a8ae72cc402c830b07d10eee59883bb1452) (q (ReplayFast.packedGroup 6 0x215c10c802b0be6031c59b87331662028c4ac809904ba085c4b8809110ae166c57484090e4a2cbc39c873b015a17ac32e8661179e00e4135848305462cec28986a505b61f742d985470a6a14dc0c5835f0502035a16dcb2f020203f41708a930b6608d42a3839303a10a8e24280e303720dfc464426b966e1c945978039005601b42f980c70e662cc405189590132097410b89710122215c2cd85eb0bf2036405e82e3060108660d981c7005e27845348982817b2cdc3998b310e4a2cbc39c873b103a2cec352882f01ae062c4028079017202f434c81f0842f256459b873316621c945978739018e1cec056806d0132097440e802b0be617ac072842b084a107c2cd80fd025200bc59d81b30d4a00e405b882f0b561bdc48a40a3966e1ccc5988725165e1ce4056806d005617cc59c80e5014600ac59b8725165e1ccc598806d167203942cd80ad0be617ac3b680c7103a00e405b869905c60532051c0a3036606b40e385fb0fd22784534414d965e1f8c0a640b796621db459781e100f2060417f81050052012c0dc82db0a4e255a056c09904ba02b405b8b2f167a2cdc015873301d22cc40e38217166e02b459c8b3d0a262cea10bcb350d5213540d940ad967a05f40568b310e662cda0bec09904ba2cdc59d837b01d31cec39c80e8815b2cd401585eb07422cbc07286a9036602b42a0414d85fe1a52074c31d036e0d04304406f81b217e2036cb370bd62f3c39d806d0e662cc439c8b37103a01bc0398b3a80df2cec59a8b3d0b8206bc4b1881d016a10745b381890a2e026c10c406d92c6279c59b806d0eb6026412e883d138606a459d406d829a01b41618b2f166e1cec4b1809904ba207401585f30bd619743308bcf02aa056430287bb1662031c2b082e704d601bc24c8bad167225c413b896304ba12645d6897101220e240e3804502fa03a42cd81b3021a00d2037cb3d103a1eec0638b2f008a1694266890d00dd05360368b370e76258c04c825d103a0db44eb89cd0e7205343dd856110ce2cec05a86a50f0a0d945448678829b23ac12e883d03522cea036c00f166e026412e806d06da23ac4eb89cd042e23ac444888317f2258c40e814d0c222cea10bc83d03522cea036c2c303c22cdc5fc8887166201b4597873b013200ac2f985eb0546055416e80e9042e2cf458388d5154a0c741f142dd85862cbc0228b37110e2cc4429896304ba0b7424c8bad167225c4171827685bb0b0c3c942a385862cbc022802b166e221c59881e100da214c4f389630eb612643c98b370586221c59881e112c6279c3ad8499165e207410b8b3d00e62cea0a6c7e1032e184c1b2831681d3011407483890142166c0d9803502122cec0a6827c842f01142d28099166e20742f5865d0cc22f3c59d848b00e601be17f887101b214ec2bb853680db2cbc4f38963166e17ac0e3802f0eb604a404d8499050601b406380fc801f2cdc151806f1672085c01585f30bc2039414c800f005e06b4045843085471ccc598411985fe00ac01781b910a62592037c2a312c62cdc40e8ae900de2c1c56a8a15142620f2037c2dd01322f3c59e85bf0c0603b42ba835d15d20a8c4b182c3042e09742f985eb0cba198425388710232027423589a100de11cc2048499018e03f208cc4a7005600bc0dc829900a2181408c42dd8c0a2cc2151c4190bd617cc04c821705460b741e68ae90fca029c41580c708460de44e7895904ba1a7c1cb83bf094e00ac2f9865d0cc228f4091823705f204bc017829910ae024407485c3090619da211c2a312b22ba42f5809904ba085c16e85f3079a029c415802b081225c42428091005e028414c44198e662cda1e6cb370e662cc216ec2a3166e17cc2f58099083e20ac053873316610a8e10b802b0be617ac59c82dd094e039441f82a285bb2cc43998b36854700bc14cc3810c85085e1618b2e83f317241bc878e816f2ce44ac82a2816b2b943528ad48147027405186dc813302d405b8b3901320b0c2f985eb0532071c0178b3b03f2126410b41f996722cdc0fc851316790a661618b2f166e1ccc59884d5061109463958b30846f2cc40948236842f2cdc3998b310d2e0856597812912b2031c39c883d01fa1a94458806f105d02de05a82c3165e17cc2f08b37092e02dc0458473087102de01783090e66039459840138146004a05ac2c3165e02dc05a82dc816f2cec05b8b37167202641618b2f101a1ccc59880c7005617cc2898b3d03f206cc051807c83f32cdc59c89590e662cc439c85f3038e00bc4f0883d068629a44c187cc82fb028c2d640b7966e2ce44ac809905862cbc3998b310e72031c39d80450b4a20742f58bcf037a02dc04c82c3165e2ce44ac880d0be623c45348b3b11e22cdc3998b310e721cec59c8ae912b22074352851311622b542ed8b3d014e1bca05bc6f71676035c289818b100a094405b8b2f05ce21ac080820f0fc6037c17f40b780f2158205acb37016e1ccc59882c3165e00ac2f985e10bd619743308bcf016a05640ab81f902a6055c0ac88eb0e662cc459781bd01861d9c0be88ad093a2cec35286d5105e039c2118419021203f20bec1bd0e662cc4597882916761b2c59e847108da05f42cb85b30b1507e60fc80e5035a06cc414802f093a20fa05ac8eb166e02dc3998b3101320b0c59785f30bc202d4414880d1562) (ReplayFast.packedGroup 6 0x2ccc2f085eb011e004c13380bd166a029c03540bd814e1bfa009c28f00fe2cbc00985f3166e19743308bcf005e0c24145828d052200ac05c8011066e0cbc32f80dd08961172055cb2f066e0cf442981b905fe02aa05cc309165e125c42981b3115200ec09782ff099e0cf41dc4037965e0a3401b407b903a01ea03fc725166d00de0508433085e06cc07181b9006e235a035cb37103a1a640f0828280bf23240dc4035966e02e403f806b00be00d405e808f051e1f9a05ec02f10a602b205cc725165d02b62f585e1011e02e405680e50be602f42378430817b0bfc01781b90366012c08f40b9815e02e440240ad811e17cc2f085eb16ee125c217843301c606b4061803b015a106c08888a8815b02b41418243020502b6095848880ff1ccc59b406b966e1ccc598405f806a01ac59b8823104a2af44f0883d166e1c945978033011e017c05e82df00fe176c4588b3a80d700d401980ad165e01ac478808f00be02f416f80d515c62cea06ac07f0bb622c459d407f966e00cc3998b310be617ac32e8661179e0d7c0cd88cf00fe20bc59e80c308ea11bc06a89890b6622d429680af05fd02f659b80330e662cc447885eb12ee25ec53485db014e039a02fcb370e662cc459780bd00be01fa05ecb3700661ccc59888f1165e17cc2f085db04ba125c02f81ad087101fe59b80330e662cc40ac819b00fd02b63928b3680d7003c5998b370e4a1ccc39c883d0dca0c8c0c581c716622cbc01a85eb09aa06cc0358243100901ae597808f1662017e59784970076148201ac00f166617cc2f085eb166e2f3c00a8001002e0cdc01a8b3b00be000459b88231079017e39d8725018e1ccc39c883d165e2cc437289010ac2062c173886b0ef20174184822d0fbe2cf41a782fe80bb0dbc0588810809b159429a4035966e17ac0f080010e6620f442a885916620c8c0c580a704f900ce0078b330be617842f58b370cba19845e789591586258c4b5896d158e2ce43928b2f006a181459880e5009a017c435877901a204fc09280c70d2e1fa413d81c70162062c59e876d08ba00cc3f88491006e247c02e81b280bf0134563896b12da18145988b37001e2ccc3728725165e256459c8ac30bc217ac2b080790fd2062c1998323024a237a02ec5b30e4d013659b800f16662b1c4b5896d0dca18145988ac30bd60b9c2b080790fd2062c1fe8b3a806b2cdc0078b33158e25ac4b686e50e4a2cbc4ac8b390be6178459a808f092e10c43b18337006a0b9c1db8b310d5206b201ac95916722cdc0078b33158e25ac4b686e50e4a2cbc04785e1092e1d8c19b85f3086200d42378473165e023c59b886b0fbe112c0dc4035818e0edc2d58b31007606b2007cb3b166e1c94007402b851a0a3c15383e707de06e2007c0ad00562cbc01a800f0bc200bc044856e806b00d459784d5061100d601a84d50b3500d659780ad0056214c05e8b2f008a169400785e105c61d2c0568bcf03821aa401a8b350b162cdc056800f009a166459c8959165e01142d2805f05c6178403581b90a76126439c86a509262b8c2f985eb0cba19845e780fd0f32097445883b300ba0dbc37b883d01b603cc3c18305088103f63998b2f05c62984080810d021e042439b834306962cf42d9891e817b13540d9405f801e2cbc17180ad005617cc2f08019003a00bc02f8853037a0dfc46440ad966e1ccc598406f8b4a006400d89ea809b23ac00785e1166e01bc3928b2f05c6013459b806f0e4a2cbc2f985e1011e1ccc59880ad001e2cdc3928b2f011e0b8c0638733166217843ef8a8c815b20ec5348115011e20ec1b6404d967212cc57189cf117602444d481ef13921ca439d873914c22a640d08b310d4a09c409285d90dea067c0d5850b015a26ec03b847f009902b64e7836c80df2cdc0378733166101be037825d166e1c944ac8b39001e17cc2f08b2f05c6023c09f87a30fbe209c08c406f92c6256459c8abb1586003c01585f30bc217ac0568b3100de1c9459b406f965e0b8c047809909aa15bc3ef89a30b3606cc42985a7152200e40a68a8d00de1e8a05bc4d5053102b63998b3681470e440dc409985c6237a007c5a5001d01fe2f985eb166e06b4417883c801f02b459b87331662003c3828b3480db06241858288801f2cdc3928b2f018e028c24c800f167201fc0158b370e4a2cbc3998b3100da003c59c80e50b3602b42f985eb0eda028c4e080c70132097440e865d0cc22f3c094812d05fe00bc05e81b301aa02dc2d982350a8e1a640f880af02fa14d203fc08f01f9003e05189c3137e270424c8b370e662cc43928b2f0e72031c39d80ad001e026412e881d005617cc5748217008a0a0459b8725165e028c4e78045138626fc4e084990e662cc439c80c70e7602b4007809904ba20742f985eb00fe06f41bf853b0d3e00d410a812916760bfc0878109016a02f437989b904d5085659780450f2501fe0518499166e1ccc5988725165e1cec01585f30bd60864151807f0366071c10a8b3a854700ac59b873316621c94597802f09aa06ca140c5c301221bac42b80fd0432166c0948b3b06fe02d434f803510c2043c08486f306e109ae430837084332cdc3998b310e4a2cbc063802b0be6215c07e81b3025200ba051cb370e662cc439c80c7015a01b404c825d005617cc051895915d2085c4b884090122))))) (q (q (q (ReplayFast.packedGroup 6 0x8a21c9c1b7119a26d207ec413000603f21c8cb33035e0a7a1a5c34b16810e2635288c486db18f41fb876c86c70fdc2ad434f9682257c38e434b8d4a2b940fc4197832e0ed2177c5a506120bba18fc939063d0d0e5a089590e390d062d280450a750cce2e184ab012216aa194c3d11df50c861ae84a708d50c5e0c587970f9e2cd2189cb330dca15fa186cb350d7e2a9419443058e662cda17ec34116810bbe0d7875e80ff0acc03f42c78f420b1c59942df965e214c48542dd8b7609741d742db966600f43f1427582da05a40988275166104ce0a88132845708ac6c38175040a35846af8ba51b110b1637d8b38854f175c59c40b182a202c2151c3bf07750a063e1881681b71f0c06d427189ca2d020fec1fd166908be504822e806f282401b426b878a2cda133c3790cd1095629f8b4084a31c5c59b42498a3e2cfa0fbc37903ed090e24d82ee82831c940a0421984922cda10bcaa3091d05ee0bd8b38842b136c3d9421396820e8c2f641f9968215a4607855a810b0ffc04240358f7600d20f8c1f9167d04661c188ee81fb04647784081810203f2046c08d086107be00e80190451079e011801f045107763248460839b011435941c196720cf4237879c835b173459c41ab90422cda0d0cb3f07c22e742c7419f84ba1e620cdcaef15e62d3203fc8db00fd06563cb85e882fb0f0c5a04173866225ba0a4c7910efe09ea099cb3d0f2e02c451385d0825b2cf429b8b970a650466779874102e5045e09288fc822304a4349406980ee01a4144410d818e1c9418640fd8a062392079c6a5168103be57187fa81cf2cfc0e184df0621021604280a081732d0421a842d11ba13b413e864f15a502be3c18320815b13b430a85688153005c00882ed0c82117a045ca95167502061ac855911c901fe6b98b351666357c2ac8a6c80e303bc296406b8b6616f43ee405d892e052201bc8af042500ce598812f09420482007cb37001e1ccc598402f940e2cea009c45d0372111c0578804801f2cdc02e8b35002600bc0078b330f5e00cc01a883d0d8e2cea01ac823060900ce0178013166e003c59980330f062cea019c83d0fda03a2017cb370e761ce4009831d01722ce2009c03300262ce459b8725092e2cba009c035005e2ce459b8725165e1ccc06385f30bc2004c59c8b370e4a023c5974013802601ac0568037088d004e0078b33166e2ce439c873b16761a943c6801280d7003c5998b37000220f459d807f080d00d659c8b370e4a2cbc063800f1666017459a87af0be617842f5812901161a4c21982e700ee01a4141806b03ba00d40f08ac50ac100ce07e8b3d01e601c4040800f1666017459a8b370e4a2cbc3998739018e1cec01985f30bd619743308bcf005e039c59d86a5017204340d9803b0152101c0c58805022204ac02588c9023e15e422d852c8223062c59e845d01be15942d982fd0a7502a64f080a8821b2cdc39c873b0d4a000441e836f080e076c0c58805021a2b8c59b8725165e031c001804102560c4c3c9849908120974362410d88ba0426198834e81cf2cdc392839d165d020647a837d06fe2cdc3928b2f0be6039c04081c701522cea073cb370e4a2cbc01784d5061101c659b8725165e03f401784d506122cec5e785eb001e2ccc02e8b3d01e6039c07e810d1cee129c7458b370e661c946f48d73166a15646af8109021e14c4328868719ae33b459781310f42036c73f8e9314f63b7410281751afa0d646dc8db51b9a149454388810a12252c774869d0016195c15f8e990cc619ac3398f0711660b3c39c873b0cba1984352807101723b1a038cf071dba1a744598f6f166e079c34483a7058a3de43408070821f2cdc40e8698821b3a7c750890d09e501c65bb84a1167a1c94597890d021a062c13e880505f2045c08882910056247c267848d0b66175429a81b9026601c2086cf6f166a1ebc12a87f70be21a347c881cc80e301040384109966e1c9459784d5167a03cc07384a116ee03f4017800f16661ce401985eb0cba19840f08079090218bc0c5828b0056133c59d8407107a27840008749036600ec1d840fd8392008400f8019166e1ce406387250e76003c599805d166a1ebc01985eb12160b9c27886e103c2062c2b08255158a208c1b7874f13c21d32073cb3d166e1c9459787390e66031c39d800f1666017459a87af006617cc2f580fd166e1c942f585f305ce0504017872505ce050459e890d0e4a2cbc26a8b3d0e66031c05380e70f6103f648680a70d921cdc1af81e10ac22b14411836f13c2176c4588b3a81e7003c599805d166a2cdc3928733018e1cec3d780330be617ac4e788eb0e0229a459e8b2f166e243408a80a70d92037439b835f05fe078459d8ae31176188c3cc836f0885039e274859d04a103960c0873681b7205c4a040d581f6279c232405d9676003c59980d5166e2f3c2f580010e761ce441e86a5080e1e0c0c5805d167a0d6c42140d581aa17ac44c40d5805e2cdc3928b2f0d5213540d9407f832e065403f40cf93ce0d8a05ecefd074d02e605e8b31166e17840078b3300fe049459d878d0f0617cc32e866101aa099c067828f005600bc392828d05222cbc05080b9000220f206acb37011e1c9459740bd8e662cda03fcb3700261ccc5984035801e2ccc01a85e10bd6099c053806a802701fc5978035001e) (q (ReplayFast.packedGroup 6 0x1eaa14bc2f9052e026c14144ab8c7e12aa254c43714b111ae254846a8a172cfc5a08017074a0c4420182ae86271aac189450981f6279c1a645039416282441e8b3681272cfc2d2809289ef1e242d8421d8b820872278cdbf081a371c13c44eb903a003c1a5411382260d643d68909047513761608d7d0f5a116c6b0823a897f0f1452f8d610ab212fc6af431d8caa0c720dfc2c1037d13667578800899f3abc4a544af9d5e19aa1abc88106ad11be4408e9885d70bac1ab444785d63a62115c22b1b6d10ae1158db8801708ac005417582ea36da211c1751b71106e0ba800a858f0b1c3134411858e18a21e2c2c71b690ace159862487770acc326411382261892099c41b036d02360468b38802b0054099439387762ce2140c9e10725050e14081428787133c59c43b788de2cfa1a7c42b168103be0778b40867321b41e1411182222cba124caf51091055e0ab834e83fb07f45a0423584922d020a4ca110291082e488890f0afd02063928cd710ba37a4159864d02ea08d4040820a85b72cc467681310a1d00de4768961006d082e16d820a86272ccc435831283df35f40f78358863b195c19c420b84160c7454343398672082a18ecdb90f550a8615081750c9a044c1598ced19ae1042186cdbf081a1962160c1130c990a866f4830d05810a766df840d00ed07be15081ef102a0a72186cdbf0016103432c42db801636e432b4235966233b409881be84670b6c599422594ca08cc11a8a96824f2cd43dd812682671aec3624127966a221c186411f925a2cca08bcb35154a2292074c797080d038e02a811e81632cd455285f7048a06ea04cc08f0c2a15ba01fc09905c605ac0dc82ff007d01ee31c8220806b00d43998b3080bb032422340578d16238201ac03500ae2ce439c873b12b20c7402e873b06de1b1c59d405d95aa2b8c59d4057967e0fdc3208b3b001e049c26b84ab00ae2cd455280350e721c94597805d0e4a2cbc39c8b3f00f62cec007812709ae185402b8b350fd225ac5638317080e038c058405d822e20f402e80e8822f0564411813315a9038e08b8b3280f7015c59a803516761ce439d831d06f61fa403d4057967e00d439987390e4a1cec18e8b2f078a015c26a84d90365015e320873b001e00540008011080213741b7860109da2b544ac80571671034e01183b6806b00d43928b2e80b32cc402c8a78806b2cec01a883d01d2017605786c716720fdc047805c815f185459c88b1167500d659f8733166202bc5998b3b038e2c1c0538abf0c9e003c01a81250f0a0b8c26a878b0846169418482e9008a0a7c08681e9037a166c59c84b701c6089430380d3094212a4265885b13ed034e22f80d3005a163a211cb3305c610042cd84ae806b1ccc59880a7018e00d4201807c806b2afc3998b31015e2ccc01a84eb166a003c55b8423006a2cd400781c715823054278818b0f9d13c619185a706121a8a211c42304ba169459981af0b1a083c0938b3889d72cd426c84b6815f2cec5608c150db602bc0c587cf1669139659881b905fe012c08f44d98d522cc2179c95905e5133e57c84f6899b2ce41fb87688987011c022857e86533b2459c868b065113067c08f83150a21046c38d8903de0e5c3b78b33101212fe1138b3488531fac53d422f91d625ac1174057801e12dc30a8428806300c402b811e897b2244256c8dd168112ae30a849d8492003c2688600893729ec51589f50ca1124625685cb0a890b6e16d8592891f23dc483892889170b8c2614483916e158a239cb3d09a61dd2238c08f097d0f2e59d8a9107950ffe1fb83fe88172cfc1bc840a876f00741a883b688df16d42c4446d8c7e12f2235c30f0a89040e0b58446807f00fc08144658c9e1b0a22dcb351ae615641be43398f562a1a045c08b04ad09262758bcf067107c659f8249179e07c2227c5b30b7a2d2a046c327011a06e203fc07f0c51019e04f80670505005e00b801116821364178444593fa2cea221c96311ba265a21cc4db03090d5e331866513ea3a5a1a6c63d130102a625380a706ae02a2071c34d12de038c2fc44378566188221acb3f0b4a162a219cb39020e18ca218c94312810df66be835882ab041c49d41518e32335a0a4c15102aa05644118148865f0df4197442f8e662cda215ca070f490cce59c840913aa0cca1f7c7390e761d5c1c940e195ca192459e8a0707dd01d603a82ff01c210b2212c091108d108e3b08b3a848309043ff8b32883b2ce44a784088837230c45589b480ef372c6f0406780ce01dc232441995c628321cbc815072d104e59c83f70c2a10c2124cb3f0b920de412443ff8c7a21e21d2c3a516810fbe32786410ad10c7e35b831e84272d0431f821286d3060c371432b851a0caa14ec29d0a560da21f3ca910f1a1ac21e7c905120615fa0fbc37912462cd42e481f7079e2cca1b3cb3310d60d9a1f1c8710a8e15343ee43cd814e1ccc59843138f1a0c4a1e2c1830f9d0f0e59782e710d613042d543bf93b2000e1508002843f2ccc2d2821f03d90b6e5fb858483fb2564469403d966600f416d85430b3d014e59a81cb00a607f21ddc729081226c40dd43b9967a16fc2688602876f0fdc193846a84b3221c0f08258839b073459943a58c7a0e921dac1bd06fe1c521d1c73316610e865a08a071189000e1b48003053a06e21cbc745127e) (ReplayFast.packedGroup 6 0x8460a184951d02084228dc3bb0a361532293c4dd0582149a310cf8b0c41136e7c584da87a73e2c1e945119f16144236acf890c411b2e7c484da8d933e2428846919ec63dd231acf610d2111be740846e8b2f3e442cb46259f221892319cf910c690dd61ba8632895f12bc31943a9875218ca336c3750cd919be1ba866e8c9712bc337430d861a192a267ca5f0c95126e24d84ce8d8b126c769468594f63b4a25fc6850c05103e2078b3e858f12fc16345258e4a2cda09bc13709510b763d482dc87030e0459e42db8a4a01fa0a9c2db166233b4098830c829f054c0a740158022005225fc1bf097d191e15f86468d872a1c18e86468d7b2b5c57f8ad48d77166c21a41d383a6074235bcb3915f228ba359ca8b055113d66c38d89147613d22e1cb370e4a2cba1e2cb3f0b4a166c1e241db903e076a16ec2dd0b851ac64788a1e80073e047c18743000506fe0df854c89532cd46ba84a88d571d043e045679dba0f4438d44a9844e12a22aecb410aba159a027c01d009d1a8e2e2846a8d3b029c324806c8abb304c2ae46938bd617b43b742ab8bf60aaa239c209073217ec0b6884f0b090e0e1868dc6870319241c18381030e11ca347c44f0341079676e83d103c90f9e1f38b328d0f0f4452246839ae610da340c01900421b845c98a38809f0064027467d965e1c9459b42ab8bd60aac44f46798c921b8233bcee50bd629422d6cd730b5a2cd2295cdab0e82254c300852a8ce717ec4c746718452186a2f0ce8b150e26b42f08601131919ae5978725166d19a620682788ccb180c34445ad9666357c2ac84a8885310a4768458d8d4a16b2207c4b5089e1632163c3a7081e1ddc16346039d16180c13946638c8619fc2288f6e8cbf1f0405e874114ae1a222a6c3bb0a99196e5a0896b0bfd196621587aa88c706cc1fa84628caf064c38d461794821a2a28dc617056507be7c4851a80ef36fc21181ef00ed185e30b837c8cab0e1c0ea46519dca17b452841bf8226185c0df464d83c2158231dcf610c75191e7458667059a0baa322c68f1f0d190e426867c8c7721347bd46399dd63c02319cee90ce118a67748f008c4f195432c441b8836195a005c00b0cad18967dd86828c433eec322461f9f76187a2cbcfbd0d05136e7de8644870f3ef430f431389ae0e1a0a7c14f06250056200801484871974121446b8c8e11aa1e2c79f167d0b1e18682c682af054c0ab43598b2e1822186c2b3078906fe0df835885eb0ea433740038aa22a143be800284fb1f2c3aa421f8e66031c234421d85ea223a027c04f043904d639981350e0a2cc209ac73302690576005830c826b04d459880a706162cf40ae8b3b006a207441680e10f1a0e844b6896b04f904d659e8b3b167e2ccc0d784db1662057440e81351666057440e8b3b167a281c5728b3f035e136c1b18045092e188452782230382087a09acb3903fa003c2d28134843f087c0464621806a07f217ac95d13f5098673b874682bb1ccc59f8b4109b62cc4354862105ea183c2aa826102b9188e66b85f48c431ccc5a08b3f179e136c59886a902160bb45a0825504a60b4229fc53f13b115c62b885630879090e2d182428c270fb41f88aa0826b2ccc26a81cd0269136e3928b2e852b0a5416a415f89b6057a0aac73b02a91826745839b0bc10d8e25e836288533a0474984288c070b3444e46019baa0a4c6e945fb804600844ca45ed82b6058c389416d82da05bc38945eb8032006c4ca45e184120b341cc427d8dca24040c5827c826b2cfc35484b7026909264eb824885df134417742f5896e137c060808305e9103e20783a68baf126c76845279afa149a2e8c0850531173640e8b408b0b36fc2c2457d96762be4458857c80e7207403944f194be13c20d8c1b1146d172e53d84ce80071e9c00145978736165a1ccce7f0731161652f85848a67297c207439988de14ca07dc0fb0ec90cee59f84d106750b4605386410dfd04d618489f0823b0e647c882d0813b2cc404e8135094204722c8c3090b21063e59c818f0c750a2624c89c880d301a40a3424b84960a221c6c38d005a0c422e4c309012516ee00c865a835323a40d445b1965e01142d2834114e60ec22d6c95915a90e1e26883871675000e00189da8b3f36fc20689448b3b00d459b459787be0822282c40d0a0916262ac8a5f1bd236fc2c2cdc7074f10344c6405780ae0e9a1dec94f0779160648e86ee8aff03ec49d456b965e04a42b545798a7a3b74772456d8e662cda141c1e1050505f601a817c89cb2cc406184e487130e245a0409581f627bc4f3809509d1111e73f84468a2b2cbc598813119ae33b46f48b330ab2357c6df851488cf11845e2846684df1584445826e8a332ccc435875287f32a443b543299d02146202bc05706510fd61fc83f4826f104452c81370a1915a62e08954835322bc0d44223966606bc2d282228ac73e045418f828a9b0acc22d8d608a8f0d7432484a7132515162ac823b14b10c86053832089bb35cc26e453f872e2962299c20909b227d474940a58926216a043c0a507f2021a1d9c3d907650ace15983590f5a242421b40fd8efa03f2295c9d90452296207ec3a701fa3bea293c3590c2e044a292ca590c2e1042096cb3d0b7e04b228fc3f709550c4e5998a910625145e5a0863d07550b5e16b84aa8a1f160459944238846))) (q (ReplayFast.packedGroup 6 0x3844ac881d0d9a003c3028b310b4a011432482c30342248c1e485bd005a097434b87390d4a12740fb86110316086c40282f902722144131852083ef2cdc0638153107a1d5c41785db04ee160c062c35f018a0bfa03ecb3d03b6069459b8135166a20743028b310c9201f424e8257167a280c0fb42578ac21efc527407d966e04d459a80e112b22074366800f0c0a2cc432489230ac201f4308818b00f101f659b80c7001e181459880a7107a000403e83c4834b2cdc09a8b3501c220743028b310f5e043c41681ab03c2222410d818b1242256440e8739016a1a943c689e1107a194c4e5857d15162a3c0d241a3966e21bc43382e70d62256440e800f008a2ba40d0802d04ba1a5c0638739107a111419986a5016a1e144ce8b050bb2068c16241f78612020c05041db83b62cea0f4c20313c61b2431981d5023a3e143988f070f81076e0708b37026a2cd459982c319ae15346b987270f5639dc0408e8b085e357c15d83971bd22a1c2ac8585088e1d1c0a98ec70c1212bc5988dbf0ee6145437d8739021e078440e87af035620b459e86491ede05dc76e80a71dca3c1c31c826511662a74167867f1eae05f67458f6f167a39dc398851107a6075408e8f850c8a3e043a1800304fe197a0bbc959103a02d4599878d0d4a222443587af15d21ac44f386bd03b6035c3e9850f0bba2a2c54782c506ca0aa418a88b9031e06ec27e817682a72cfc0a980e1070a2cdc40e859d0bcd054e59d8b3f167a054c2558b4082a7038459b8b3f12b220b439c84ab0711038659f8b39070a2cdc0708135166a2cec1bd881d15ca1fa40be40ff966e04d459a805501860962070c0e102a62cf44cb8b310ad9038659c80e1168212ac59e40e181fe054c0708b3881ff2cdc416873909d62cea070cb3706f2207459e89630d9a04d459a8605166207dc16185bf092e095c0d08b3b0b4e168459980e10f1a21ac087808f018e130c0f0844b01fe11a424881e882a72cfc59c8385166e04d459a815316760dec1a581530b390d2e3f483a082a72cfc59e8b3902a612ac5a041e59166278c07e86630d16165c001865481fb03f44f18f810cc61bba0a9cb3907a22cec59f8f5705863c1c7b78b3d0ada2cc42728599166e04d46b98b350586335c2fa87270a9a20747458ec91672020473b8de91666357c28a85590b121eac416842902a61ce41cb85e106960bd434384ef03ca22843a944e58a3e2ce21f9c43b09c9010602083f3075911163528445036d067659c894f15f22ccc3c6887b03390fe64788a1f16750f2659f85950b66163a105c87d0791047e59988eb023e082c3fe87f914850ef63998b3086a7098c11641e987c60d22062cb3d0302202c0b880c503d1058e3b381630b5d0d2659e8735025a06041a94033814e00ca196cb3315161ff42c94047808e139a130c9911db905be1a483f882db28441964167967205bc0b3819302da3b1c38d8a451dba29441de826089ff17c438a43f98f1a2ce4574823f07f1067659c89d309fe06722a2cb331abe15121d3cdbf0dc20e9a13bcb3904ee16a424c86b68ce729440b68672877b0ef459c41cf8256073a314c0030db916be76e8ec716721c6c31486770aad13a627485ae839f01041ee878682ef05dc0e74773966233b4098862a8edb0e1c3b5c6c90a2211447b787308ed30c242a1416982d2064a15cc6af057119c652885d70bf619c23b3cec707321d1c328cec716721c6c314865103251d8611d87128c17182c59942758a9a35cc59a87c704e91d7e4f388eb139e1d664a789c8870733b426e8d73166a17d413ac3830eee1f4209bcd73047601fc13a813683b7076c0db451d967a16fc28e460b8d5e182a1dec9cf07791b9e3ac8070828b273c3738988817f051405f44ef9dba0f4427743bf94a20efc37d46e189ba35cc59a8b331abe156411d87d08af329142bc86388bcf2d044ac85e68ccf244447d89c88c6b3a2c2148a550d0e1b8431a43978cce0bac2fd816d072e13c231ac8a10c690936763824c817b35cc59a8d61017a2cca2e7c3d11dba172c2b388b3059e29443af453f965e1c9459b452b8a56173c156c5fb02da0ab429f46358cf61894459863503a91d7e77287c10ea72a7433f86250ea60752309ca510c2610a2339c42914a219cc4ec47538c3e1d362888f570e6118d639b861e869b3b1c2148ee504c90c6e7ab864483df3b7431d86cb03aa0e1c0f78f850e6218d47b6868d069a0c6a3a5c283016102f63e080bd1de23bcc3a086891372143425f474591661cde4f186c88de722cc37946558d921952126c71b0c5214ac126400b8e4e002a395c22b00151c9e28d842a8e2f149c2154665817a1804332457b8046006c1858641014e15ea38ac7a70b9d1c4e29983a6855b17ec2f582ac84cb3b1c13242f787da0fc42fd85eb05ee2ab210bc9e9042d0b3616687468dc73a2c52a86e28df70ca42eb44af8c962524257465f8d122a02132c26502d2197a214ce8b085109967638b390f82099432fce8b0cbd1bd61d488a081fb278c33f859703aa0e1c36485111f061d0c07e87308de7278c37943bf8bf605b41df46f38cfe1bbe36486cb0ca91bae4dc8ef28dc7172c166849a8d0b1a1416686c48dc30f4432546dd8d1625fa36dc2db13b119a629986688d5722cc0ea89e30d920e1a163cdab058d12560fd86ab0e61) (q (ReplayFast.packedGroup 6 0xdfc0018893167a086c31f8b33018e3dbc59e8b3710d604d459a87af0a760ec4018807d0d3220641f7817f0cf6165c0ea83870d92278c7ab404183ee3b1c73b8b37010237a409a8d731abe081459a8b330ab20df432c8a8705d6067429e8b3f167a086c67683a70c120bd47458747000612f439285150bae291478388b3059e3dbc0bb81db11262cc44f3878d15f218fc43587af00820dfc01d83af09321d6c1058819117215840c780790e9e062c2878a1d0f0101060018455097a2cdc09a8b35167e2cf4268819d04362cc4063853d13ce18fc7b781f71d8e3a2c73b81b3038e061c47382bd0eb62014064839f13aa270c41e80cf119a016c1b882370082251c4ca867b14823d5c0b1425b9ede2cf47458e7713c619fc2cb81d5070e1b24314851084b33dbc59e871b1166278c33f859703aa0e1c36485111f061d0c39885530e29082e4f38af9166e2ccc43587af08120ad43ad820b13361d3c40c850f0d66158212bcb31018e279c59e863f166e06cc0e3818711ce0af43ad8805019203b41cf89c3107a0bfc51080ce82ef2cdc59987af103a043c41681ab0e7205da0fbc3f7000507a6520890d0f4d076e2eb813c833b000c1fb8b3882cf2cfc26f84c882a7159c072413d948a22cc16781e51ead04e645088b3023b19ec4f180a18b2e028207bc9e7129e2722070c633023a0752033cb31094e029c0f0828300f20fa403380b30fdd0286364838703a901de6768d73166a37a41d38076800703840018b3b166e04d42898b34805b2cdc09a8d730a9a3b747458ec7010239dc6f48dbf0cb20e0c54385e108620bac1d480e511421bca001cb3f00062cf401689970ada2cc2016c19d167a00b45a0863f09a203844a780030b7e0de40a98b3b15f203dc02285a50232068421a81b50cc2197409c80a7094e1474190873f027a0b7404880a105a6097420489d50d3e059c290419d8ada2cc20b3c2e107b104e63928b3681ef000c0168b411e0e3d5c59b81351ae6357c1028b35166615641be842b0f562cf4268863f03b633b411d80e109e239dc6f483a7088e020417583df0a7a054c76383990cde22843d78b3b0b7e3dbc03b8a51148a22cc28e83210aea278c07a82ff0cfe165c0ea83870d921d0c0ce80c704aa096c1a94077966e0ca43928514805b18145988b3b01c2253c59e8b37103a1b343248135166a000c2df8379014e0d7428e877506421ba407a818b05fe00b459981a1111a003c30885ff107900b659b87af04d6043c06383c680072cfc59b80030e662cc2001cb370e4a01dc59d8f57005a000c09c8153166e03dc3998cec81ef2cdc09a8d7319ae1c9c6b08131167a3b1c6f480f7061a095c59b81351ae6335c3938d611e0e3b740988e8b1ede2cf476380e1010239dc6f480f7061a1d1c54382eb01ca0ea4459852913c619fc2cb81d5070e1b242888f811f061d0c398855309fd01de070802d00063c1c09c8153166e020473b81351ae637a40ed8ced05821c5c03b8a8705d62cdc0b3872519ad059e7458de9166e04d46b98b35167a2d04268863f03b633b438b82c100ee2a1c4d684dd1eae2cec76e8f6f1d8e17d42c484730e8e039425781e9116614a477289e30cfe165c0ea83870d9214447c08f830e8629fc398400383ee35840988139005a2cf40a98ec7166e04d46b98de90e4a335c393821b19da0c3407b8257166e04d46b980e10e4a335c3938f0716762be47ab81f71ac214f40988139167a00b47458f6f02a63b1c0408e77166a37a41868a8705d60bd445080f70e8e059c7b780e10a7a39dc59b80811bd204c46b08cd7026a35cc393830d150e0bac17a88a11d162cf407b87471f023e0c26087430aa61e9c5288a45116603f434580031b7e18aa0b3c67b0b2e07541c386c913c622cc0b38a4514a20efc2fd884f1b7e18aa12bca870c11086e3998b3681ef358459b81351ae6335c0988b410c7e2cd46f480db046a0c646c38d891476098c30386610482214406680f683ef038429e8139005a3a2c0a98ec7166e020473b81351ae62cd46f481db19da137438b87ab150e0bac4d68f070e4a335c2fa858908e61d1c17a80c701c214f459e8b410c7e13447b78f57114207dc59e8f811f0615442a982ff05c60d4c12a41f78cf607a42cb8a450d5507a60538b4114a20fb41f881df04aa198426541e58e3622cc4f180fd0cfe3b942cb8a5103aa17ac2f683870ede1b220edc733166d04e67458e771bd22cdc09a8d731abe081459a8b330ab20df432c8a87135a0204175802d02a63b1c070842f19da0e9c3a38609095e04e476e80e51e0e22cc1678f57034b2cdc2178f6f1cee278c33f859703aa0e1c2888731069a1c9428a41638d1607a209cc0e10a7a39dc59b80811bd204d46b98d5f040a2cd4599855906fa196454382eb1d1626b40a98ec7085e33b41d386090e8e12bc6df802d1ede2cf459d8f571e0e1c944508cd70a2a1dcc2148a4503c900b60168b3a81cb1d1c76e8162818b2cc405381e101ca01e203ecb31014e078403c828303021c0c17f880f037100b659b881d01c2256401685ff02da20f2016cb37103a2cf4070895915d219243668605166201f4016869711ea0b9c0a982c303b606942d28045018e1ce435280c5107a071c26a8308818b22c441785db04ee0ccc23f80c4805b01f41738b3d03b6069459b8135166a) (ReplayFast.packedGroup 6 0xfdc0698066801b2cdc00680730709031633085c50c6102060408b3a818335cc2a28b3481431c9459b4081801a2cdc09a8b350182028404040c18a262ce2050c2c30b310206006845101823db40408edd0b3a0e1459c8ec701410306006851f16762ce459b81350a262cd2040cb37026a2cd40068aa5000623ac441836113ce23543f08371126a24dc0408b3b049206c42e94081966e000c09a8b35001a0d8402d888703c2046c380845309562ce2006c1e1167a0204053846d001a265c07f82ec801b2cec0068f5681432cdc09a8d73166a05746f4888719da137432c8a870c8e2fe40018b330a320d9c1f383a70a2a1abc304842903260ea438d8ee504060b3c33d859703aa0e1c3648a9d1e0e1f02006c0c901ae2cdc0018b39026a2cd44438081014e3b7459e84d11ede078405080c50cba003400189cf11d6029c59e8a690e12094c240400d82360304014800d0022030c09086bb0c5e01aa062cb37026a000c7b780811dba032406b80a116722cf42688b35110e0784071800d0022031425e857f023600a41e240c58192035c59e84d10c7e077a060c1e1166e04d459a80a708da18fc44382ed0f62030406240e383c22cf4053846d05e1028659b82491d8e2ce46b98b3502ba37a44438ced09ba196454386471d1623ac444888317f22ccc28c836707ce0e9c28a8a910d5e182452a84290a1e064c1d486511dca1f643eb85290406028206bcb390006078459b8135166a2cf404080a708da1344443800f12b212cc048857f0236033c00680110052024c59c8b33029e05ba067c0a70689032628f8b3c8143278c33f859703aa0e1c36485630ae20daa040cb3d00061c0428f8b3880fb0c3c248406185ce1932016c9c90812069c21e4003967600b45a0800311ba2cdc4168739071100b659d800307ee2ce4030842f005a2cfc32e866100ee2cdc09a8513166901de59884a708022cf41dc848307c6061c176885301c501862178b3b000600b40308b37026a2cd41fb85131671018659f8b310d46129c2008379167a0ee424186ed030e1684176885307c6038a018c71b11663dbc12c89e31f02198c050402d96762cdc09a8b35005a144c0ce402d96762cdc39980310006018478381f7033a2cdc03b85f30e4a335c7ab8ec71cee2cdc0408de9026a35cc67684dd0cb22a1c1758edd166a3a2c4d685f508e60ea46df8b31026209d421880e511660b3c3a38f6f167a00b47c08f830e861b7c12c4077800600c459e8b3f080610041e281eb061101860308b3a808308ac6df8e770cb21c2c36185e10081018610d8b3100c22cdc0ce853d006207dc76380771ac21c947838f571cee3a2c59b813519da13746b9823b166a37a459881311b7e335c1c184310e8e020432c8a8705d626b423982f5167a18fc59f80031142100403e88b3148a294474f8ea105c607ac48682df09e501f673b8e8b0e8e3dbc59b81351ae637a44f186630b2e07541c386c909821dcc1df825a80ef2cc40308e8b1cee37a459b81351ae633b426e8659150e26b4098819d0a7a2cf459f803103ee3b1c6df8b35018e01dc392865d0cc23c1c66b85f5070610c4239874700fa3d5c52288b31cee2cdc0408de9026a35cc26e8659150e0bac17a8b350f5e2cfc59e84d11ede000c45081e51126100c200843f13c6198c2cb81d503d60e1c18486c90d7613ec1cf8f811f0623042a781e105f22d2c2fb885102761dba03bcb31018e2cdc0308e8b1cee37a409a8d7319da137432c8a87135a02041758131033a14f459e863f1ede00c40fb8ec71b7e2cd4783872519ae17d41c1843108e61d1c17a8077033a000c25e8b3700622cf439280c713ce2cfc26885a5026a2cd44498403080211542cd83c50612085447a837f038e0bec0f180f704ae275441e80f9082901de09e807714a101f673b8e8b166e04d459881311b7e335c1c18de908621d1c31f8a5100ef3a7c75082e3121a242c2794061967a2cfc268803103ee067400184bd166e04d459a85f308021ac40308b37103a2cfc087882d0e7220f40f080b501ae071c16c807680c31cec03e81a300062cdc47a80f7107a031c4ea81c706720184184407d966e207459f8739107a02d437b80d7038e15840c581e108ca01de18483c480632cec59b8135166a067428980311675010617a871b027100c60188f071dba3a2c73b8de9166e04d46b98d5f040a2cd4599855906fa196454389ad01020bac0fb819d0ada1c9467680770a2a0e9c24d80e5095e22cc16780411ede067473b8b37010237a409a8d731abe081459a8b330ab20df432c8a8705d63a2c4d680310ada01dc3928515093612bc0fb8ced074e039478388b3059e3b741a68a9d0cfe36fc66b8773079a2cf431f8ec7021e07840be8f56808306947ab4031800610042018b37026a2cd40ce81f702ee3b1c73b80811bd235cc6af8205166615641be8659150e0bac29e8b3f167a086c67683a70c120bd47458747166218fc7b7886b0f5e3c1c39285150bae291445982cf0062169c1188f5701fa07a43454031808207dc7638e77166e02046f481351ae6357c1028b35166615641be8659150e0bac0ce853d167e2cf4268821b19da0e9c30482f51d161d1c00184bd0e4a14542eb8a451e0e22cc1678f6f02ee076c22a889304ba095c10589d500620e547ab8e9f0c2e03f2018c03b167e)))) (q (q (ReplayFast.packedGroup 6 0x37c01f835f00ba0bfc599837109721e0c1e740ab822201d406f845d050901d606389e712c6272424c873316621ce443f873b02be19ac59a84d1031601d43588151107a1bdc4908b33007a01143604075830e060459c8615011e0b5c01d88a900ea04a405587c882bf2cdc3998705166105563998b308213258c08e871c807b2ccc0f5800f061201141718963000606040848b3303d60c242d282e309a2003c148828b051e0554200871f0366166c2de85b310a200f20aac28f05160a44171863f09a20ba4007849d049e1c942d884930d1d042609f8b3916762b8c39281090802024a084c15502120684107860504ba2cc417f80c712f105560498b3282a31ac41b741439672266c2804047966606e417f81c9008e1e4a095c36f16810446095817882032ccc59a85591ae6357c0808deb0e661c945988ced19ae04c40a1410196662cd42ac8d5f040a116c6b981010e2633b40a8843680c32cc408880610781053e571858c820719fc042406588ba0b8c0818064829b168c17240a385c606bc26280a2828b0114199413d89da067a09dcdab0a5504e65988ced026206fa05fc4ed0c2a1b640c8817a813f15645998045147636246c3824103ce13d4428854301120a3c04f8479017d04d632786808243093c116411f93ce1d62070cb3d09a2038206bc53301ad047631f890c822b0e7c1f0410f89622cea082c20909b227d416640ad8f561b0a017c02f015904060898b351ae615643b040ff9672125c19e81c108320d8a07ecdab1dba199207cc765051216aa071ca9112720ae2070c2b70a6d036e360830881af103413c40d39b560b040ba84dd0f5635cc59a8b331abe156411d86688193073418440bb8f5e1efc14f40b596660b8c02285a5039a1f8c3b481ec816710dc11d8cd704a233b2050c67f14822744042405d81760172042c6910a220c6c0704073826a2cda038cb3b1eae1d0c08e404d9eae2cec74586090e3622cc3a38a511dca1f0431d86630b2e1db40ea400d8da620f2005cb3f00162cdc3998b3080172cdc09a8b3500161eec3de807300062cec006810711762be42bf804d0d8e1bdc11f814507ee11d408a404d801a01cc0538641166e000c09a8b3500161eec3de81070afe2cf459d88bb00e206b421d89cf0e0e024421984d10f5e2ccc3df80850cba198406382e309aa07ac3d8803902020c041f18181009a1f8a042cb37026a2cd400587bb00061ef459d800d020e2cf426887af0f7e0e344914071967a2cdc0018073026a2cd400587bb0f7a041c2bf864107ee0454210849c809716f4235400d966e2ce428f8385006a2cf2005c0c900162cdc09a8b350a262cea005c003166e003406480710e76273c59d800b10321d5408380b30d6d002e2b68b3d00e6034c32e866100ee00340648b3b000601c44e7800b097a02cc383400b89aa032459b800d0e7604d459a800300e601c40428b3d018e028459d80d3016a041c0e389c50e4a335c2b68ced0d323584330865d0ac22be445d8f0711d6148c2688f6f1d8e273c320804b0ee2002c1ad82550166098c1e1826f08fe121439081b912721ae4373400b85ce335c0988b37026a35cc59a8de90366166c01c800b02520632005c00b0e2e0c3454386471d163d5c59d8ec71dba07ec28680db0c120e6c1ba88a10cf6165c0ea83870d92278c459871b044a16943f9404b966e04d46b9800b026233b438b830d1bd22a1c3238f571676190476e8003166a3bc408a88330bf21ab4250837106b60d544508933127206cc42780db0c121c6c45989e30cfe165c0ea83870d923e043b787b507c6012c17c810481ab15e477288b313c619fc2cb81d5070e1b2424a851080ef01dc4cb40b583562be459b8249018e23ac4e780a70c8229a4383817b1276117c08a809106be26dc13780b481a72cdc09a800d0ac20b9c0018b3b167a032403880850e4a13444e780d3097a100c200870701220b2404940d3967a028426886f8816b10f439086b90eb9028659b800d0e761ce409a80c900e22cd440e8561035608645748959166e207400188eb139e2cec45d86a5016a0a9c0164085966a2ccc59b886b0ac220640aa883d138a22b459d8b3303b221ac28c89cf06ce2be43c686af0726047a038cb3700e200d41c24071967a000c06483f7014e190459b807107ee029c320895912760354210849c80e301c440c80d7093901c659b800d018e04d459a800300e6034c0508b3d06da134412183f7010a029c32085610d320b9c4cc83190cc2038c03881c7036a05540af850880e32cf423181b3083e2a341ad88650aee01c2071cb3d037a00e434a814d05fe0f8c2b28181068d034e1fb80a70c822cdc59980d310d62cf42b08819093a035e21080d502a9032659b80c9167200d41c240d3966e2ccc4358561103a206c11a8b3b029e1e3436b827c81932ce428f8b3c80e701cc59c8701000502ce41888390ac101ce59d8b37016601cc1c240b38a3e2cf2040c73b13ce23ac41e8877119a2724483837080a306a441e400d966e04d459a81e1110e020400680c90c82029c25380ff07d2014403c8283016613a417681c70c820a0c27484bd03c2000c59c8b3701a622b410f81b906a2118423f81ac81a720f459b40c9800600343808b3880cf0d644fa8208801b020459b8135166a221c033800d1675019e32080a7094e) (q (ReplayFast.packedGroup 6 0x1fa45a04085900e2d02040c0010bf901f600086f880f3000414d40778002077a03ac0010bdd01964128b4080bb0004307405192b22d02024ca071681011e5088b40807f208c5a0403d89be0da201dc89f052e265201ac3bb08460a742a6817500e636aa000c001167d00ce7728601017900b625b8456804f11ec24b842d01e203741ea402587ba0f5c032400180022cf401a8b36801f357c0898dab1ae608ec2998aaf1b7e0302000c00f09a200041ff8b3880170d240dc80f513f1000631f8b370002009400782e90e6600d4598807d00ee00b459b873316621cec39c8725018e000431f800b16660094268800f004d00b659b883d07f1009e411807d1676022c3528783080e053c27c818b056215442a4854f100a0a2c22e88510221009659b8725165d002e000800f0815002600585c280032cdc0af866b00161344007800907fe3b1c6b98dab04562ce46f4872519ae1eac3618edd150e1ccc6768b3102622cd42fa82c70c120ea426a840d1e0e000418481eb030e2ccc6af85150ab210a42bc8ee511660b3c005813119ae134400783ff1bd23b1c76e8dab1d16031c01a8f6f1b7e047433c80fd097e265454e868902061a340248a311cee0e3c088400182be19ac00582e909a2003c00483ff1d8e35cc6d5822b167237a43928cd70f561b0c76e8a870e6633b45988131166a17d416386090752135402583cd081a3c1c745863f079200944118dbf05b6276421485791dca22cc1678035107a3dbc00083c51666357c2ac80fd097e2a7434481030d1a1ee454b891f07f50096063800f09a20f240af8b35124619ac00582e900120ffc7638d731b5608ac59c8de90e4a335c3d586c31dba2a1c3998ced166204c42fa82c70c120ea426a804b079a10347838e8b004a158401a82e71ede242c0138001078a2ccc6af85150ab210a42bc88b3059e00ec268800f02be2cd4491866b07fe2ce41e682e90792256401987331662012c012856109aa009c00083c5166621a443a87390d2e24ec59d8b39115a273c075814f100e1604016403b9cee0d3454e81031b7e04744ca82ca804f1344007815f0cd6002c00483ff16721c944ac873316622cd449183cd05d20f2402580250ac20b9c48586971d8e35cc6d5822b1bd2335c3d586c31dba2a1c67681310bea0b1c30483a91e0e3a2c31f8873038e2cec0758dbf023a265412688b3059e009c73b857f084a22ec4d483f3019d00ce268800f02be19ac59a83cd11ea23cc478836f05d2248c1e486051662012c01982e70ac2031c012403389a2003c0af866b001600241ff8ec71ae636ac1158de90e4a335c3d586c31dba2a1c4758b3511e623c43028ced166204c42fa82c70c120ea473b8e8b01ca3c1c45982cf1676031c013cced16721c9466b8b310262002c6f482c7081a36ac783890b10e600d40a48f6f023a26542f880271b7e1b6a013cec71d160d3454e80a0804b2cc40f084810066247a004c15509a2003c01284d1001e0ffc00488eb1cee3a2c4b1873b11e20dbc268815f166a003c59d860519da1c9466b866b0262002c6f48d730f8e0b1c3a386191ede14f46d5822b0f562a1c4d686c311ea248c17489e7081a3c1c31f8ec70c12192c01381e11b7e16ec08e82db132a27645288a41148a1a2c45987c1059e2a7433f8085079a01e402584d50902062c01e802b0ab2248430e875b0d3e357a013c15f1ae619ac0058dab0456002439d88f106de2cec6f4896311d6134459a800f0c0a33b43d586c30a7a39dc745872519ae04c43e382c70e8e2a1c4d68ec70c12192c30c8f6f11ea0f2449182e9081a3c1c31f88730ac2031c39c89c314220524173814f02121e9c6df8a5105b629144ec88b314820b3c34587c1153a19fc042868d0d12098402584b1012208b409783e305fe033444d8355088100961ff8b3880132cec3998b31007e0c3c17c81e1006a031c4f389631392126439c887f0e76057c335800b166a18fc26886a50076279c39c873b0d4a00fc0f080c712c627240af866b00162cd4268800f0e02109402889d7139a2ce40e388230f76185416b86bd0ac20b9c06880f90d4e049401c8027004a0cb41b98115160a002201dc07505d20444023815f0cd60ba401a80c7166a18fc26881c710461eec2b082e7007604bc1f185350b66247c402403b8f260484116803b093a020c20081b2808f0a0441e813304ba22c40578b39011e04342168b330f5e01741738805121a011c14880df090e113a02ec08f05d218fc268813f08e208b422e806b01bd00fe4f38963139212643998b3110fe057c3358b35167600fc1cf85bd0b66017459987af01560204333890f091e208c49087830faa08ca055c66b10fe1ccc5988b3b007e0ba401a80c70c7e01d40558121060e19ac00582e90e6621fc59889e712c6272424c8b3b007e031c39d8739006a01d405587930076044431f86a5093a10040d981c702c20a0441e825d11621332090c805048e0482055c5b30b7a19ac31f84d1025e033403583e3123e0cfc224817080bb031c005811103d60b8c02286c10e1a16a41848425019a0d04032403f806a031c4f38963139212643998b3110fe057c3358b350c7e134405589e70e721cec3528035018e258c4e484990e662cc40058701084a014459c88230f76185401f818b0646248409287c5166500fe034852d0a6a) (ReplayFast.packedGroup 6 0x2cbc027854d015a3b740948ec70f562a1c0c8860907522284053863f12a60d540348179139e24ec2bf80950876119c00a85df021e11f40a5817c802b029c1aa8069056e2cec010801d128e3d5c597804f02523b1c59a81eb09aa18fc3d88467018611f407884f5089e12d45a580e103a214e45528241031600540f0832500b60ed200acb35154a3c1c0018dab19ae0eec0ba8de90a9a02b476e87ab150e064430483a911421c6c45986430c7e24346b98b2f081a2cdc00a87af022617a402d811a802b36fc59781311dba335c6f48b371e0e000c6d58e8b1ac210dc2cf84291dca1ccc3e08ced097e053a008c2ff008a0c2400880d1036613b400a825d018e25e2008cb2f05c600440de80c305be017a0bec0910b8d05e62fd8edd1e0e39dc0264069894211dc233404f814e18fc0c4869d0af60c2c0278069051606e41aa8569056e03d425081dc82ab3d5c4598529034500f60948ec6805700ac0948b38805700ac0948ec680572cdc05187011cee3a2c6f480030e4a335c01a8a87135a36ac2068dbf0c4e191c32e86611e0e05e40158b3701461c9433e865d0cc22f3c0228155035e00f40be81850b6e247c39982d1166105e66af82b303221d1c30484af034a000c6d5840d1b7e189c59b80a30e4a335c01a8de9150e191c15981910c121c0473b8e8b135a1d1c2578f0702f20fc45288579116619d40d14179966e1974330819f000636ac2068dbf0c4e2cdc051872519ae00d46f48a870c8e0acc0c886090e0239dc74589ad0e8e12bc7b68b3d1e0e0fb45288579116619d40bc419f923e067a0d2c5ad0c2615e4459867503473db459e817996763d5c2288178833f19041e686fe830b169433e80450b1623d418480c7023e27543604155800636ac2068dbf0c4e2cdc051872519ae00d46f48a870c8e3a2c3808e770776116c0c88747135a18242578b3d077a19f47b686611e0e19041e68b3b1eae1144450867b027e1b244f188b302aa15e2089cb350d7e221c181402b966e028c3808e771d1637a4001872519ae36ac29e8f6d167a19743308b331ac2068c0c88747167611447ab80031b5610346df8627006a2a1c3238f0702521904763860905ea228433d813f0d92278c459857914a2184c74f84a900560f3433986ff0d05028e0018dab081a36fc3138de91e0e067c0c28d61040a05d414e8a870c8e06940018dab081a36fc313819f030a35841028175053a37a45438647166604a4763853f1dba3db459e8b370cba19847838e8b0a461ccc6768113032218241d48b3b08a23d5c450867b0b4a04fc36489e311661c6c126874112a6089411d80a31ae5069673b81a3032204a47638f6d167a2cec22881771ead068e6b08b3702261ccc676419f967a1b1c59d4185800604a476386411b5610346df86271eda2cf46f48b37179e3c1c0d1870909da2cec7ab8451030a1ccc0cf41a3800636ac2068dbf0c4e2cdc3928cd7006a37a45438647077604a476386411dba3db459e865d0cc23c1c7458b3b1eae11440b18e77135a010434081770322146c6ba83cd0dfe0a34149828b055608241d488a10cf604fc36489e311661c6c7788ef30be21cf43ca84f6833f39dc29f80031b562cc467684d5058205d414e8a870c8e05dc02081910a8226142938113061235d46af820d0f1d061659d88bb1522127c41e41779dba3a2c3048153075205da020ce771dba000c6d58e8b1ae6116c02081911de23bcc3a086090e8e054c4dc83a90a52261c0c24163967614fc59b8bcf11d61ccc49d883d1176272c59889ed038e0c5c3c18a0b040e0e2c06886a9166a2a941bb415594a201ce1f683f10bd617ec265869a800700240018b3900e62cea001c2c3060a2cc42cc800280e72cdc2e6816300a2055441e4003801201cc59a8b33166e173434c80030f5e1cec39c8b3b15221e34287816301e61f4c13d419d9d922ce41e882f48167357c05941919b7e1412065c70b0195063e3498a5080f718b403d40cb931a37a2052c0450b4a032c05281b8831b2ccc17181651095061652880d481431904050807d05da070c0c1824b0b710606320810308b21bfa0bfcb2f0e4a2cda0becb3702fa124c3928b2e82fb169459b8bcf02fa05fc3928b3682ff2cbc1718083011e022459c875f02fe0f9459d853b075a0c2439c825d038e061439d83ef0dae2cf20bfc5a5035e1ad442f81f5061205ac4f283b082fb1c3459b4177914205da0bcc67b02f105de33d817682f31cdc09f41778e8a04fa0b8c63b0d9204fa0afc6e30c6905260af81490c4104ce0af81330da904fe0af813f0c49028e0518b3281932eec064416f8d762cfa09bc1370b5905b621c82ee805f18540178b40829b19740a640c5861e03120b1c0090cb50006000871081af36ac06b415f82be07520b0cd75166a01cc6d5822a8007000c2e1415f8c3e00041c3415182a22d02038c00100e100c6000803081ab000406a40ff81fe2d02026c00100990106000804082ab05b45a0414f800207ba0a4c00109b504fe000859682670004365412980020e12090c1a91681045600085168223000428540e981d22d02084c22f1681040e000823481fb10645a040178002005a07cc443168103ae000821281cb00041d240d1800209c2067c00105e103060008a62817b00041d540af8e462d02055c9ff1681028600085548117))) (q (q (ReplayFast.packedGroup 6 0x1347458359002e22846f4870500fe2764214807d1166278c3318edd1dca01647ab8f07167e00240948b391b7e36ac20686270e4a335c01a853f0e6604e438582790042191c7638b31026233b40268e8b06b2005c4508de90e0a01fc4ec842900fa22cc08e80710be101663e087310a22052201ccb3d1eda11440028d61034605dc15d88b31cee148c12640218e662cc459f87390e7604a459c8b3b0042026c0e381eb036e1b1c59e4021967e0f7c004853f1eae3c1c0948b390e4a335c01a840d1b7e36ac39981390e1609e431382bf19da2cc409880c700b201fc55783571d8e37a44ec846f00ce005c45084a7102635cc76e8b3b1666357c2ac821114a23b9403e88b3012a00844a98947007102567ab8f07167e00240948b390e4a335c01a840d1b7e36ac29f873302721c2c13c8627057e33b45988131018e016403f8aaf06ae3b1c6f489d908de019c00b88a1094e204c053864108ba20140d18997023a061c17682ff012900e63e0803881631b3c26e40a98c76198c3b5813e813714fc05480b6812b030c387409385d61c0473b407d8af21a1c59c40799b56172c156849a80eb1c04246406d9aea149c5998d61166a35d4113876080d70454763406987320bd2029c9a1028e0b52025c331037101062fd85eb0d35005e1d4894905e9004624c89d30a41001e599816b03e5001659d8b3f0a7e005c26a8007002200ac0028029024d001600280068023001c00b8705024e0012003c6c7107900160018dab19da0b040ba841b053a2cfc59d8de9150e191c00381291d8e005c29f84d51dba1ce436386e508a23c1c18b8a0b00222cec3638a0b002e1e0c59f84d10e0a00140208e771176058c1038708808301042928cd68083000c6d58ced058205d420d829d167e2cec6f48a870c8e001c0948ec7002e1c1422d81910c1235cc29f8dbf08a217d402540119eda00ac0148f5708b6045c0208191079618240c983a90e36228445981a2800f2cfc59d8de90e721b1c3728451000636ac67682c102ea103400b853f02623c1c745894f0ebe1c9473b8cd7037e1eac0568a87135a10140948ec7107a0c5c50583fd1b7e06443a38609095e001c4868011166a01fc55289d9006222cc33a8855048a1e9c01e8f56800f04a4763853f09aa00ac0018dab19da0b040ba853f026206fc3d58a87015a3c1c0c88029166a35cc2ac85f5000d00a635484b7005100f67458a410d0a15e44598643027e1b2401e863a809b000c6d581bf0e1610344c68de880973d5c7838e8b0e8e26b425788a100063b740bb81531eda22cc3218015027610a427780528053042c02e40178e662cc2008cb3f09a2170402f8110801b01f420084d50b91001e3048f571d160e6c001840d1b561d1c2578dbf114229640d188b3006228ca002c2f30cd603ac03c8ec7002e001c00687251cee3a2c0018b350ab2357c102845b1b5635cc11587ab19ae10dc06b89ad0e56191c7838f57167618fc206866b0e6604045988ced0c121d1c09884af114200a4228804b16662cec268863f0a06001403a84ed0dfa2cdc31f8b33051e00441d1404b9b7e2434338861b132a15e452088b304be00e6321801480533c1c73b8e8b135a2cc43358d73166a3dbc026843f0a2a051c027400d800636ac6b9822b1676005c33580070f562cd431f807509da03ac7638f5705e61cac05f873319da034c3238f070ebe3b740148b3b152222ec281849f001900a639281010a2a3dbc30484290dea0352003c73316621c9406381eb0c7e01d430680790002001c2018308800f01142d282e303420f242c385bd00d6075c1168793049e001c42840178e662cfc3358b3105e62ccc39281eb05c618fc03a860d0002135405380cf002e012c0de80c3007215ac04988f5005201a42bf8749016901a6396812305f204bc207405b896e0282008c1c9013601b459a87af0e95001659d85030c7e0a3c0e4801100be2cdc02d8b350136201410b8aa50f5e0a0c0c585f7048a02c42f28377000a22e44e3893d0ffa066a027ce8b0e8e3d5c59d86e3006212bc45988a113c619fc09f86c90a22251c39885eb1482013a02fc02b0e0a016e59b87331661013e342803d807a097a018c579007a175a008cb3700b604a401580110062000c206804f1bd236ac59b872519ae0eec0ba87ab150e02b402989d91b7e1c142d6405b8e662cc2026ce8b0e8e3d5c59d8177031e0132029cf071d8e1824745815311663d5c76e83a911422cec2148ee5009a3dbc228864304ca0052026c6091d16054c4598f571dba0ea44508b3b02ee01c406a8f811f06056c0e485530326265402640319eae3c1c0018dab166e1c9466b83bb02ea37a400880ad1dba04a476387ab150e013c30483a911422ccc0538b2f09aa2cec0158e8b1cee1ccc2bf8a910e72014c59b87331eae3c1c0018dab0e4a335c1dd81751bd200446af80ad1dba04a476387ab150e103402786090752228459d8e8b0d8e3dbc0188ced165e04c466b8dab1b7e1042018c9d914aa10a401880d50dd63bc2029c83d02c61b940e387831ede1ec402986a90c1635cc28a8a55085200c40b480d4809f2cdc3928cd71abe0acc6f480031b56064200acf570c761b240994011966e1c9459782e3005607ac26a863f179e24340088f571e0e000c6d58b370e4a335c1dd81751bd22f3c330865d0056) (ReplayFast.packedGroup 6 0x6473b8025008600045998559001235cc6af8531065236ac1158ced0f562a1c223849b05420bac0258cd702622cfc78380111ae633b40218cd700022ccc6af8559001214c400c8e77004a0ca46d5822b0f562a1c223849b05420bac025800502622cfc783840d006222cc1678dbf001a00242068b3b167e1344228855919da04c400c8e771b563c1c6df82731eae190c00a806b04bd004659e8f6f002222cc1678039081a04a476386fb04be36fc1394011967e134401280191cee01f437d863d017a3b1a006c2730d89001600c8e77004a0ca459f8f07006222cc16781a2800310340048019167e00140c68d610086166459c8ec7004a39dc6d58d7304561eac54382a105d60b8c59b85a5088e0ba478380110002134431f8f57009a010c00480190b323b1c0128e771b5635cc1158ced0f562a1c1cc82a105d6008459c853d05ea3c1c4508011000218fc59f8e8b0e8e335c09882e91676114402086071b7e047403f89d9007a0034330803a801b2cfc268818d0019010659d8451004a006473b80111d161d1c004803519ae33b459f8dab1e0e010401e89d91b7e0b6a026cf6f09aa003418486610282013c2988229013e160c30382910a960cfa000c0191ac2009473b8399166e0a841758000800b013402180090032166476380251cee36ac6b9822b0f562a1c1cc82a105d6008459c853d05ea3c1c37d807d11660b3c0d18b3f09a2010c00480190b323b1c0128e771b5635cc11587ab150e0e6415082eb00422ce429e82f51e0e1bec03e88b3059e2cdc008863f03d63a2c00683cd0cc200147b7803904be01cc520404d801215640218dab1ae600d42cf404b895e0672021c725166d00de6d58dbf081a032a012cde9004a00246d580370e4a2cda01bcb2f19ae04e40c840358c462cba012c733166d007659c808f07ee2cfc0108b390826185422681028033006459c8129167d006638080208003005c7838f571142068c00088b280232cfc02e80251662135459f8b31008a16941bc80111d8e125c431805880232cfc598805d002200844a78119003207ac19a804b027a013200cc641167e00240948b31023212dc7ab8b3700ba00440f883791b5633b4160817501621eac6f48a87063a0084049894f16763c1c02d8043002e22840d188b30002358400c84ed0206034400e8401036a26cc048816f031612c41cf88ca803b00242b780d080332cf459f8b31166e017400880211676006400e88bb006e127c41e402596622cdc0088021129e00241718b3b07ae0f7401284c709da006401a817b0916014a025c00909162cfc08c84b7008a16941bc82e3166e16fc0b7807502821fc4025405d8ae62cd202dcde9001236ac0c8404d89aa12dc06840198e4a2cfc5988011003a00844a78b3b0286002406285a506f22cbc174804505c600d4290849300320f5c246825d01b203b420e84a50e52019c05d826d0d9e247c2da81d113ce03dc48d8a2d123217a40cb875a80332cfc5988011003204641bc845d009a059c02d805c80cf04944d1855f09ae04b2008c0c506f200244ea89cf13a61a7c0a6806f165e0f5c1ed8025054a01141718607019a00441ec808905f20fac0dc401d82fe00844a78b3b02862cfc59880c50b4a0de4174804500ce2f3c00c801d009a0a94145845d00e200844a78b3b02f623e44c589c880e312341d8825d01b203b424988510e5204b42da888d03a2047c3ab8aa512360884516819480cf2cfc598811900ce135425b4067967e0de42648b3f1662046402e404d8012253c598803509160de42d2801d00322f3c171804505d2031459d8a6104da177c0b2839d0532013412e8331083a06e44d08636809b025c033804d0371019e5988379091a0ecc19782f9054500d61bc85a5003a0b8c02282e9018a2cec04880890f321b6412e8267091a0ecc3ee82d5052a254200ec0091676181c148802514c202443cc86d91401006606285a506f2253c0048b3b0032181c1488a6101221e6436c80348033073c11e823907ba007400d801905d2253c59d885b014a2144251817b134212ea02dc11900120b8c02280c50b4a0de425b8083073a178c012869b0ef609a41d8848d05220a2c42880ed0b6a074c1db4059801202642e8404d8c6e26840bd4039953a19fc3a6813e80032cf459f8021001200040108043001236ac6f481910a9a13740268cd6800301f402c80391d1619ac3808aa511aa0ba40158e770c82029c3a38a5107da0fc42fd85eb0bda1174244880505f20c3c0c5889f0996000400981c9062500e602c807d004200246d583df14a237a43928b2f19ae36fc206803913b204dc3998cec807300e41944059801236ac6f481910a9a137466b804d8e3233b2021c39900731c0473b403584ba010a019c4d50d520c2c02d4021966e3d5c59f853f1dba2cec0048dab1e0e36fc20681290c4e2ce476387250e66335c5988ced006a04e4098870b04f20084745804d0c8e0d646f48017114200e47ab8f07167e00240948b391b7e36ac20686270e4a335c01a853f0e6604e438582790042191c7638b31026233b40268e8b06b2005c4508b3b1bd23b74382807f13b210a403e88b300b23dbc22880050c8600cc0b8405996763d5c7838b3f001204a459c8dbf1b561034313872519ae00d429f873302721c2c13c80210c8e3b1c598813119da)) (q (ReplayFast.packedGroup 6 0xd5c003800d0cd600246b980031b5610346df872519ae1ccc6768b3102622ce403f80070a36032c115829d0e1609e439582bf06ae3b247838f5716762cd4007866b1676000459c87331662151c02484e30076125c002815907de097402640058e4a00243998739018e2cd437b866b00022cec59886491672151c24b8047167e16fc0478005094e021c1c0881300c2002c0dc84d300aa009a007c609033a2284214807d116602a402b810d1666357c2ac86031bd100362378b3d020a011c0ce805e800f27646f44005800619ac00280171672002459a8ec91ae636ac115872b11b22cec00f801b128e079c7ab87250e6600b47838cd7166233b401a851b0262133c2998279057e36fc01b8357021a2ccc6af80510c362cf47b7846f00920172002cb3b0002001459c80430082004441e40058cd62cec00080590c9e007c00d80230e661cec39c8b31004a138c00940018cd61cec00e8b3b00320094002840d001235cc6d5822b053a36fc0008b331abe081422d870b04f22cd42ac8733166204c4676800f001a39dc223815d057e0d5c11d80071eae27843928f0719ae37a40178273042201e4342804b00fa228445980a900ae3b1c76486a109dd003639d866b16760074015835f115e00640128007004200e47b78031082e00140008009166a2ccc2ac8733166204c42068ced001e35cc0ae8dab04560a746df8d5f040a116c3858279057e148c00a86f1079a192400683d112fa15fc07d8f071d92335c30d85471d1600a2006cb3b15222ce400689cf0332038c01981ba80732cec027873b003900c6003883d1676013c59e40018e6600c459d8001000e299a018cb3916621c942cc40018e4a2cf45988b3b0b322ce4018873b000100c6598866b0c9224340538b3b0b322ce40068017167e07ac02282e3000e0064063883d116205144bc82ff087627842bf874901b60d02017cb330ab236ac6f480b30b3d00a676e83570d5a0e6c52a805a802b1cec029801c801300243998b30801300243828b3c801319ac0048b39092e023c59f86a90616029c1438b3b002a00a419381470a0e06e4031833d030600e2014c66b00122ce4047844a801300240038705167a20f43638b3a8013002439987051661002659e8b3b007a2ce4014802f026a19ac59e8b3b007a2ce40048031011e112c0dc40298cd600240188b3d167600f459c808f00ca00a4225808c80cb19ac59e8b3b007a2ce424b808f0ec60cdc00a8b3f0da21ccc59886a9130a018a018c0310e662cc202fc56702a900c618580a706550026032805f167e17040c48b3b006219ac32480df0012135c24b80431671019659e80311675017e335801712d20192018c66b007a005402f40098cd6037c2ea84d7008600242768031085a03d406e852e80cb00a400b81c080c719ac0d983f50ea10006000815080bf000407f405d8002057a02dc0010b9d0166000855c80a700040904051800203a2027c0010211013600080fc8093000407c404780020d3a021c00101dd01060008156807f00041a1403d800207f201dc00103f100e600080b8806700040574031800202aa016c001011500ae0008084805300042564025800203ca010c00105f90076000812a8033000403240178002014200ac001009100460008046801b000445e40098002156a003c001007d00162e6800180022ce40948b3e800300246d5800102c235d40028ceb0a4e1eac006853f1bd22a1c0568b3f02523b1c00880070e020ba473b8e8b0a7a3d5c59a8f0703221d1c03486091142068c459807d14a217ec2f582f708ba181c0c04011967e000459a84d10b82004459f800d0002017c59a401181ce0c440e580ce800b003429f8b3f00022cd4354801109a20012008c00d0a7e2cfc0008b3500560052006cb3700021b3c59a4007966e000459a8b3f0d9e001c05187050e662cc2003c001166e2cd43678de9000205846ba80091b5600440038e770032003400b853e803333ac29387ab015a2a1c0c88b3b167a11447b68b3f1eae3c1c0bb81291d8d00560538032800f001c0088b3d001a14fc00a8b31002f2cfc00080291669005659d8a9111762cdc4fd821d0e5e041c24f84ed010100460068b3f00022cd4268863d00ee1004157833a800f003459f8001166a2ccc0b68b3f00022cd459981af0a7e0b8c00680070a7e003400a8010800f2cc41748223000e063402285a501921aa421381ed096e0bb40b9859100ee06e410081ff013a01ea00acb3f00022cd459981af0b4a0324354802c802337a46758011001236ac00081610f562a1c7458ceb00da0e6c6ba8d61047627bc59e80ad166a2ccc1138edd167e3d5c7838e7711d6148c111831f0aae19b445081a311661c6c2cf86e2802300246d5800102c21eac543806d16762cf42288f6d015a2cfc7ab8f0702ee04a4763400d801a37a40048dab0002058429f84d50f562a1c0568b3b166e2cfc20180e5167a11445988f6d038a3b747ab8f07002204a459f40119d8e004400480011aea14fc26a8ceb0a4e37a46d58190802318240bb80171cee22844e788eb01c61cbc0d186d711660f2c32b400d880600340318001166a2cfc29f86410dfe03041c8400d880614fc04184e080032cdc00087331661000659f800102fe1aa426a8b37096e1b3c002c30b014e017c05040018a7e2cdc3998de9003a) (ReplayFast.packedGroup 1 0x2cdc39d866b001235cc0018dab04560a746df840d0e56000459d87250e661ce47838cd7166233b401f80250a3604c40658b391d921c2c03f8279057e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400080080000040000008000000000000100480200004a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400080080000040000008000000000000100480200004a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080080000040000008000000000000100480200004a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 58, 77, 87, 90, 100, 155, 182, 207, 219, 234, 250] 0x4000400080080000040000008000000000000100480200004a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
