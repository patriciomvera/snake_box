import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a25442815) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x6a0940a805)) (.fork (leaf 0x1d22c454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1422744c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394648a9)) (.fork (leaf 0x14e25c47887) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2023e4708d9)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xa213424845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f4788c1)) (.fork (leaf 0x15229442825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fa3b46686d)) (.fork (leaf 0x15a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb956b2d4)) (.fork (leaf 0x16e2cc53837) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11a884)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d2344648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1de39c718c7)) (.fork (leaf 0x14624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15229444885)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23846c8d7)) (.fork (leaf 0x106a0b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x73)) (.fork (leaf 0x1ce2a453887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbe57523a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x105147) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc28831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1c230450891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1111e9)) (.fork (leaf 0x1922a444885) (leaf 0x132834))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb0559232)) (.fork (leaf 0x10d1b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1c43686b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (.fork (leaf 0x1ee2dc53837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 0 1 (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xf21c434849) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422644a819) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1131ab) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c234464891)) (.fork (leaf 0xfa1e43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a24446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb6d662ca)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1c236450899)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16a2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5d83f)) (.fork (leaf 0xea1b432863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e1f5)) (.fork (leaf 0x13225c49817) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc36831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c22844e821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23a4648a9)) (.fork (leaf 0x15224444885) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x16e2cc49833) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d2394718a5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf21a42c849)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10613f) (leaf 0x42004)) (.fork (leaf 0x1ca2b452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1622844888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11c888)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c44819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x820f41081d)) (.fork (leaf 0x1d62b45582b) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2384688cf)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4d622c2)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18a25446885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a31446885)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc76871)) (.fork (leaf 0x13a25449885) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc057923a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322540c815)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19231c43847)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11519b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca38c32863)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x19a32462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d46c879)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1121d1)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15a2a452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb7d68236)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14e23c44887) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762d459893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23846c859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3205404805)) (.fork (leaf 0x1d22a453829) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225442815) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10615f) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb21240c809)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a2334658c5)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c23045089d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444887) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023e4788e9)) (.fork (leaf 0x16e2cc51893) (leaf 0x179eec2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x19231c24847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1b634c49853)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1422444788d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xba56d2d8)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21a433849) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb4561234)) (.fork (leaf 0x1ea2d452835) (leaf 0x1847012aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1d2364688c9)) (.fork (leaf 0x10a16d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11a22442805) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13a25446885)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc3a869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7c078)) (.fork (leaf 0x1ce2a453827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x13225449885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10915d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc958b240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e25c49817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xb214424847) (leaf 0x3205c0a813)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b434831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15226448889) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb155b2b4)) (.fork (leaf 0x1161b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43584d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23643c859)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x129822))) (.fork (.fork (leaf 0x820f418821) (leaf 0x60040)) (.fork (leaf 0x15229c51827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbc5712e0)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21e438869) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13225444819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e234464851)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215424819) (leaf 0x11b886)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105209411822042882) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1c236464859)) (.fork (leaf 0x1f21e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1201c02803)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16a2644a885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc257d23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda19431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c230450899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a454869)) (.fork (leaf 0x19226444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x119802)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19e32463847)) (.fork (leaf 0xf61ac3182b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1b62744d81b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394718c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe21b42884d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a22c44888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbb56f238)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1822c450841)) (.fork (leaf 0xe21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1422644a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfa1741e81d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15229451885) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xb5d642c6)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e2304588a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1f21e43b859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16a25449885) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e21c434831) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb355f2bc)) (.fork (leaf 0x16a2cc4a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d2344648c7)) (.fork (leaf 0x1da1f43886d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1422744d88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c718a7)) (.fork (leaf 0x14621441803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b435863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e46c879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x820fc1e83b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2344280d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb85692d0)) (.fork (leaf 0x16e2cc53897) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x19a32c4584b)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c43883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x16a2cc51893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11221404805)) (.fork (leaf 0x15229444829) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744a885) (leaf 0x1378be))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e21c07807)) (.fork (leaf 0x1d22c454829) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1131cb)) (.fork (leaf 0x1de1fc37867) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c22844e891) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15222443885) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1762dc59833) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae34c49853)) (.fork (leaf 0xea1942a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f4708c1)) (.fork (leaf 0x16a2b452885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21c434867) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c4a819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14226410819)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623c4688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb3d60234)) (.fork (leaf 0x16a2944a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1a232462889)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10ea1b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23444885) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x19231444885)) (.fork (leaf 0x1622b454891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1c23646b899)) (.fork (leaf 0x10c177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3)) (.fork (leaf 0x15229c43827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbed7623a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16e25c49887) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423845) (leaf 0x19e23c2780f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c230450821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15222442809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1141b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ae32463847)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x17626c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x17e2bc5588f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x5d03a)) (.fork (leaf 0x15229c51887) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a625449883) (leaf 0x13583a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbc571238)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21c434829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1b22644a889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x202384688a1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe21a418829)) (.fork (leaf 0x1622b45588d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1c234464851)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x202384608a1)) (.fork (leaf 0x16e2d459893) (leaf 0x1736df5bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43a859) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622a453829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1141f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xba1340e80d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e21c43786d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1c22844c891) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23a464869)) (.fork (leaf 0x15226444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1762cc51893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x19a32c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4c018)) (.fork (leaf 0x15a29442825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a22844888f) (leaf 0x110619268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbad6e238)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1b22644b819) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac5182b) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c2344668c9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a23445885) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb55632c4)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a2544681d) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3105209411822042804) (leaf 0x130830))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d232454889)) (.fork (leaf 0x1822c456831) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc34859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc74871)) (.fork (leaf 0x16a2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c43817) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19216424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d459895) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c718c7)) (.fork (leaf 0x14622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ce38c33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x64048)) (.fork (leaf 0x16e2a453887) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a424829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e474879)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16a2a452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb8569236)) (.fork (leaf 0x17e2dc59837) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c23045089f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762d459833) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1c23644c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x9211404805)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815f) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xd219431825) (leaf 0xc6585308))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc36851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1922a444887) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16e2cc51833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21a428849)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x108175) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023e4708c1)) (.fork (leaf 0x16a2b452825) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a22444788d) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11c808)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x112a23)) (.fork (leaf 0x1422644b819) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4582b) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb45612c0)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744a81d) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a25444885) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x15a29446885)) (.fork (leaf 0x1622b454831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc3a859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7f07e)) (.fork (leaf 0x16e29c51827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbfd7823a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3045f83f)) (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a624c29813)) (.fork (leaf 0x15e2b45582b) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b428831) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1c436865) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x43)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a626c4b893) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a424829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d474879)) (.fork (leaf 0x1b22844c889) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a27446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7567236)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x12e23c44887) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23846c899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x10a20c02803)) (.fork (leaf 0x15229c44829) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e2644b817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x13e23c0f80f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15369f53c))))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1a23344684d)) (.fork (leaf 0x1e21c437869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1822844c821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x13222442809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x119882)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x5a034)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625c4a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbbd70238)) (.fork (leaf 0x1ee2dc53897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0xd219424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22844c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb65652c8)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x188709610)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d88f) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422744c895)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d434859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x13a2644a885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b895) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13225c0c817)) (.fork (leaf 0x1762b45588b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a804)) (.fork (leaf 0x1ea2d459835) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1a232463889)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621c41803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf21d434865)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c23646b8c9)) (.fork (leaf 0x105177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x70060)) (.fork (leaf 0x16e2a453827) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11d88a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1d42a835) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1b632c4584b)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x9a11406805)) (.fork (leaf 0x1d22a452829) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc458123c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c10ac2191815003e09d800e841704ec105c21517f104ee09d820b83622f9209dc20b0277086c09dc20702772f3c09dcbd102772f1c09dcbc902772ee409dcba502772e7c09dcafd1741003e007813b842a04ee10c813b802a04ee10b813b842604ee649813b81e604ee639813b992204ee63e813b98f604ee5fc813b981604ee60d813b985604ee620813b98b604ee61d813b987a04ee618813b986604ee614813b983204ee604813b97ee04ee5f7813b97e204ee09d821d8cc22b32079c01501e7082c079c1b101e70854079c21901e7084c079c21701e700a4079c0f3043b082410ecc3f043b2f3c10ecc59043b2f9410ecc75043b2fe410ecc55043b302c10ecc3b043b306c6154015802a087610b8c2c802b005410ec2131839005610c8015802a303210cc215043308645fe4215842a08760d88be6842b082c10ac21517a9082e10d820b84162eea10dcbb3043706bc5da420998c608261048c60801f003c10dc2170437084c10dc0150437086410dc1b10437085410dcc77043731e410dcc610437318c10dc0290437316410dc0f3043730fc10dcc2d0437307410dcc0d04372ff410dcbe704372f4c104cbc704132c1c5e440f398c603ce63080f3986203ce58c8c328053318c014cc610053311c014cb1f1891003e014800f8432003e00a800f842e003e109800f8362003e105800f98ba003e62f800f988e003e624800f8412003e5f3800f97fa003e606800f983a003e616800f987e003e620800f9862003e619800f9856003e60d800f9816003e5fc800f97ca003e00780f3977603ce5e780f3978e03ce5e480f381e6086e3108aca801f2ecc007c00f1769082610a8209841608265e9820997aa08265e48209977608260538bb480530824014c2170053084c014c01500530864014c1b100530854014c20b0053081c014cc4300533114014cc31005330b4014cc1d00533034014cbfb00532ff4014cbef00532f9c014cbd300532f54014cbc700532ef4014c02904372e7c5d242198362086610c8be883632f740d8c1b117bd082610b8209841230ba10bcc21042f000c6114209842608261048c1e84273044109c1b51825082600a82098412303a00ac21d002b086400acbff002b300400acbef002b2fa400acbdd002b00545ef42098412084e10e8c028413084c104c20917d9084e10b821384262f6a10bc21b042f085c5e2421b843e086e10d8bb0843f3f3c10fcfcd17390876104821d84322faa104c213041308245ec4213842e084e1098bc2842f086c10bc217175d086e7e6821b9f962e6a10cc209043308545eb4209842608261048bc08427085c109c2131759085e7e582179f922e6210ac209042b082c5df4209842608261048baa84273f24109cfc7172d082e104820b840e2ea2104cfc704133f145ca42079f8a081e7e18b9283ff07fc7bf42019efa07fe5708f788017002c71841e7801638ba0f2c00b1c59078e0058e2a83c3002c71441df9c4e002e56b8e2480130024005cb5d0015077600481dd96b6002a003c009000f2d640054005800a001e5a9800683b700140edcb51000d075e00281d7969e001a0eac00903ab2cbc0054003800a000e58b800680030004001cb130005074e00081d39622000a0dbc001036f2c3c00141b5800206d65868002836300040d8cb09000506be00081af9606000a0d5cae303572b6457941a995c206a656b8af0834b2b640d2cae315dd067e56b819f95c22bb20cec9a30015065e4d0800a832b267400541939332002a0bfc995001505f64b4800a82f7259c005417992ca002a0bbc963001505d64b0800a82e7257c005417192ba002a0b7c9590015059e4a9800a82c72544005415f928a002a0aec00b02bb24fc004415b8016056e49e800882af002c0abc93b001105560058155926e00220a9c905000d05464818006829f236c003414d91b2001a0a4c8d7000d051e46a8006828b233400341439192001a0a0c8c7000d04fe003813f918a001209ec007027b230c0024139800e04e64608004825f001c097c8bf000904b6003812d917a0012093c007024f22ec00241259142000a090c89d0005047644d800282371d6400141178eaa000a08ac7530005044e352800a821f1a7c00541058d3a002a081c69b0015040634a800a81f719cc00140eb8bbe001a071c5db000d03862eb800681bb175400340cf8ba6001a065c5d1000d02e62e78006816b172c00140b38afa000a055c57b000502a62bc8002814f15dc00140a5889a0022051c44b001102862238008813f1114004409d887e002204dc4210011026620d8008812b105c0044093881e0022048c0090123100c005408f8012023e200800a811b0024046c3ff001502161e9800481030f44002407f879a001203ec3cb000901ee1e4800480f30f1400240778786001203ac3c1000901ce1d4800480e30e8c002406f873e0012036c39d000901ae1cd800480ab0e640024053871a0012027c38b000901261c48004808f0014023c387000d01160028045870a001a021c00500870e0c0034041800a01061c08006807f001401fc37f000d00f6002803d86fa001a01dc1e7000100e60bd8008806b05bc004403181520012016c0a3000900ae0508004804f027c0024025813a0012011c07b000100560388000802701ac000400f808e0002006c03b0001) (q (ReplayFast.packedGroup 6 0x294c1d7c51715cd0d4e1a98adc8757291c57243a985920ea626a8ae486e32b741b8c37107532b7c1d4c8af07532b6c1d4c2eb07530d441d4c07706ad0dc645a837186e22b6a1d3ca3f15c90e9656583a582120e9657c810c84c3098456843a389fa0e8e5af84f8874313e4572439f95ce0e7e55a839f94220e7e4078aa2873b0bac1a8439b95ce0e6e157839b899a0a821ccc8e90733237c0d24395820e2b2a1c9c2af07270a941c9c2b107272b9c1c9cad307272944551431f863e2b6a12fc25f15a10e464ed839193c206aa1c7c63f071f191c57542df8da20b7a1c6c5ad071b16cc575438b8b7e0e264df8740870f22bc1c3c8b309410e164e78385939206aa1c1c36f09410e065688381858a09720c6c341094d060e0c1818d831a0d021bfc8ff06fb0ef456d437b894a0dee192837b83ea1c1212ec25d15a10de636b83798eba1c32019cac900672bfc019c03315910d8e1b18ede86db0d8c76e436186c23cfa1b4c3631dc10d9e1b18ee286cb0d847a043639db20d8e0ed8eda86c33ce41b0c1dd1e750d7e568835f855e0972181c72106050d2e568834b855e0d2a189c3131ded0d761898ef486b30c4c77c434f86263bea1a6cf61069b11ec7b1434b899a09721a4c689069319fc0884347800e10521a0c46f0683119c0d4433f900e20ca19bc7f915a509961328ad086631d04198c74b0663064c181432d95ce0cb62a6832d813e0cb623781a88267192c099c13315a50ca633f8acc864f28fc193ca41064f27bc193c17303550c96254832596661292191c68515a90c861928ada863b1d0418ec74b063b064c18ec9bd03550c661da8319875a067a18bc80110650c5636f8315834e2b42189cef106270014779431189762b3a04fc54d013f027c2a8430f948a2b92185c9bf14ed0c2648c81a4822f2b9c08bcaa3022f2a8408bc11706130494575430595422b9a181c71903550c062dc889080b7016c180c59315910bfe4e082ff88be2b72177c16905df1a0456642e5894e0b965a684a2817302e40d242e382920692170c90f03490b7e36e81aa85b725cc16dc97f03550b6615282d9857e08fa168c2dd16790b2e4598ade8593286c164ca1305932b44164c4db15cd0b1e21982c7886a0b1e2cc870485832b2c160c057057b030408342bb8d6e0aee35481aa857323e415cc8f7057323c415cc1070573019456d42ad8aa62b9a153c1dd03510a862a88ae68487090c56a429b9f823f42000c0011d650a5e0008eb0852b0004757429180023ab2147c0011d5503ce0798d68851b03cc6b3428b81e63592144c0f31ac50a1e0798d60850b03cc6af400f801e33e2078c0f119c10a0e0788cde850303c466e427f81e2336a13ec0f119b1086610c8cba84f7086465c4279843232da13bc219196909d610c8cb2802b00546544273802a329a066c0cd191509c60668c88827704ec629426f82763142062c0c5186d09b60628c34842f085c613426b842e3092109c213182d09a61098c14826f04dc6034135826a2fd2131c13517e506c60d88be284b706c45f0421b84362ee212cc21b176d081e1038ba684af081c5d242559f862e42129cae3140d093656c888084932b8c3c742438d1e090e0b28aca847f20cc56a423d8f82098a01bc037159108ee1318ad0847322bc56f42378d9e08de36c81aa84672b5414e4231959608c60728231817608c61d8810c845f2b4c117c649045f29643fa422d937608b621a822d8e1608ae36a822b8dca06aa114c2eb063d089e5288a7a842b11b410ac47503510006753800180023aa2079cd5b01e7074c6ae4015819a00566478015802a03ca105c0e7041703a4105cad10417067c105c61d0417075c0d240cd82760336066820a802b033400ac01518b504ee062813b827630e2066c13b019b085461e40c59862031661980bf817e031656680c58be6031630080c5959603160628ac8817f033405fc0bf044f2b24113c5f91595082e62b820b98de082e638820b8052314209dc13b0417085c614413b8276082e1098c18827704dc09dc20b181104de09a813782762fda09acbef026b2fc4045c08b026b1704566408b811604d62de8ac8801f03c4007c00f19c503c666a80f183aa335a007c00f01e30054078c21501e33344078ccbf01e3088c078c13501e331cc078cc5901e3316c078cc4701e33124078cc3b01e330c4078cc3301e303c409bc61f159504d610c8135801e04d609d8135841604d61098135842a04d610b813599a204d6111813599a604d665d8135843e04d66538135991a04d609b813597ee04d66048135826a089e60c8227985230f2111ccbf04473184111cb2318c5087e65f821f992a087e5958c96826b04ec09ac20b026b084c09ac217026b32fc09acc8d026b323c09acc7b026b31f409acc6f026b315c09ac137026b2fdc09acc09026b306409acc29026b30e409acc31026b30cc09ac135043f196c566413798fa04de63d8137997e04de5f7813797e204de09b821f8cba2b32007c219001f003c65e4219995e08660db8cb0801f003c10cc2150433005410cccab043332b410ccc950433325c10cc219043f30ec10fcc5b043f03cc10fcc8d043b31ec10ecb2718f903ce0798c728433325c10ccc95043330c410ccb1d1865005610a8015802a310210ac2150433085c6154215842a08661098c1a842b) (ReplayFast.packedGroup 6 0xd5e1ab8adc8a9713dc572453b95362b9a29cc7d715a114de5208ae48a6b292457245338ff62b4a298c7d515a114be3ef8ad08a5b1f74568452b8fb22b42294c66d1599149e49a8ade8a4b0014486452383aa1a9a105c0d9041514860ee896a8a3b076c46e41b790d62b6a0acc1b702b1146e2a78ae68a331554573451790de2b6a11ac00712a904360868aca836b08d45674097836a025a16ec2dd15a914062808ae489ff13fc572451594862b92084c1091595042e0858aca82230444565414b82962b321aac35515b90e5e0eb839686b70d6c56e402f805e2b22288c86d15b5143e4348ada8753219c56d4195832a0ea2286c1fd0a1b1e0c568450b95a6142e081850b820a1fea033c0670a17163c565450991222b72282cacb0a0b0304083c059020d13f645789ec89f7260427dc975035513e656584f980b613e62c884f9815e2b2227ac0d709eb03940cf44ef83ae233a114cadb04530ee4114c36f04530164114407b854a01ee157807b95a601ee5288ae680eb01d403dc07b0795139e57284e795ce139e26684e7855a139e24684fe89cb0a94272c2af09cb2b4c272c22715cd138e57284e3899a11021d4c17708390b2616483a889c305b4270c6811595137e4fa84df957629da0f4c1d303d10d4604583518b760d42103c207179910462088d6e89bb10446b844db882235ca26bcdc51b9113566e28dca899f37146e344c79bda37c2262cded1be513066f68dee85570aac70044bf8556380a25ec2ab1bfd103e2078ed2896b103c76844b39dfa3c02257cefd1dfd10362068f348817102c7a4440988123d4a188c3111f0d0fde1fb8f9087f70fec7d344ad882235d224bc4111aed12566e28dcc890b37146e744839b8a3742240cded1be911fe6f68df688fb37b46fc447585563812239c2ab1c0d11c62078ed488db103c76b446b9dfa3c0a234cefd1e0911962068f3688c7102c7a5446188123d5222fc4111af111761558e0888af0fec7d44015802a33d222ac3111f1111461fb8f92801f003c688444f8ed2113e3b584a0889b1ca4226c71d0355112e0c0844b831206a201dc4a10077129c01dc36b007700ec574444995961126039844980da0432164c4cf05930b2457244478902111e24181a8888b2104222c9b112a9110e032844380ce219a220c4fd15c910fe47a8ade887b1c1c21ec1010e0910e627b8ae4886b05dc0d54425818e067a210c98508432634250441f8e0a107e387841f92e6107608181aa883728d438244198c920cda20bc1950355105606e833688271ad4209c5b70e810cce05d81068657190c195c649034909ce40c8ad084af15bc56442238562088e4128ad084370cac10dc33315d1086603c8219810a052a104c075041301fc0a5416982d208263448acc83631c643a441358cfe2b2a095c12b033d03de16f87dc81e30824635400f801e005607880158432005609d8015818a005610b80158426005609b8015826a00560d88015840e00565e68015979200565e38015802a03de2cd8aca802b086400ac13b002b031400ac217002b084c00ac137002b04d400ac1b1002b081c00acbcd002b2f1c00ac01501ef333407bccbf01ef09bc07bc0f7188d086610c821b819a086e00a821b999a086e1118c6a8433005410ccccf043309ec10ccccd0433087c651420984120866014821984de31b2104c2090433081c10ccbcd043306c410cc135043304dc10cc2130433085c10cc0c5043300a462642078436081e103821984aa08665c78219971a086612b8219973e086657b8ba0802b086400ac01504e709c4139cc7d04e731ec139c27308273254209cb27192d10466b684118ece35aa155c41105572b4c155c41305572b54155cdfd05570aac6fd44118822105657384159bfa10564108dfa882737f4209c2bf1bf510466fe8411856e37ea207cecd081f075c767440d9e5e10360038f3088173d14205c3e51e8510267a6840980123d3a1fdcfa107f73e8c1fdc3fb080f296c56943fb9f460fee1d78fa086233e04188c3fb06232b94188c3111f050fee7c083fb93ea3e0a1fbcf8b07ef3e341fbc3f707530ea457343f787ee0fee1fd8ae4879f26241e7440586820ab2201ce33080720ec71a44019c8a1006723840190b210064268aea87ff036c1ffc0df15d10ff600281a487f73e2c1fdc4cf1f190fe67db8fb887ef3e2c1fbc2c91f190f8e56583e381760f8a1facc4707eb183c62443ed81a20e5a1f3ccfb07cf1b7c67e43e5886a0f9621c83e595ca0f964c58ada87c701941ca43e18ad62b221efcae707bf0ea41ec43db836204d21eccaa315cd0f5671983d5908a38d21e9c60707a718340d243d1954a2b9a1e3ca9f15cd0afe15f83c6879f1ad41e7c5910e090f3625d83cd896229f21e5cadd07970d541e5caff06b5030e56580c381860f2e0728108874b16641d2c9890e090b1e21882c7858e2b6a0d0c1a1074b06640d440c39596030e1d280c3872a030e58a80c287932b741e4c48907930d041e4c09306a10b1626684f8857f0afc162c80915a50ade15b82c5858a0f2656a83c790222b42057cacb015f035c057c0af02210f1648083c591fa13e2098c131078b04cc0cf43c395920f0e2b983c396c615b21d4c3a90787288c56843c183720f060e08414877f0d4456e41ad835a06a21dec3b7033d030e061819e875f))) (q (q (ReplayFast.packedGroup 6 0xe761ce8adc85c70384171458d85be1c1a2c0c6fd0b03160415d4589935a162639087448b0b0cc45694583946e0ea22c0c1790a1d15fe211857f885206a22becf630afb0e447b043898b760e222bdc3a70af705bc187407380e609922bccf630af327547b0457785e20d1a2bac33f15a515ce39081aa8ae339642b8ce550ae3159c2b8ce710ae339b42b8ce890ae33a142b8c4af013312b404ccebf01333af404cc56901330aac04ccf210979019e04c81a880bf017c033c067159112561dd849591f22b921bbc37715b50a3e1478eb888bf399474144559cca39f2228ce391c9509f671c8e5083c709f40f141df84fa077a13ac27503bd0f6e1ed845e888b365c22f426d9b2e09b212dc25b1b01096612c8d8084ff09fc69844119a2e34c2204cd171a6d101e6758d00842f33ac68342138426085a09bc495026f04dc0f0c1e104fb09f41fbc45507b711441edc41104b7096c1edc40904ff101c103c3f7040f0f6c103c20704fd09de4bc8444840f04ec13b40c5840e0312137c20704dd033610380cc8adb081c2b64495840e125209bc207026d078610381e084fb081c13e4455840e1152228c20708a11046103841084b7081c12d4409840e1022203c207080d0fde10383f687b7081c1ed427f840e09fa13bc20704ed0d8e103836286cb081c1b2413b840e04ea2b7c9e7110503c65318790819b03c4066456d81e23212137c26f0ad90d8e1b18c8086cb0d9464040c5818a32022b6c0c5190d04ee062813a88af115c7d844c189823ec20ffcf6b03fd15ae7b481fe897f3dac25f44cf9ed212fa1aec35d1ebd12f625e8f5e869f0d3c26744b5896a133a2b4c34f1e290006747800089673a3c25945679d1a12ca2b2ce5d1ce9158e72d8e74890b397473b400b8016390a236c4851c850a2e236828a88d711ac145447d88da11f22afc46b08f9156e6c78da689bb36346d344db9b1e36a2207cd8d1b5103ce6a080f286d33504207400f801e34a213dc00f1a4d09c6138827a819b03341b4436386c6319a062c0c518cd0d96062836489af3ed47dc4255973e095226acba104a90c465cf8310898b2e84188435986b23d72189c3130989133e1898f1685570c4c788428d85560a32263c2ab1e1913161558f12851b0a3478740c5818a3132078c0c501e10d8e062836288af3e7c22b44c19f3a115a1fdcf9b07f507fe7bb81fe897f3dd40ff42019ee208021aecf2706b912f6792835c869f3b0c1a744b59d820d3a000cea5000112ce7518000852f3a8414b44af9d3e0a5a14ace9d052912b674d829485233a6414844979d2e0a42147ce95051d125624a8e4c826f04dc71d4495826e38da005ce2300151216710800a83cf387c0f344839c3a079a0f2ce1b03c9120670c81e483c7385c0f1447f9c2a078a0f0c47f03c1077e70881e0826f04dc0ef447f826e384a145cdeb051511f66f4828a8513379c14444759bca0a22143cde3050d11ce6f08286850b377c14244719bba0a1213ec47104f909d66ec827c826f04dc13a4471826e376a236cdc3090511ae6e0848288d336fc24244659b7a1212231cdbb092911866dc849488bf36dc26a445d9b6a135222ac45509ad09b66d884d6826f04dc13644559b6604de09b8d9488a3366409bc1371afd104609b8d8281e7355c079440f9ab203ca135cd5504d510366a9826a84d33544134440b9a9e09a2131cd4b04c5096e205825a84b3351c12d4137826e0962205cd49026f04dc69744099a6604de09b8d14880f346409bc13719fd0fde6818137826e33a21edc13719d90a0e665828286db33241414281998e0a0213fc36d04fd085e661827e826f04dc10b436d826e331213dcca504f50da6651827a84f3328413c4367993e09e213bc36704ed084e64d8276826f084c09b4367993a084e1098c7e8277084c64140f1827603c2137c26f01e1084e1098c6486cb31a4109c21318950d8e1098c4e840f081c1ed429b9f7a0a6a1b0cfbf053509565c6825486232e3c12a41ff83fe1142100c20107ed07fe0ff845484030804188435d86ba11821acc35908110d761ae846286b30d64205435d86ba0d921acc35906c10d76796846486b33cac206434f869e11a2189c31308d50aae15584b2851b0a34257434f86ce0d3a189c36306b10aae1558312851b0a341ae436786ce3bba1b1c3631dd90aae1558eea851b0a347744367881e0d9a1b1c40706d10aae1558362851b0a341b6440f9d9611b2203cec908e10aae763840e851b3b1425a41df9c1e077a145c47d08b90a2623f8472850f120423a4285898a12fa13ec4c7055509d625e82759bae1302136cdaf099d03ce079845e84d70a3424b4269851612b2131c28909b5096e14384dc84b3104412ccd450509085e660827c826f326413a40c5826e0312109c21304d904de09b8216842709641354137826e084a12cc26904b3301412cc26304b32f2c12d425584b2095612a8ba2875f0ebc2034559887e2b6a2aac5990aab167c2aac0bf072913e67dd84f99f7a0a6a116c9ab04590f2624883c8864f0c9c57244458d92111227bc59909f10fb60eb83ec8783001c1e04317862e2b521d1c68d15a9086627b8ae48413082456641af84322b3201bc3a315c900ce0198036813f027c573404b835e012a2a6c54d15cd154e3fe8ad283a7074c3ad45518fea2b4a2a7c7f715a5) (ReplayFast.packedGroup 6 0x187e30f854a805b0e54016c111005b01bc016c02d033d1af6081874a880b1014573442f831210be21785a68d77104412c46b38b321ace56d86b38b161ace56486b381921abe2cd86af8b161abe56486ad85d600ba355c22b0e19174e56585d38ba6170a353c68d15bd171656885c58446171629785c58a7217163bf85c594221712352c1d50bcd194663e86518ca231ea351c54f0d4703ac29946a195ca1a8656586a188921a861d883a086ff0dfc1ca469f93761a7e198869f8d62179a34ec36f0d3b2b6c34ec6250d3b25d415d462d937618b64d5862d8c5a1a76111869d935610d2111c2b704451a6e16f869b8efe14b234ccacb0d33170c34cc1110d332b6c34cc05b0d3322bc1d44697830a1a560fc81b48d271d0c349cb750e891a2e572868b942e14da344c7490d131d14344c6b90d13022c017468195be1a0645386819236149a33cc7350cf30c0c33cc71f0cf31c5433cc70b0cf31b8457546258c4a1c3233acae70ceb133433ac1f9080919ce1d8810a846f26ec11bc9ab046f08dc339c38d0ce71b4c339c6e10bcd19c61568671891a0e822e8cad10ba30fbc2e8c3eb0ba119be516852c870710c41c1466d86560cda335cf630cd70e447b045699cb215a673885699d1215a62578569896615a675f85698ad219ae2b8866b897a19ae71e866b9e4219ae23f866b855619ae238866b9d7a19ae22e866b895a19ae6cd866b9d0a19ae6c2866b9cda19ae131866b9ca619ae69a866b9c8e19ae722866b90ae113206ac33501ab18d406ac0d5033d10d603d8435854a10d2334ceb70cd30b2c75a422995b608a6218822887230e4410a46678cee2b7a331ce470cc72d1472246619c66198617e8e348cbf0cac294465b84da09d22d8cacb0b63016c2d8c5910b6316c41ca464d9af619362868d7c826715b4099cc7d026731ec099c64d0265192e63e864b8c9631ea2dcc4710b7334d42dcc5b908b9196667e86598c0a33ea0fecd7b03fb07f46be45b98b72366a32bc91b07a1191678386459e12142e1f7850b87d6067a21ac4350a17142c322c3930c8b05ec0d54641988e19060738c488267318c099c26f026704cc62345d79cf6175e5a58e788267318c099cacb026709bc099c56d02673124099cc7b026704cc10545bb95ba16ee2dd85d68c7b38cc31ec8431c6918d673d86359cf218d619d8635865e2ba230bcacb0c2f019430b4173878e05ce0b983048c6725bc319c97b035518c667e8631845633ea317c2af15a10c1e7238307860e3912316c2df15a118ae2828ada8c4b2dac38746238a1606aa2d1ce4f1cd1082e30a820a8abb12e42d14311862215762ae82548c4320d428446198c322b2a30fc3b915b518662c8861980b6186656d861787720e521eec3d707bb0f740cf42b180f60ac615885c8886b142c21a46139cf6184e19c8e788c1f13d408645db8206176e08785da8c1b311c306c6151891136656884d989ea136613084d989b2067a305c7f10e89181e6c38d9e8baf2b742ebc8ab0bad18161158605801206b204cc27d013339bc04cce8b013312bc04cc451013339ac04cce870131180e0ed81a48c03062c300c1870c0317c43a045fd937e17f64e185fd95ba17f61ba832484ef185413bc61d0349001e00382768bf710dc1c144ef907e13ba04bcacb012f019404bc3190729018e1b9806380c6025a2fcc0830bf3021c57445f79e0e17de4908f088beb1c342fac1950e9117ce15d870c8be316dc56445d5860617562ea81aa8bdb25cc29b45eb860617ae3bf85328bd303bc18243ab95ca0eae1d585e98e1a17a650b82ba8bcf26ac2f3c9bb03551796181854e8bc7262456d422384462b9a2f0c61d0bbf0ff40cf43359cf60cd619a8e788bbb210c1d445db8aa2176e29185db8da60e3a2ecc5e90bb317fc0d245d595a6175619585d58baa06922e9cadd0ba7086c2e9c5d30bb32d041a945d58f16154a15ecacb057b16f415ec707057b2b2415ec05b05790c36573830d8c860c362ea832a85c73954171ce6d05c73a2c171c4af05c73afc171c56905c712f4171cf2105c70aac171cebd05c712b4171ce8505c73a1c171ce7b05c739e4171ce6905c70cd4171ce4f05c7067c171ce4705c70c34722415382a60b8a2ebc8390a11175607785d5941e0c122e9cadd0ba70d542e9c3bf0ba70b9c10d45d1833e174627a85d183f609822e7ca5114f9173647085cd91d60caa2e5c1fd0b9707dc2a845c983fa17260fb83368437037c10dc0db0437086c27a44479ec6111e2238f608b8f01ec53e45c595ce17161548ad28b872b2c2e1c10d0b872c1408843ad95960eb607283ad875a04322e0c64d0b8319140d245bd8e1a16f65b087068b73098c6c240e38a72038e071852c8b6b38cc2dac2ed1c6916c60608ac88b572b442d5ca190293052429c45a995a216a61e985a9834a16a63c0852e873f0d041cfc215073d169e17483468b4b1cb42d2c72b0355168e173839680d70c84035c06b063d168657385a1856e1532226cd2d089b1134695459595b616561b7831e85c33d8c170c2151ec1068e67e81a3834633ea077c91505c103b607780ed81da067a0d6c31503590e460ea83908ae71d242b9c1b10ae5164e572859392e6164e29b859382f61c32094cc7d025304a463d458f828a163e0d2858f819e163e06e85228137098404dc09b04c9)) (q (ReplayFast.packedGroup 6 0xaa669f82a986d20aa670682a98b6a0aa616e82a984460aa615782a985520de614e837995a20de66d5837995a60de66e98379959a0de664a83799a860de6326837980d20de6206837986ce0de66c4837985020de626d83798e4e0de62af83799a0a0de623683799a360de669d837988160de66c383799b4a0de6232837988ea0de624183799c820de62b2837986f21d6e35c875b80661d6e6c9875b80561d6e6cf875b8c8a1d6e0cf875b88c21d6e19a875b88e61d6a1bccdd306f32b4c1bcc70d06f30de43c5c7350f1734b43c5c54f0f1734d43c5c63f0f17191c3c5c38f0f17098c3c5cd930f1710043c5cd850f17367c3c5ce570f17366c3c5c4610f1739c43c5c45d0f1711cc3c5c4b30f1711c43c5c4810f1711fc3c5ce3f0f1738f43c5ce530f17393c3c5ce6d0f1739a43c5ce8b0f173a1c3c5c4af0f1712b43c5cebf0f173af43c5c34f0f1712f43c5cf210f170aac3c5cf070f172474784478981822b3a3c3cacf0f0f16c43c3c2bd0f0f2b6c3c3c1f507051e161148ac887832b241e0c1830783015c1e0c0c1078300cc1e0c03907830d041e0c4b707811e0e567878395be1e0e194829c8efb2b943becabb15bd1dee0bd82ba8e0f1c1c3bdcb750e1117ae2f581aa8cc3215c722465f91e22b7a0d0cad10343119c0d0c3410343068432fc1f90475176656685d98bb2197a2dac6610b6b16d456440b7816e067a3bccf2109791dc63b88ade8eef1a1416e45e995ce17a652885e88eeb285c52547298a521ca619b8729817e1ca20a9c1530eeb0cac3bac1470a711dce56f8773855e1dc63b3877182d20b723b7c43f0edf23c41d046a395be1a8e55d86a3959a1a8e3b386a3853e1a8e14986a394fa1a8e4df86a395ba1a8e56f86a386de1a8e56d86a391e21a8e1ba86a395761a8e0b486a38a4e1a8e53a86a38d460b723b3c68515bd076669681d99a56076639181d983b22b4a3afc169197d1d6e240875b9c7e0db23accad30eb328643acca170eb30cac3acc3030dd51a8e11186a395a61a8e56686a395761a8e03d86a3855e1a8e2e386a395ce1a8e4f886a3922a1a8e07786a386561a8e3518759866e1d6639d875981ba14a2138c1ef04e11d5e5738757855e139a268c3cb09a30d54268c35b09a3022c268c3e109a3210c56444178846105e26884fe878f05cc1e3c417078d1d561578755955a2b9a3a9c4330a951d467908751897e1d4678f83588e9f3db43a7c34d099d1d36723874d90a639122d7c5af15d51d1e0d68cfa8e631c14398c7490e632604398c9750e63065c20e472f96520b72396c1f50e5b07bc382472b89761cae2588a768e53080c0da46e785261b9e10f8ad28c7b2b4431ec0910c7b07e431ec23b0c7b0c5431ec1a10e0d166e400859b900e166e568859b899a2b9a2b8c4590ae310a42504569894615a6250856988b20d02278c2ff094104ce1f2813389e20e9a034c0690265026631e80998dce02621fbc63d07ef1b9c2b8436d8dce0db631e856885c71b9c171c63d05c50c4e3738312851b1b9c14641378b3604de034813683c3166c0f0c06903c1081e2cd820780d20fda079c59b01e701a4103400f801e03ca1b4c00f06d1031603480c484df01a4137436380d20d8a1b2c06906c904ee034813a842f166c10b40cd819a0db22b6c0690ad912d637384b483c7166c0f1c06903c50f6e2cd83db80d20f6a1a7c6e7069d0d7631e835c880f166c20344bd8c7a12f21acc63d06b10aae37382aa898f1b9c263427f80d209fe2cd827e83bf01a40efc59b03bd096e034825b8b36096a393c59b19dd1c962cd8cf0802b0054687471d802a343221ac223086b0b7c21ac43515a10eee1dd8558897727d425dc4bb15c90b6615b82d995ce0b6640782d9900e0b6656882d985b22b4a38dc43108711c5e125810c8e2b030438ac67f15951c4e02d871380ae1c1a380c8210e03201c16e46f78e3e1bde38a8aea8bbb2b6c2eec5910bb91bae56986eb8a9e1bae5bb85508dd316ec5644235907a08d2237c46f0dd3109c2534577885615da286c83b07510a0e24b8283852209ee2eb845484e310cc250421f94b229ea101c203043f1434569421d819a0876141821d86da087610f8366801f0054007c27b001f344c007c00f043b33ec10ecb3119f9033603480cd819a087664b821d992a087610e82708baf3a442ebc5d71d251b9e77286e78dce1ba656d86e99dce1ba624a8ade8dcf3b94373c43f1dcd18f67ac863d85fe3d5a00ac0150b3733942cdc6b919cd01a65e4806980d2166e56d859b8b3e2f1a034cbc900d3166c034cacb00d301a45e3459b9792166e2cd8bc6801f343400742718ada09c22dac5b50c7b18f456d45d58baa2b4a362c6c515911b961dc83a08d7b26ac35ec5e70d7b0aec35e46e3876e1b8e25c84e28db316441f043ab85be0eaa35fcb4909fd03b60fd86be8143311c050c0ed1891019e05080668d8b1b1456e42f39c660bce1798e3485e30bc4369c18f068d1ace56e86b3858e1ace31286b38e1e1ace56d86b38b361ace2c586b386de1ace56486b389521ace04486b385d61ace1ab86b38d661b4e19086d381421b4e0c280668c0b0b7c30246cd95b61b362cd86cd8b161b362ca86cd85d62b22363c7d10c0b181411d46c581120e72361c3b90a951b060fd82648d7f035c130461f95ca187e1f2861f92ea) (ReplayFast.packedGroup 6 0x19fc56641698efa05a600f816987ca05a64da8169937e05a64d58169937605a64e18169947605a627f8169899a05a656e816980a605a61158169830605a629f816982d2066e564819b85f2066e1a0819b83aa066e27d819a82d32b440b4cadd02d313840b4c1ef02d31c0c0b4c38302d32b7c0b4cadb02d32b0c0b4c97502d31cbc0b4c29302d32b340b4cad302d316dc19840538efa014e00f80539476014e1f28053936a014e4df80539356014e4dd80539386014e56e805380a605a616f8169830605a62b18169868205a625b816989fe05a629f81698c9a05a617c8169959205a6270816983de05a656f8169958605a60b482dc89c3138434ec2330d3b2b0c56f44e187ca138651d84e18a96138616f84e1959a1386270869d87721a7656d869d95be1a76312869d95861a760fa869d82da0b72270cacb09c3162c270c83109c3138434ec70f0d3b07d416e42f985f21b4a326c6b90c9b1ad4326c3470c9b0be45644563936a158e4d585639386158e4df856395ba158e3be8563803e158e4dd856380a6158e16f856383aa158e27d856388de158e35a85639592158e11485639596158e56f8563853a0ca2237ca3b08df0f940cd43c180ee0d5a0cdcadd03372b6c0cdc383033707d40cdc36f033709c40cdc70f0337066c1e0c54b07831b341e0cacb078308a41e0cac9078308941e0c2d50c31066e56e819b8706066e0fa819b86de066e138819b811e066e1dc819b95be066e565819b8d66066e33f8acc83070f940c1c4a7030712a40c1c1f5030707bc34e40539476014e1f2805395a2014e1a58053899a014e15780538742014e27f80538476014e029818380de060e25b818383f6060e0cf81838056060e5568ade803f26ac00fc9bb003f1df400fc783003f2b2c00fcadf003f2aec00fcaad003f2b9c00fc01f03070b7c0c1c22b03072b440c1c34b030713340c1c2af030708ec0c1cacf03071b8c0c1c4f5030700ac025c429009712dc27f402b83f200ae573802b899a00ae33a802b80fa0cb200fc9ab003f26ec00fc631003f1c7400fcadf003f1d7c00fc0cd003f1c9400fcd09003f349400fc9b5003f2ab400fcae7003f29cc00fcfab003f1df400fc29b003f0fe400fcabb003f3e5c00fc4c1003f1d3c00fcac3003f383400fc783003f2b2c00fc9bf003f270c00fcadd003f16d400fce93003f00ac00fc707003f07bc00fc433003f09c400fc46f003f0e0c00fc4a7003f3c6400fc375003f0dcc00fcadb003f397c00fc467003f11e400fceb7003f2b3c00fc44b003f060c00fc341003f075400fc5e7003f0de400fc169003f0b7400fc293003f0a7400fc2af003f0ad400fc547003f14fc00fcad3003f374c00fcacd003f325400fcd43003f2b4400fcdab003f3c1c00fc3a1003f1dbc00fc64d003f0aa400fc00f003f01a400fc3b7003f0ec400fc50f003f34f400fc367003f215c00fcd93003f103400fc281003f137400fcd89003f1c9c00fc55f003f368c00fcd05003f11b400fc465003f348400fc563003f11d400fcd39003f120c00fc40b003f390400fcd87003f395c00fcd9f003f39c400fc461003f12cc00fc473003f120400fce3f003f394c00fce6d003f3a2c00fc4af003f198400fcebd003f12b400fce85003f0cd400fc635003f035400fc19f003f014400fc01f0097066c02542fd8e761baa17dc2fd1591060e2198183896e060e3a98183868e060e1dd818385f60ea2009c013005d00ae56f802b955a00ae573802b8f0600ae565802b936a00ae4df802b938600ae3be802b95ba00ae02d802b8056060e0f781838866060e23781838706060e253818395b6060e23381838b22060e56481838f12060e0c183c180660f060e883c180720f060d483c185f20f061e08ace80572b7c015c16900551c8e56d872384521c8e1c1872395921c8e0fa85bc8dcb10c4372455b8e72156e39a870c855334b4154c7231a5500ae4d5802b937600ae318802b8e3a00ae56f802b8ebe00ae066802b8e4a00ae684802b9a4a00ae689802b9a3e00ae69f802b86d200ae3c1802b959600ae02d802b936a00ae556802b95ce00ae539802b9f5600ae3be802b853600ae1fc802b957600ae7cb802b898200ae3a7802b958600ae706802b98c600ae4df802b938600ae533802b95ba00ae2da802b9d2600ae3c3802b877200ae1db802b876200ae56d802b9cbe00ae78c802b8cd200ae2c3802b8b2e00ae2c8802b959200ae3c4802b822200ae567802b855200ae0fa802b8c4a00ae6a1802b9b2600ae35c802b8e7200ae15d802b881a00ae2ad802b806600ae696802b80561d6e69c875b8c8a1d6e0cf875b88161d6e19a875b9b161d6e6d1875b86f21d6e149875b95a61d6e6e9875b8c9a1d6e6c3875b9b3e1d6e23e875b88d21d6e236875b88ea1d6e2b1875b89061d6e2b3875b9c821d6e72b875b9ce21d6e744875b895e1d6e330875b9d7a1d6e256875b9d0a1d6e736875b9ca61d6e71f875b89021d6e239875b88c21d6e231875b9b561d6e6cd875b8c821d6e6c2875b84de1d6e119875b84c61d6e64a875b9a6a1d6e1b3875b9a361d6e140875b8e4e3412303c4750c0f0a24303cdd50c0f1184303c64d0c0d198675f8661869e1986155877886f3198472342a982220aa638e82a98ebe0aa606682a98e4a0aa668482a99a4a0aa668982a99a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x42e2c881e080271ad4009cad100272b9c009c4cd00270abc009c39b00270ebc009c10b0027141c009c013033729f40cdc3cd0337066c0f1c6b903c70cb40f1c02b03c718140f1c1d503c709840f1c1e303cb11040f2ca3703cb1c1c0f2c5910e45078e1dc81e381f2078e07a81e381fe078e56d81e38c32078627d8708833713340cdc4290337012c0cdc503033728dc0cdc3b903372b6c0cdc59103371cb43b9410b95a2042e573810b899a042e27a810b84c2042e0fd810b83f2042e0cf810b865a042e1d880218852008625b850280272b3414e400b9592002e0cd800b9596002e060800b936a002e4df800b95ba002e114800b9386002e568800b95ce002e157800b8306002e35c800b899a002e00f800b9376002e4d5800b8216002e202800b865a002e1d7800b80fa002e1ba800b874a002e01e800b8082002e25c800b85ee002e1db800b95be002e1f6800b8a06002e1ee800b8846002e566800b8352002e051800b8016004e0b680138d0a004e1ca801385ba004e010801389360d5a005c9ab001726ec005cad100172b9c005c2af00171334005c9b50017270c005c9bf00172b74005cac90017060c005c6b90017066c005cacb001708a4005c0c10017042c005c32d00171014005c07d0017007c005c3af00170dd4005c3a5001700f4005c04100170edc005c2f7001712e4005c3ed00170f74005cacd0017140c005c423001706a4005c51300172b4c005c64b0017374c005c51f0017364c005c61300173254005cfab00172b7c005c75f00173c64005c63100171c74005cd130017348c005cc6300171904005c26f00170874005c72500173424005cd1f001734fc005c2a7001734e4005c26b00170da4005c1fd00173624005c4db0017004c005ce5f001719a4005c34d00170d84005c3f9001736b4005c5b500173a4c005cf6d00171354005c13b001709e4005cd430017102c005cd8700173694005c46500170a2c005c28100171c9c005cd050017346c005cd9f0017181c005cd3500171184005c00b03c307840f1c26303c711cc0f1cd8503c7079c0f1cd9b03c739040f1c45d03c715940f1c47103c707940f1c1e3051b38fc146ce3d051b3964146ce55051b09f4146ce71051b39b4146ce69051b3a24146ce85051b3a04146c34f051b12bc146c4ad051b125c146c4cf051b3afc146cebd051b3aec146c457051b0c4c146c201051b3c84146cf67051b0d64146cf1f051b0a34147c28f078b11541e2c137078b1d9c70643a595960e9656883a589ea0e9612e83a584c20e9611583a583f60e9638383a5833e0e962cf867286eb08a41bacad106eb13341bac3e506eb26241bac3cd09fd042e564810b95a2042e0ea810b83f2042e0c2810b89f6042e302810b8476042e383810b8072042e2cf803280272b24009cacb00270304009c18300270e0c009c3b900270bac009c6bb00270164009c1ed002707cc009c341002711dc009c10b00270614009c3ff0027004c019419b936a066e4e1819b95a2066e573819b855e066e4df819b95ba066e564819b8306066e266819b803e066e4dd819b9356066e21e819b86ea066e254819b8942066e1a0819b83ea066e1d2819b8452066e56f819b853a066a1d2c1d5074b16641d2c4fb0c790dd6568837595ce0dd6157837583060dd635c8375899a0dd61b7837595b60dd62cc837586ea0e960ea83a583f20e9627d83a58c0a1c1a1bacad106eb2b9c1bac4cd06eb0dbc1bacadb06eb0f141bac375074b0abc1d2c183074b1ae41d2c405074b0d041d2c3af074b129c1d2c1f5074b0e94366c3cd09fd0e9656d83a58b320e964c483a5874a1b3638386cd8a1e1b360be82ba887b26d421ec9c3087b2b4421ecae7087b0abc21ec9bf087b2b7421ec183087b1ae421ec4cd087b26ec21ec9ab087b0f9421ec431087b108c21ecadb087b166421ec707087b08ac21ec605087b0d7c21ec1fb087b07e421ec675087b0cb421ec1a9087b028c21ecadf087b23cc21ec6cd087b0dd421ec49b087b143c21ec771087b05f421ecacd087b06ac21ec72f087b1d8421e46cd80e21b364df86cd95ba1b364e186cd87961b361ee83288d770dbc35dc43109510d3e2b3834f9d120d3e257834f9d7e0d3e742834f895a0d3e75e834f869e1aee74086bb892e1aee75d86bb86261aee1ae86bb9e323c8235ccad10d73133435cc1ef0d7310cc359c1a1094d04c663e813198f604c6325813182622b4a34ec1a90d3b108c34ec4c909fd0a9e22682a783b20a9a2f5c4710bd70a142f5cdd50bd709b42f5c2a90d75158e10084e19e3e11be1ac8f6680372b2400dc4d50037006c26242ed988e0bb606c8c4884af0a0439341838852060e25b82f882d317ac569401f959e007e00f816995ce05a65568ade80a70bac029c2ed00a72b24029cb6504ad007e3be801f803e014e4da8053937e014e4d580539376014e4e1805395ba014e0298169845605a60c1816982d211be25b846f868211be0ea846f89f611be23784e1936a13864e184e1937e138656e84e18efa13864d584e1803e13864dd84e180a6138611584e1830613860b484e1896e13861a084e183aa138627d84e18d6a138656484e18452138656f84e1853a066e1948aca82d326ac0b4c77d02d3007c0b4ca3b02d305a40cdc2bb0337187c0cdcacb03372b7c0cdc29d0337) (ReplayFast.packedGroup 6 0x1941bbc6e915b50b2e16583768d2f15a434bc3410d2f2d3425345118a221a5e5b585168237046c575468f9cc21a3e3318e5e8d0f079456d441995a6106652c84188cfb147c38242ef876e00b205bc0d1016d05960b282ef85de2b2a33cc4cb088119d65698675860619d619586758aa619d65bd85508ce70c0c3a146698d5e2b6a2f1c0590bc7178c31ec0570c7b016c382436d88060db22edc729159d040608085da8c3f23c456f43598e7219e20ffc35903fd12fe1ac84be802b00546924619802a348a066c0cd0e49082e623820b9892082e320820b84162b420c8c6cb03232b240c8c191159d05960b28619959a1866343861982da2b52177c68f05df0bbc56a460785921b1a2c0c6ff0b01126e14f849a8097012c57245fd85262b522e8c29f0dcd0d461a88ace8b6325cc30f459f8d2e2b3a031c1f100c515d62cc85b08abb0ecc2ae454d936a17f228fc58b0c310e5e0638396830711640c1413393ea04ca15cc2b9159d0c461888ac88a37294419b44159cd210567358415882a3982289c51b0a272cec28c444f9ca6113e727844f9cda113e734844f9d1604aa184c9110611100e2da840388062b720fac4a103eb113c0fa45078ed607d60fa8ad4897712ec56744ed95ca13b64c483a689a30b2426844db8d52179a268c3af09a32a1c15b44c38d1a2b5224dc2930937173c56942b795ce0ade15b82a088af35ec22bc2031af90bd60c482f589860bd617a834688ab2b3414c406f872a01be0378110872f0edc1cbc4b9072d009e1ca80278222009e027802780de009a05cc14f017302e429744538d1a2b7a21ec2c9087b13b4187442393ea0ae220fc467083f114c19244159cbe1056331845082573a1c095c29702570dd409543d395a20f4e1e9852a87db0a641f6cad307db1f9c3a443c588a60f1622c83c588960f160d483c583f20ae21ddc2df0e0d04ae3a7812b8cd204ae75e86608197032c20a411f823e04aa1d2c303074b153c1d2c553074b295c1d2c77f03550dee14b837b8cc20dee75e8375895a0dd614a83758bae3a021b4c5930ae50d864b982ba8317061c0c5c18b06c30e24564435183f606d2180c1870603064438642e982020ba60818748858f0f4c29c42b9963606d2153cad3054f2944299428f853a0a3e14c8574851b2b24146c187051b0224146c05d051b0bac146c0c9005d0a0657282818776152a116cadd045b20e41804027804e067a10ec6e515c907f60ba81fd82f20f620f2cae503cb0ee438d414f8a5a053e0a7852e83c70ea40f1c0ab0a2d078656581e189ea078618c810883370ae40cdc8f7159501c60458071811201c63a080718d922b22036c54b00db01b427f40218e621892009c1f500271cb4009c70f0027041416d400b959e002e0058013959a0a72005c00b00272b44009cae700270abc3b8400b936a002e4e1800b95a2002e573800b855e002e266800b9356002e4dd800b937e002e56e800b8016004e0098021804201c602580718d7201c656580718b1601c635a807183ea01c614e8071959a01c62f78071833601c62188071884601c62468071893601c6116807195b601c62a68071855a01c611d807186be01c603881e180fa07860fd81e183f207860cf81e18352078625c81e18146078622081e1809213420cdcad103372b9c0cdc2af033713340cdc04b03371ae40cdc3a1033713fc0cdc4b9033703fc0cdc6050e1d042e196810b80fa101207fcae701ff133407fc1fb01ff07e407fc02b01ff067c07fc0550659008656580218b16008635a802195a200862668021855e008601080ff83ea03fe0f780ff8e5a03fe16380ff883e03fe38780ff879e03fe16d80ff8e9603fe11580ff95b603fe0ea80ff8b6e03fe11d80ff86be03fe1b780ff8d7603fe56680ff83f603fe1a080ff896e03fe17480ff8a0603fe1a880ff80de0f72010c02101ff2b3414e40219596008617780218cfa0b72009c00b00271ad4009cad100272b9c009c4cd00270abc009c9bb002726ac009c013004312e4010c6e300430edc010c50300430f94010c433004310c4010c42900432b6c010c59100430a74010c02101ff181438440218d6a00865738021855e00864da8021938600860fc80218cea00861a08021875e00861bd80218e5a1a8a009c00b00272b44009cae700271334009c2af002726d4009c9bf00272b74009c9c3002726ec009c9ab0027004c010c4f500430974010c261004308ac010c1fb004307e4010c19f00430ec4010c02101ff2b4407fc4cd01ff0abc07fc6b901ff0d0407fc6bb01ff2b6c07fc59101ff03fc085c3e5021726241d040ff8d6a1c22009cad100272b9c009c4cd00270abc009c9b5002726ac009c9bb0027270c009c9bf00272b74009c01f0027002c009c01301ff174407fc6b501ff01f407fc2ad01ff2b7c07fcad101ff2b9c07fc4cd01ff0abc07fc0ff021700ac085c429021712dc085c04b0217140c085c3bb02170ee4085c52702172b6c085c387021716440cd40ff95be03fe56880ff899a03fe15780ff847603fe13080ff845603fe08580ff885203fe25b80ff809603fe28180ff877603fe1dc80ff81f203fe07a80ff81fe078629381e195b6078630c81e1870e066e4c4872c82172b44085c4cd02170abc085c6b902170d04085c1d50217042c0cdcadb03371c8c0cdc2db0dc9)) (q (ReplayFast.packedGroup 6 0x314327cc7d0c9f31ec327c6530c9f193c30842e38f560b8e17181a88ac7131c2b1c56307f5132626484068f8311c43e0cd1b0f8311743e0cd350b73098c6cd44038b72100a2f0c7c104e903a662380e9989203a607485e0881309bc204c3670813095c204cd050813346c204cd35081310243e7cd2d0f9f101c3e7c7f10f9f084c3e7cc7d01891f3656587cd8b861f3606b80968f9726fc36340519596014602887cb81be04423c6c2e50f1b12a43c6c1eb0f191f1e25387c785fe1b4a3e2c4790f8b11dc2fc45e1988e178662485e18c1a178617685e08f8719143e1c0030e611efe10987be8b7316e413a47c184b209b23dfc2750f7f101c2dcc5b904d91ef6256877c8f77084c20347b98c1e2b2a3dbc12b03490c7e56d831f85ee0c7e1d9831e8f573a4c3d5cadd0f5702443d5c6130f57111c3d547b5850e19523d9c68d15a90cfe56a833f955e0cfa00bc411002f11fc00bc259002f1e8400bc26d002f395400bc275002d0cc618183308f633eb427c45e995ce17a655685e88ea31df43a8c79f0ea30aac3a8c4c70ea11ebe23f87af8f421eb672a87a68f570fdc26740179ce61e9a008cac900231314008c4d50023004400bc01715d11e9e13e87a79cde1e9e179837b9d160dea00ec01d15910dee000837a8c0715f4267412998f604a608f81298252180a2b1cf210ac510c62188ae48f47125c3cf475f8ebe0fe21b6c47306db19541b64783888a1e9a393c4730cab12043cb45a59a5a16962d28d2a8c232b6c308ce5f0c231004308412b95b604ae72f812b8e9a04aa08fcc7d023f047c63d46119cda1e0a229c45315a9026604c861184fa184634786119cde1952131c2630f451406239850188e21406240850188fe14063cb87268993031410942b789921402042cc47010b1844624407f80fe021604282b6874313341d047a9880a1ea626481a88f4f11c43d2c47f0f411c9e3d083f68bd704a463d45b98822096220ac2df0171100e13e84039cde100e17984039d0a100e1ba84039d02100e3be8403892e100e15584038f3e100e7908403898e100e78f840383fe100e1a6846e87ab100c2dc42f385e6105212bc3d504ad0d3e393834e89bb100c2f5409985e60266393809886db100c1b6c72706d90b8e39382e2826f100c09bc3d5026f0bcc09b42078806081e1ea820681e70f54079421387aa084a228c2f308a112d639384b484fb0bcc13e43db88060f6e1ea83da84ff0f5413f41df8806077e1ea81de88db0bcc236425b87aa096e201825a84b3100c12c400f801e137620184dc881f100c207c00f081d1e8e2018d848f430bcc71e479f8e4e3aea00ac0151a7903360668d0a8f3b005469f479b8806361a3ccc4031b111e5e1798e3e8f2b0bcc720477d8e4e3af2372c7271d7d1b260668d088d7f391c35fc85b1c891ac673686b19c9e1956745877c82a31afc220412998fa04a60948654828f05440a3442581621092330c6c90cc31ac40d543f78e4e0fde72c83f79caa0fde73983f79d120fde25783f780020fde33083f787ee1b9675e86e58d1e1b923c9c4330f2707bc2534791899a08ea3c7c35b0f1f0d4c3c6c36b0bf11e2e276878b91e22b923c4c641159501ce039823a8f0f311c3c3cb2118911d1e3a38cfc8f07393c3bece6906f71c9c1bd477b83420ab2311c17d0c450a0e22f828286f73a1c1bd47798ae61de652b82ba8ee72b343b9c5bf0a511dc64da8771957e29ea198c3310ee32db43a440f781ee2b42391cb570aad1866181861990aa1bda22bc82b0e45003e00a800f9a86003a00ac0cd002b005422bcd0908af115c30ccad10c3318642dac1a31a25115e0668457802a115e1f38d088807115c56742f388060bce56d82f38b6a0bce1798adc819b03341eac165197d0bce1ea82f385e62b223b7c1db06551dae7d6876b8bee1dae1fd876b898e158a095ce6d0257393c095ce8b025739a4095c00102551d7e3a784c08a372b4c28dc8190a351d6e4d58752828f051c0d2475394ae29ea00ec4d5003b007426247319e0e1cc61848f088cab195456946639cb2198e73886639ce6198e72f86638cc6394a270c2ab09c3131c270cf2109c10bee42182fa8e5f210456447298b6e1ca636487408e4f3adc393c2cb1d691c96111872580f60c12391c22305b91c763b2874086c326ac1b0c9bb06c30b7c1b0c70706c30d84387471b8e0a1c6e3bd87068e0712ec381c4b114ed1bfe165827081372b4404dce7b013739e404dc61301370cbc04dc33b013706a404dc3ff0135179656985e582e6179618685e4858f2b7c163cabb0a4d049e56881279432049e09c8127824e0b1a374c5ab0dd3038c0d246e785921b9e1f286e7946213fa0b3c1670dcf2d9c2b941678e8a059e3a0816782ce0c0a0bfca7702ff05fc53e459d80b616762ce8aca8dcb393c372c4ad0dcb39bc742443f87ca10fe51b854a86fb10fc1be46d3958629da2dccad30b73374c2dcc2a90b710b6616c8aca873b0dbc1ce46cd91ee0e9a1bfc16506ff18dc1bfcacb06ff016c1bf426595a2099613286cd9676097a0c9c7410327064c3a546cb8c0e1b2e3e38ad085b3015c1ca4071811201c65648071811601c634f807180e20b66181874485a70b4c16cc50705b30b6411f46c7958629ea35cc7f10d251abe3b0823e8d472cd40da43898d6a0e221bbc05706ef) (ReplayFast.packedGroup 6 0x5ee14e817b874605ee07d817b8b7205ee191817b851e05ee4f7817b884605ee0fd817b82f61b160648adc81f72b9407dc9ef01f703ec362c6b509a1032656580c9853a032657280c99592032604480c986fa032602c80c995b603264c480c98a6e032616480c880b3016456444d195ca134620d836882f70afc0bdcacb02f72b940bdc7cb02f726fc0bdc38902f71f9c0bdc77902f72b240bdc74502f725cc0bdc37d02f7022c0bdc53702f70b240bdc17b09a31344362c2e70d8b0af4362c7130d8b0154362c19f0d8b013c01746b1959e1ac63c586b186161ac656d86b195ba1ac61b786b18d621b1656586c5875a1b162e186c581ae1b161ee86c5853a1b1653b86c585fe1b1607d86c48d631ecc14e44bd959e12f65698298896b12ec25ac3e5096b28dc27f435d896a0d72205c4b509790a46148879e84d71e741354015802a102a357c79d081503360668d208d5b1b24690440d819a347a10bc6c91a3d084e1098216852f0a5c3724295852a1df20f3c1e70f2909ae1358798881710343cc426984d21e6a13cc40b0f35095e13c82568d1302343d54101820a0402329c78f15b918ae4dd87d48837059420d43c5878a2b3a304c2430d11158e2b18ad486fb23dc1be43a187422b922f6c2af0e49175e39182ac8b731abc56a449b955a126a0b0c6e315c9018e0b0806282a3054457245138a262b9a21fc4bb087d14462888ada8b5f0a7c56a42538976094a2b1c801047d0c1e56d83079cc20c1e18386b088a7366c229cd1b08a512be73884af8cc63982256ce85095b12b4257c77d095f3a24257c4af0ac71b942b1c34d0ac73db42b142458406091612280f68b5328342f64127824e16a2277c4af0dc9120e241879486f7393c1bdce5706f739cc1bdce6d06f739a41bd437f8c260fda1bac67f15bd0a0e1ba828385060dfa1b2cf0706cb3c241b2c92306cb24745754085988e02166248085810a0d9630481a4822f34d408bc5b9002d045648f8115923604565758115822a045a1b1c7bb082100a61b1802980520d92259c7df0f2902b601f80ad959602b603280ad8f9a02b605681e0817b23a427740018966000600080bd8bae3a2204bcadd012f3a4c3e7403f959600fe01f80978082025e05e809689c31834270c1a5092f311c24bc61d1891114e69a8262870309f41c0c2f3070339bc1c0ce8707033a041c0c3750703125c1bfc77d06ff1e7c27040878d5a021e74380878506021e3728087895a1d42031c08700c5090e3a2824396ce1d2207dcae501f70f3c07dcadb01f71ad407dc9bb01f7114c07dcacb01f702ec07dc32301f7090c07dc31701f72b4407dc3ad01f7170c07dc0fb06ff02041bfc37f070325cc1c043018cc215ca0dfc7d315b503ee57280fb879e03ee1b480fb8b2603ee0408ada81932b94064cac901932b7c064c4c301932b54064c29901932b4c064c3170193090c064c37d01932624064c537019313b4064c23f0193200c064c2bf01931a44064c0fb01930c8c064cf1901930a8c064ce0b019303240dfcadd037f26fc0dfc6c7037f22ac0dfc3af037f0fb40dfca57037f1f9c0dfc527037f0a840dfc581037f1c6c0dfc745037f24740dfc5870b5d032656880c99596032657280c98546032656480c993de03261be80c98a6e032618080c993e203266c980c9992e032632080c998c603266d680c98532032656980c9819206fe57381bf811206fe17381bf837e18ae315865393561d4a315c6310c5506fe56581bf95a206fe56481bf837e194e02b86538ca613d2315cac90c57350c315cd130c571c6c315c4810c57016c3eb4301841a0c060c783018d960c021becacb06fb0df4315c8f10c55005e56980179ba6005e2d2801788e2005a3efc475090516e62dc845c8fbb293453d47bf818a1efa328cacb0ca300f432847db8e0a1f6e38787db82e21af23d0c9890f4323c4525464f85322b3a23fcad508ff1db419f44078426101e23f8407880e193e3d0864f8822193e72a864e8837066c20dc37f08351f662c88704848f091c0e846ad895e1ab614b86ad8bae3a121c0c6b50e090d5634983558fce1b1a173c20905cd06fe08881bf837e0e02173c1af0541016602c86ac8103035c040c2ff010326fc040cadd01030f74040c36f010301c4040c14b01030efc040c35501030b9c040c08109e903b60768ad08ca30ec43dc41298ca204a2223cadd088f3a4c223c63507ed0b8e74982e389660b8e22382e3899e0b8e56e82e38c8a0b8a3ebc02f0faf0bdc3e1436786ce095a3eac9ab0fab29a40b447d3915e1f4e27e87d382ea1f4628b87d196c6143a3e7c33507ed1e5e322879783ae1cc22b1c34f0ac73a042b1c74f0ac7125c2b1c4c10ac71e7c2b1c4f90ac70fe42b1c3130ac73eb42b1c5f70ac5194e17b802e8b772b742ddc9bf0b75193e2f087a689032b6c240cdd309031b24240cd1f09031e74240cad309030aa4240cd39090309ac240c7990903368c240c465090311d4240c48309031e54240c26f09030d9c240c25709033414240cd1b090334d4240c26909031e6c240cd9f09031184240c47309031204327c7970c9f198c327c00f0c9f157c327c46d0c9f397c327c5650c9f0f54327c47f0c9f1e84327ce550c9f1e9c327ce6d0c9f09d4327ce8b0c9f09b4327c0010c9f0964327c4110c9f101c327c2130c9f))) (q (q (ReplayFast.packedGroup 6 0x2b9407dc0fb01fb13fc07ec55901fb022407ec59b01fb0a7411f40fb81f603f63b0808881f72b3c07dcae501f703ec07ec23301fb020407ec55901fb022407ec9b501fb1a3407ecacb01fb0e8c07ec4d901fb060407ec11f01fb2b4407ec4cd01fb0e8407ec1f901fb066407ec25f01fb03f40e8411f8ab2047e2b1811f959e0a7207dc08101f707bc07dc50701f72b9407dc55901f7022407dc0fb023f13fc08fc59b047d03ee0b280fb95ca03ee56780fb897203ee6c980fb8ab203ee15480fb810203ee11980fb936a03ee6a180fb802a03ee6d180fb9eda03ee4df80fb83de03ee70580fb9f2e03ee04480fb9f5603ee14d80fb801e03ee18080fb959603ee63180fb817603ee30b80fb8d4203ee72f80fb823e03ee2b680fb874603ee1e680fb87f203ee26080fb8e9e03ee26880fb834603ee32080fb818a03ee78c80fb84ae03ee68280fb819a03ee69c80fb84f203ee6cf80fb88d203ee14580fb88da03ee2bb80fb9b5a03ee23080fb851203ee24180fb8aca03ee34280fb9b5a03ee0d180fb8c2e03ee72f80fb95b603ee56580fb959e03ee25c80fb896e03ee6c980fb992e03ee22a80fb8f7603ee6e980fb9a3a03ee23980fb87aa03ee32a80fb8f4a03ee33180fb834e03ee07d85f381ae17ce08885f3837609922bbc0810aef07bc2bbc5590aef141c2b144d18ab2134628384d1810213460f784d18ac62b421e6cacf079b15641e6cae5079b29441e643a395ce0e8e52883cc86031a340444233811208ce3b08233810208ce5728233811208ce2ac8233886608ce180823389fe08ce2cd8233846608fa180cacf06031c0c572400795b6001e0df8007800e0c020dfcadb037f25b40df4233959e0a72044cacf01132b5414e408182ca02062f98081811202065728081846602062ac8081959e02063b080818b7202061d18081862e020619f8081857e0206565808195a2020604084d1817613464da84d194ee134625d84d193de13462688577832215de35a8577857215de564857783f215de1be857795ca15de4c285778a6e15de16485778d6a15de56485778d5215de0c88577936a15de3b085778ea615de53d8577864e15de1d7857789fa15de1568577880a15de56d8577891615da303cae50c0f2614303c5370c0f0b24303c9b50c0f29ec303c3af0c0f124c15645f3959e0a722c9c75f15cd08ce567823281130594044c593011317cc044c081011326d4044c5590113089c044cacf01131cac044c60701131db4044c3a301132b2c044c0bb011316e4044c2bf0111181e567829c8be72b3c2f9cad505390b8617085f3835217ce1bf84ce8b27164c2f9c7610be72b542f9cacf0539164e2ac8593959e164e2c985f3900217ce11f829c8b272b3c2c9cad505391636319858c8abb1b345724559959e1566569829889b312ec26cc4b709b30d043e344bd85be17ca24acae5092b25cc3454291852a0a4620582919e420a46189827b8f4609ee13d829088d712542ac43f78a160fde0018308879f1d4c0d540818ec20206567808181020f3e05d83cf8d1a2b2a040cacf01030a74040c081079f0afc2dc41a7833e069e322809681f707e407dc1fb05c502060d38081959e020614e808181f6020604083cf82ca0f3e04483cf900e16e2044cacf01132b44044c68d011308c4044cacb01132b9c044c4cd011303b4044c36901130c8c044c5b9011302241e7cadd079f1f2c1e7c9bf079f0e241e7c3af079f1f9c1e7cac9079f0ab41e7c745079f167c1e7c467079f022c1e7c57f079f0b9c1cbc3bd0a050da6567836995a20da65738369899a0da6076836988820da60258369851e0da607f8369833e0da60da836984760da601a810a81130f74044c323011302241b4c2e706d3067c1b4c55d06d30e5c1b4cadb06d30bdc1b4c3cf15910226044836980e20da6564836992e60da635a867c834f2b3c0d3c29d034f069c1b4c2bf0b71069e56781a7853a069e6a181a781f6069e14c81a78102069e0b281a78d1a069e25d81a78616069e74981a795ba069e10881a7834e0da652883cc834f382c0d3cdad034f364c0d3c2a9034f00540d3cda3034f11940d3cdd3034f11d40d3c483034f003c0d3c46b034f11b40d3cd13034f318c0d3cad1034f2b2c0d3c641034f09bc0d3cacf034f08c40d3c4b9034f047c0d3c0c5034f095c0d3c40d034f34e40d3c279034f367c0d3c461034f11cc0d3c655034f39640d3c485034f12dc0d3cfab034f0a6c0d3cae7034f0fe40d3c4cd034f03b40d3c23b034f13640d3c645034f042c0d3c335034f02440d3c1a706d31d1c1b4cd0506d3346c1b4c3d506d31e941b4cf1906d30fdc1b4c74f06d313041b4cf9706d313cc1b4c32306d30af41b4c2e706d325cc038428f876e0a3e25c844082f70c2c0bdca7f02f72b740bdc3af02f71f9c0bdc40502f71d240bdc42902f711640bdc4b70c9903ee56780fb95a60a62040cad101033eac040c29b01032b3c040cae501033e54040c4bd01030594040c6b1010327bc040c29d01030a3c040c3a301030c8c040c5b901032b9c040c3f901032b2c040c2bf01031304040c74f010303ec040cac901030df4040c17b01030644040c20d0103063c040c3690103178c040c59301030444040c06f01030204303cadb0c0f1894303c9890c0f181c29b417b959e05ee572817b8d62) (ReplayFast.packedGroup 6 0x1f61c3807d867a01f678c807d8ece01f673c807d992e01f63dd807d9a3a01f61b6807d899e01f6260807d9f2a01f62c8858280770a6c01dc3f900772b3c01dc0bb0077020401dcad10077014401dc0710077062401dc351007726fc01dcadd00770bfc01dc42f00770d1c01dc2f5007726d401dc34d0077018c01dc02700773db401dc08900773eac01dc507007707ac01dc03b00fb133c03ec4c100fb3e5403ec23100fb133403ec07d033d00ee040803b83d600ee705803b80e200ee568803b8c9e00ee6e9803b9b2600ee6a1803b8ab200ee154803b802a00ee6d1803b9b5a00ee232803b88ea00ee241803b81f600ee4f8803b825200ee2b6803b8c8200ee631803b818a00ee12b803b834600ee682803b819a00ee69c803b84f200ee6cf803b88c200ee239803b8caa00ee567803b817600ee028803b801e00ee145803b88da00ee72f803b8aca00ee56e803b86a200ee031803b864600ee64b803b8f7600ee68e803b87aa00ee3d2803b837a00ee78c803a810709f4179403b8c8a00ee568803b834e00ee223803b889200ee072803b85860972013c089004f009c01dc68d1595009e07d80278102009e56780278176009e0cd8027804e00ee1f2803b88660e9a013c559004f0224013c027007720042dc40278112009e34680278ab2009e01d8027804e020e5288a7c804f2b3c013c0bb004f0204013cad1004f0144013c071004f01fc013c9b5004f0224013c30b004f2b74013c063004f0bfc013cae7004f0d04013c697004f12a4013c1eb004f008c013c36b004f06d4013c351004f1d9c013c027010708c4041c4cd01070f74041c50301070edc041c19f010703fc041c2c301071e34041cae90107048c0a54027936a009e040802780e2009e56780278176009e568802780fe009e185802795ba009e5738027804e1a5a01dc5590077022401dc03b0107201c2dc407f959e01fe0c08694804f2b44013c089004f0204013c071004f0c2c013cadd004f2b3c013c0bb004f26d4013c2ff004f008c013c1b5004f07e4013c78b004f0d04013cadb004f0dbc254402383d6008e56780238176008e568802380a2008e56e802380c6008e17f80238302008e10680238386008e0d980238682008e132802380de008e254802381b6008e06b802387ba008e1b580238f1a008e57480238ece008e0a580238046009e0918027804e0d4a01dcae700772b3c01dc0bb0077020401dcad10077014401dc071007726d401dc08900770c2c01dcadd0077018c01dc2ff0077062401dc2f500770d1c01dc42f00770d4401dc07f007713c401dc34300770d1401dc7670077052c01dc083007708c401dc4cd0077067c01dc2e70077046401dc1230075020e3c58ada80ff022403fc08100ff01c403fc30b00ff2b7403fcacf00ff062403fc2ff00ff0d1c03fc42f00ff02ec03fcad100ff0d4403fc2f500ff2b9c03fc05100ff26d403fc06300ff141c03fc1eb00ff023c03fc23100ff133403fc19f00fb0b4c03ec23f00fb0c8c03ec07f00fb0b9c03ec08300fb024c03ec34500fb01f408fc4a9023f11dc08fc7c5023f0ffc0ac409395ce024e15680938542024e1f487c4811f1e2c56d407181f601c6040807180e2023e21b808f95b6023e478813280e30224038c76100e301c4047c4bb011f0c2c047cadd011f047c047c081011f023c049c2ff012726d4049c5fb01271e2c56d408f8112023e25d86d280e30594038c4bb00e329f4038c4bb00e3047c038c25f00e30bfc038c08100e307bc038c9b500e30c04038cae700e31564038c0fb00e30c5c038cad100e32b3c038c08900e3130c038cacb00e302ec038c05100e3066c038c1eb00e307c4038c30b00e32b74038c3af00e30684038c08f00e30bd4038c09300e30f34038c3a300e32b6c038c071037715340ddc51303770c940ddc36b03771d9c1d0407195a201c6028807183d601c60f88071959601c656e8071897601c62488071879201c61ad807180e206ee3e281bb843606ee4b881bb858606ee08881bb8a6a06ee0dd83d7859209721e6cae7079b2b441e6cacf079b02041e6c4c3079b2b2c1e6c0bb079b2b741e6c3d7079b13d41e6c111079b06ec1e6c265042106861d781a1823e068625d81a1810206860f781a18602068656781a18ab2068604481a181f6068626181a19596068605d81a18336068618b81a0874701441d1cacb07472b741d1c36f074700fc1d1c5c30747174c1d1c4a90747036c3e243a1858e0e861f983a18bf20e8657483a18ca60cce011814a86031564180c0890603201c2dc425f8112097e25d86d284671b4c04441a195ce068618781a185a60686164877a823f047c0d0c7610111047e2ac811f8342047e08f8233867e2b9a08fc081023f156408fc089023f03ec08fc1a1023f08cc08fc9b5023f0bfc08fc11f04bf0c5c12fc4e904bf2b3c12fc4b704bf1acc12fc2bf047d08ce3818ace83432b3c14e411f8a0e047e07d811f89e6047e274811f959e047e25c811f896e047e040811f8ab2047e044811f823e068656881a183de068626181a19596068605d81a1847e068640381a1857e068657381a1834208ce2d08233855a08ce03e823382ca1ee20ccc6190333212c181411f8a0e047e0f7831681f7020407dcae501f710cc07d40fd86662b2a07dc08901f71d8407dcacf01f7)) (q (ReplayFast.packedGroup 6 0x9e011802781f6009e2ac802780be009e02b80278056009e56480278596009e1218027883e009e53b802793de009e0b380278332009e0ee8027836e009e0d48027878a009e17d8346800f1564003c023000f001c004c22715cd001e040800780e2001e56780078176001e2ac80078112001e07d80078ed2001e2b1800795a2001e03f80078336001e01180078012001e0c88007830e001e0c480078c02001e3a080079592001e0458007800e009e05680278412009e0d780278682009e1138512800f1d24003c721000f06fc003c007004f27bc2b9400980e200262ac80098112002607d8009810200263b480098ac600265688009959e002605d800980fe00260cd8009804600260138009801200b621b8ada801310cc004c98500131da4004c8af001313f4004c437001310b4004c427001306a4004c009005b14dc016c327005b16040d8402b80ae00ae221802b8e5e00ea013cacf004f01c4013c2b9004f0204013c559004f0224013c0fb004f1da4013c563004f2b44013c0bb004f066c013c02700572b6c015c61700570194015c5c3005700ac016c241005b11fc3034027959e009e05d80278ab2009e044802781f6009e040802780e2009e3b480278ac6009e56880278572009e4c280278046009e27e802788f6009e013802d95ba00b63e5802d844e00b61bb802d875e00b6088802d849600b612082ac804f22bc013c0fb004f0224013c081004f01c4013cacf004f02ec013c559004f1da4013c563004f2b44013c2b9004f2614013c19b004f008c013c027005b1264016c3c5005b00ac016c1dd005b015c016c443005b2b24016c841005b1ad42b940278102009e03880278112009e3b480278046009e56780278176009e2ac802781f6009e2b1802795a2009e15c8027930a009e27e8027915e009e0cd8027804e00b6255802d86de00b6015802d80be00b602b802d888600b6287802d959200b6420802d82ea00b618182428057091c08840278102009e044802780e2009e0318027959e009e05d80278ab2009e3b480278ac6009e568802786a2009e028802783d6009e013802b851a00ae1f1802b807e00ae1d6802b8b8600ae18d802b871200ae10d802b87ba00ae06d8652804f2b3c013c081004f01c4013c0bb004f03ec013c19b004f1564013c089004f1da4013c563004f2b44013c2b9004f2614013c8af004f009c015c02b005b27bc016c07f005b008c016c67b005b1a44016c03b005b0444016c24b005b0904016c47f005b2b3c016c0bb005b03f4016c081005b03ec016c19b005b042c016c02d009f0edc303403b80be00ee02b803b8a1e00ee564803b8332090a015c0230465009e17c8027868e009e2ee8ac880472b3c011c29d00470594011c0890047008c013c68d1595008e2ac80238112008e0118027900216e2011c55900470224011c023004f2b9c013c8070b71008e04080238046009e2168027884e009e0388027959e009e05d802795a2009e03f80278352009e5998027937e009e56e802781f6009e0cd8027804e00ae17f802b8ab200ae044802b88ce00ae2a6802b8d4e00ae293802b80a200ae0e5802b838200ae0e7802b8b7200ae211802b86a200ae07e802b822200ae037802b900e00ae15f802b87ba00ae06d802b849600ae04f802b8bae00ae285802b814600ae052802b809e00ae0f4865280470204011cacf0047009c011ca69004726d4011c2ff004703ec011c55900470224011c02300572004015c5630057141c015c7350057129c015c02b0077060401dc189073d00ae211802b840600ae14c853280470224011c5590047008c015cae70057201c2dc40238102008e0388023959e008e05d802395a2008e03f80238112008e4da8023937e008e56e80238986008e01d80238d2e008e011802b810200ae567802b81f600ae05d802b804e00ae038802b95a200ae03f802b936a00ae2ac802b937e00ae56e802b898600ae01d802b8d2e00ae283802b884600ae19f802b936a00ae040802b80e200ae4df802b95ba00ae567802b817600ae568802b80fe00ae34b802b811200ae169802b86a200ae1a0802b811e00ae118802b899a00ae0158396811f0a6c047c3f9011f0224047c081011f2b3c047c0bb011f01c4047cad1011f0d44047c0fb011f066c047c54d011f26d4047c9bf011f2b74047c2ff011f12a4047c767011f0dbc047cadb011f0dac047c1eb011f141c047c051011f018c047cfab011f3e54047c4c1011f1d3c047c1cd011f2624047c0c9011f0444047c06f011f1774047c0db011f0ffc047c3dd011f194c047c78d066500ee2ac803b811200ee01d808f900e16e203ec199036d00ee6d6803b9b2600ee040803b80e200ee6a1803b8ab200ee154803b81f600ee013803b93e200ee567803b85fe00ee4df803b95ba00ee17a803b825200ee2b6803b95a200ee320803b98c600ee062803b84ae00ee0d1803b9a0a00ee066803b9a7200ee13c803b9b3e00ee230803b9c1600ee327803b9ba600ee00a803b9b4600ee232803b88ea00ee241803b801e00ee145803b88da00ee217803b9cbe00ee2b2803b831200ee1a3803b95b600ee17d803b85f200ee564803b817600ee1a8803b8c8a00ee4da803b869a00ee749803b833600ee4f7803b9eda00ee044803b9f5600ee14d803b87f200ee01d807d89e2) (ReplayFast.packedGroup 6 0x816109820588a6035a099c19102670974099cacf02671ad4099cac902671aa4099cadf02672aec099c75b02670aec099c2db0267097c099cacb02670304099c1b502670814099c13304c32b74130c8f10451097e56f825f800e097e33f8acc82672aec099c4bb0267137c099c77502650976567829e84af16dc12bc6610e85092e4dd8728848f179c123c7dd0355090e1ce8adc815b09d4056c1df015b192c6ea40519cbe014600780518abe01462368051881a014602880ad9b4602b623280ad88ea02b624180ad8aca02b669c80ad84f202b66cf80ad88c202b623980ad8caa02b60d080ad800202b60d580ad8c6202b605681ea840b2b3c102c1b5040b0814121c4bb061509063518241836a0906569824184060906528866c845b128c116c4a7045b0b2c116c2ff045908fe0058a7684672384119c8eb0bb108c656e82319d260dfa08bcad3022f196408bc5a5022f1eec08b420998fa08262e08c7a840b06d459c401783d6005a0ffce6f03ff39b40ffc68f1c9d07c656981f18c9607c6154815683d72b6c0f5ce5f03d70de422741078ada041e1b38107881a041e69c810784f2041e68281079a36041e69a810784c6041e6d0810788c2041e23181079b56041e6ce810784b2041e320810682af374c0abc56d02af0d9c0abc40d02af01440abcd3902af09e40abcda502af34140abcd1b02af34d40abc26302af36840abc46902af11d40abc48302af103c0abc47d02af11b40abcd9b02af118c0abc47302af19540abce5902af12140abc1a102af2b440abcdad02af19040abc3d502af031420340eb8b1203ae15d80eb866203ae0ab831c81c30d3c04040b981ba02e609f80b9825e02e629780b981720386070852881bb0374075c0eb0a5107a613a81e9850a1eba0e8cf1f03a312fc0e8c1ff03a33db40e8c57908dd073e2cc8668839b080c0da413184de04c61b38131881a04c669c813184f204c66cf813188c204c623981318caa04c668281319a3604c669a813184c604c66cd813188ba04c623881318f4a04c672a8131802a04c66d1813188ca04c623a8131890604c6007813188fa04c623681319cb204c62428131834204c60008131860e04c63d3813182621efa0e5c6b7077507160b2839483870d640e1c5870ded070638b81b4837f10940dfc19f037f08140da41bd95a206f603d818a817b17fc05e41bb81ea09820d9cac90367015c0d9c019006506be56981af865606be0d281af94b2153a0d4c7870189068672c84ae83171e445684181959e0a4a0bdc6a902f71adc2c6416795aa0a4a0accacb02b32b940acc43b0d85052e4da871c826725cc099ca4b026715ec099ca0d001504a65738129810204a63e187a682470b2c091c8af0941047e02d811f8c720e5208cc18703a1041e264841081fb3a1407ec41101fb1ef407ec25901fb102c07ec26d01fb3c8407ec27501fb03f418940598106016207fcd3501ff1eec68e40fd8f4603f60418e8081f70ee408340e594ae039652c841481b7166456d40d788ba035e22280d79b5a035e12c80d787ce0d8a064ce7b06d902ee7cb8080815b1e94056cd050f8102960b2839480bf2b7402fc33500bf3a4c02fc26300bf368402fc46100bf0a2402fc48300bf159402fcd9b00bf117402fc47300bf137402fc65500bf1e9402fc66300bf025c02fce5500bf3a2402fc56b00bf13bc02fc25900bd028e3e88ada800f001c56f4095856e06a2049c54b01270254220408f8fb61d02044c60f159502062c9829a80ff12b414d407d87f20a6a038c4d70535018e1d28ad280bf196c1c040599d0e00aa028cd3904d5013e68280cc807f0ec433c4007959e001e003803f958600fe56a829c80771a74572402d94b229e2015c45f0521001e5678007800e0a8a013cad1004f1a6c0d54023808a008e32283068013016456e4007959e001e14e80078112001e00380098d1a2b2a003c165000f0224003c68d000f1564003c089000f001c004cad1001320042dc40078112001e3b0800780e2001e2ac80078102001e56780078046001e01380078316001e56e80078176001e03f80078012001e003802b831200ae0e2802b83961a5a013c559004f0224013c023004f0204013c071004f0024013cacf004f02ec013c2b9004f009c015c0ad0057170c015c24b00570904015c5b900571a14015c80700570d54015c08b05cd009e01180278ab2009e11380278102009e0388027959e009e05d802780fe009e013802b885a00ae044802b804600ae219802b87ca00ae07d802b833600ae2dc802b857e00ae29b802b859200ae202802b875e1b1a013c559004f0224013c0270057201c2dc402781f6009e56d80279312009e56d80278102009e56780278176009e07d80278336009e01180278ab2009e0448027804e00ae56e802b8f9600ae455802b86ee00ae2dc802b8fce00ae1f6802b8c1200ae37e850c804f01c4013c559004f0204013c089004f03ec013cadb004f1a44013c67b004f2b3c013c0bb004f0ae4013c07f004f001c013c19b004f008c013c02700570444015c24b00570904015c5b9005700ac016c9ef005b00b401dc40500770ebc53d402d95b600b622c802d85f200b61a3802d8c9a00b6564802d85f600b63a4802d8b2201f2015c17b09d9009e04480278d22009e33d802795b6009e040802780e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e4bf805382e2014e37680538dea014e37c805387ca014e22d8053832e014e17f8053937e014e4d5805386c2014e14880538bce014e1158053821e014e567805395b6014e56e805386de014e568805385a6014e11c80538116014e029807786ae01de1df80778b2a01de03b82c5876a0b1627a82c4832f2aec0cbc6f1032f1bb40cbca7b032f0ba40cbc2db032f065c3a4445b95be116e1bf8aca839f022c0e7c397039f073c56e4455959611561bf8ade88a7162c229c389011d11260f6844985660b72223ca79088f2e1c53d4443805a110e5c3821e887b0afc1cf443b85262b5221bc1bf15910bce23882f39cc20bca1f5cf0907d73c1c1f5c3eb086f2b7c21bc5f715cd032e56980cb8656032e0d280cb81960e7a217c65915a110b61bd8ade884f3c64015442395ba108e1cb8423937e142220fcae7083f1334338441d86f62b7a20cca5914f90cfe4da83ac864f0afc193c241064f0f1419f432587122b2218bc37f15bd02b619380ad815a0c9209dc13b06490a1618b832481130c9c0444047864e011a09ac1350649081e1938206847308e41924205864e081212bc2850649092e12b83248467092c19240ff864e03fa08bc327022d001e0038232837f06fc19240b9800e02e206ec00701b902f605e8324820f0c9c08341af835e0c920f8c32703e307c41924131864a04c6193813082af0c9c0ab40d7864e035a20ac6010649104e19387ba84270c9c1094367864e0d9a1bac37506491026193840888170c9c2404407800e1dca1fcc5e506490fb633a832487d31064192415382a60c92029c05306490f8e3ac832487bf001c2ec43dd8baa0c921edc71506490f5e3338324846f08dc192406980d20c921e7c64b06490f3630083248793104c192410182020c92186c30d06490f162e68324826f0c9c09b43bb864e0f6a13fc32704fd077e19381de84b70c9c12d43ad88260c921d2c13506490cae1958324871f0e3c192438d871a0c921c5c38b06490ca6003832886930d24192432386460c921d1c5b306490e862d68324845f08bc192439f800e14a21cec68306490e5e2df8324871316dc19243878cee0c921bfc67f06490dee342832486ef1994192436d96de0c921b4c5ff06490d8e2f7832486b7191c19243518c7e0c9219ac65d06490afe32483248483190c1924189864a06262198189959e06265738189853e0626149818995a60626528818986a2062617f8189803e06264df81899376062637f81898f26062615f81898b9e062656e818995be06263338189866a062617181898a4e06263418189922a0626120818983120d6e1c8835b87be0d6e1ec835b945a13fa120c32504832b6c120cad304832b3c120c1b5048309041adc20306b7050c1adc2a706ab0664288435195ce0d46567835185260d465698351853e0d461138351955a2b7a090c1210a4d0d2e3aa85c6868b0c941a2c1650eed0d0e1928343936e0d0e2df874082f705ec382418d8866063219fc3990d0d08fe14f823f893608fa01ec18500790cf6219833d80ae0cf636f811880130c94004c08b001316fc004411983de0462048c73115bd0236048808d811a0cf62198696866b098419ac4bb066b10cc19aca390a950cce0038333864a0cce05f8333884a0cce3b7852886632ab456f4327800e3252192c00715990c76238831d88220c7622e831d84b2367218dc4c500510c6616d86aa862f22c418bc8a7071d0c5659e83158a860c565698315844e2b9a189c293159d039e073834a860f283c1e84301959e0a4a17dc2c905f7133429b42f584d20bd61548d3484bf097c1e742f38f4a0dea177c2ef0729021e04180868573048c15ccaad0571081e68e820787ce1eea0f4c50703d31d8416e40f38d5206c2044c015011315b4044c36701130314044c21301130334044cd39011309e4044cda5011303cc044cd1d011334d4044c26301133684044c469011311d4044c4830113103c044c47d011311b4044c41101130964044cd9d0113118c044c47301131954044ce5901131214044c1a101130814044c1e9008f03cc023c411008f0964023c26d008f081c023c3e71b5901060208047808e022605880888277197430540ad827602b63dd80ad882202b612c80ad84da02b2173cad305cf2944173c22705cf1cec2a742e383de17ea169c74b05a7064c20e42c58d820c6211cc05b0473178c11cc5f1011d04861dc82388237048408d415b99f6056e18a8cfc82ab05540adc15b0c6107fe72a81fe847308e456d410182022b4a147c28f15c90826096820885870ebc53e42bf89760afe2588a7c8573294415cc45b05730bfc53d4249959e09261018248856f0684171424184822b3a072c0e515a10a8e1b48ae4845b001c2ed4115822a2b9a080c6cf020106fe172822c807b06fc5674023807a008a009c1ef00250a863d48ae6853b0b14572429b8b522b9208fc165023d010e02186508533098421e4291803e18b2104c13904110a36572828d877210e2055c3e7009d029e05380ab81561472142c5b7050b19843a040fd83b203f630980fc84fb059413ec26104fb18ec1ca42098bd608261048acc84bf269412f42659d0e0a5a130c46b15bd097e4d781aa84bb133c12ec4c104bb13e412ec76b00f903fe23080ff88c603fe6d680ff9b3603fe1f380ff81fe098a07dc0fb1595) (ReplayFast.packedGroup 6 0x8617f8021937e00864da802195ba0086010805386de014e0fa805380d6014a010c3e500432b6c010c98900432b94010c54b00430984010c6e7004313fc010c29f004326ac010c97500430aec010c9bb00430a4c010cad300430c0c010c4fb004326d4010c9bf00432b74010c2ff00430594010cadf00430084064c0530193141c064c73d019307a4064c2e50193048c064c223019314fc064c5270193009c064cae701932454064c34b01930e4c064c2a701930e44064c1130193060c064c90f0193163c1e140678526019e5698067853e019e079806780ce032656d80c98ea613ea033c29300cf2b4c033c0f300cf0a7c033c0c900cf019c081cae502071d4c16d40c982be29da035c6b500d72b24035c9bf00d7136c035cadd00d725cc035c97500d72b94035c22900d72b2c035c37f15bd019e149806795a6019e14f806780ce01ae4b9806b946e01ae3bc8a7e80cf2b7c033c1e50749014e149805395a6014e14f805380ce014e03580539592014e02980c994ee032614980c995a6032603380c9805e032603580c99592032602980c987ca03261c580c995ba032617c80c9804203264d580c9936a0326064810395b6040e312810389f6040e0f7810383aa040e34b810395be040e24d8ae681932b94064c4ff0193152c064c29f019326d4064c38b01932b74064cf97019333f4064c29301932b4c064c2a9019310b4064ce0d0193374c064cd4301933eac064c38301930b8c064c3b901930ecc064c6bb0193344c064c62501932b2c064cc6101932b7c064cf190193126c064c23f01930b0c064cae701930204064c75701930fd4064c53d019336ac064cd9301933c1c098406b871601ae56e806b871201ae1d6806b867e01ae34f806b92ea01ae2d8806b95b601ae565806b85c6114a029c15f00a70a7c029c38b00a72b74029c02f00a72b94029c06700a70084029c29300a72b4c029c3e500a70be4029c05300d726ac035c9b500d729a4035c6e700d701ac064cadb01931894064c4fb019307bc064c79301930754064c69701932b7c064c21501930d14064c22307b101ae1f2806b805e01ae572806b8a9601ae1dc806b959601ae1bf8ade80a70e2c029cadd00a72b94029c05300d71d24035c0f300d715cc035c72100d718cc035c4fb00d705bc035cadb00d70e0c035ca7b00d70b34035c3af00d71fac035ca5100d71f9c035c4e701ed019e0298067805e019e572806785fe019e14f80678526019e3a4806795a6019e390806794ee019e53d80678976019e0af8067896a019e3f5806794a2019e3f380678dce019e5738067899a03da017c053005f25fc017c973005f00bc02ec2930b0900be029802f804200be1c4802f872e00be045802f931200be56d802f959200be56e802f85d600be1b7802f87ca00be02e802f80d600be0178067816e019e03380c98782090a033c97300cf25fc033c2ff019100be4c4802f95b600be564802f95ba00be175802f930a00be1b7802f87ca00be02e802f864200be4b9802f92fe00be0178067830a019e0c7806780ce040e17f80c880cf0d5c033c06709510176030805d80ba1c3a029c42d15a900860108053832e014e029810395ca040e1f2810395be040e0b881038daa040e081819d89fe067625a819d833a06b656781ad883a06b656a81ad852206b611d8210820705c4081c1050207040c0d6c6f1035b014c0d6cae5035b00840d6cad1035b2b7c0d6c6ed035b1bd40d6c6f9035b13340d6cae7035b2ab40d6c1ad037b06f4135c08f04d70cd4135cacf04d708fc135c29304d329a42a841bd8de206f61748170835b0dec56a417180a605c65728171832e05c6010817195a205c656f817182e206b61f281ad8bce06b60ce81ad82be06b625a81ad899a06b61698ae6833b2b440cecae5033b29dc0ceca79033b1b4c0cecaad033b0ebc0cecad5033b2b9c0cec34b033b13340cec4ff033b0ab40cec467033b2b3c0cec211033b012c0cec1ad037903262b980c986022b4a010c1970043014c010c17100431b44010c5e700430b14010cacb00432b3c010c0c900432b94010c6f100431bb4010c6f500431be4010c3e5004329ec010c72b00430a34010c02115b5032602980c995ca032620e80c99c1a032616280c99596032637c80c99a2603261f380c9842e032603480c986ce032668280c99a36032669d80c984d6032620780c982e203260cb80c98da203262f380c98db6032636b80c99f5603267cb80c98de2032637680c98dea032656f80c99e32032655680c9957e032657380c98102032619180c98772032656d80c99cbe03264c080c989f6032622680c98042032669a80c994f2032613480c9896a03266d280c99b26032626680c99b3e03266d580c988d2032623080c98516032614480c988da032624180c98aca03266a180c98716032604780c98e9203262b980c99d2603261d080c9874603260ce80c99baa03261b280c88647065c191c6f906471bc4191c05306472b94191c2c506472b2c191c17106471b44191c5e706471bb4191c6f5064710fc191ca7906470e2c191cadd06470f24191c0210f090b4e5568246858b0dfc56f4197885a065e56a8197853e2b3a087cae7021f0f64087cb830a7501de1f3842e80a72b7c029c32300a7014c03bcacf053d014e378805395be014e19180539312)) (q (ReplayFast.packedGroup 6 0x11b4011cda1004711a4011c4750047120c011c1a100473964011c48500470004011cd930047008c035cdab00d71904035c41f00d7139c035c39b00d71334035c0c500d70ec4035c3b900d712dc035c40500d70814035cadb00d7397c035cf1900d70754035c47100d702f4035c5e700d71e94035cac900d70de4035c1eb00d707fc035c1a700d7393c035cf0900d702bc035ce6900d70fcc035c04d02dd008e006802395ca008e20e802395aa008e06480238056008e096802395be008e1618023847e008e0b3802395a6008e6c980239c1a008e6e98023879e008e0f780239a26008e63180239596008e0bf802394ee008e4dd80238c62008e6a180238552008e083802388e6008e32a8023842e008e35780239a72008e13c80239b4a008e034802386ce008e68280239a36008e69a802384c6008e6d0802388d2008e23a80238906008e0d08023881e008e23e802388da008e72c8023890a008e00080239f2e008e7d580238936008e03e80238982008e040802395ce008e166802383ae008e0f6802383e6008e18580239d26008e56e80239e32008e1ea80238f4a008e0ff80239d16008e2778023804601ae05e806b959201ae0c1806b818201ae07d806b9cbe01ae02c806b846201ae028806b83aa0a8202cc10700b311cc02cc65500b307fc02cc3eb00b3191402cc20b00b3006c02cc1df00b304dc02c402395ca008e20e80239c1a008e6e9802395a6008e1e7802398c6008e56580238552008e083802388e6008e32a802387aa008e3d280239caa008e10b80238d5e008e69c802384f2008e6d280239a6a008e13180239b42008e234802388ea008e24180238342008e207802388fa008e23680239cb2008e24280238002008e7cb802395b6008e011806b877201ae6e9806b842e01ae357806b95a601ae154806b9a7201ae13c806b9b4a01ae69a806b84c601ae6d0806b88d201ae23a806b890601ae207806b88fa01ae236806b879e01ae631806b959601ae083806b88e601ae32a806b9cb201ae242806b834201ae749806b95ba01ae1ea806b8f4a01ae0ff806b834e01ae176806b816201ae062806b821a01ae209806b81a601ae06a806b882201ae035807e805700ac0afcacb02bf0dfc56f40df95aa0a4a015c00d00572b94015c41d00572b54015c0c90057350c015c1ef0057344c015c17f005729dc015c9bb005718c4015c21700571abc015c40f005729f4015c165005707b4015c1f300573834015cf970057141c015c30b00573a4c015cadd00573eac015cadf00573c64015c37f0057318c015c1670057126c015c23f00572b4c015cdd300572b9c015c07d00570204015c06900570f3c015c2a900571064015c4c100570d9c015c107005734e4015c085005711cc015c27900571024015c0c500571954015cda50057098c015c47d00573684015c46d005711a4015c4750057120c015c1a100573964015c48500570004015c02b01bf037c0afcac902bf0e240afc69f02bf1d2c0afc3df02bf1fc40afc13d02bf1afc0afc39f02bf02440afce5302bf02fc0afc51f02bf364c0afc70502bf08140afc97505e5037e4dd80df85be037e312822880572b94015c41d00573834015cc630057041c015c47300571954015c0c500571ad4015c4db00572b24015cd93005708a4015c0c1005703ec015c20500570de4015ce5f005711c4015ce5300571e94015ce6d005707ac015ce4f00573a2c015cf0700573c24015c7c3005739a4015c4ef00570fc4015c3f300570584015ce8700570044015cdab005704dc01540c9936a29da042c4e1010b0214064c78915a1003600680c9936a29da006cadf001b0dfc006402f935600be4dd802f86c200be01780c98eea12f2006ca77001b26ac006c9bb001b0324006c15f001b141c006c2d5001b003406fc36101bf2b3c06fc2df01bf00bc06fc4bd01bf0af406fca1701bf0984525402f8df600ba006c0c9001b0b5c006ce0d001b2b7c006c15f001b29dc006cacb001b05c4006cacf001b059c006cdd3001b26ec006c9ab001b18c4006cd13001b318c006cad3001b0aa4006cd43001b0f3c006c107001b11cc006c655001b36b4006ca7d001b2b44006c641001b1024006c263001b0314006c413001b1044006c259001b3674006c45d001b11c4006c7a5001b07fc006c217001b1abc006c26f001b0d9c006cd05001b346c006cd3b001b09e4006cda5001b1194006c475001b120c006c40f001b0a2c006c46d001b3964006c485001b0684006cf95001b3eac006c49b001b0204006cae7001b0b54006cf19001b07b4006c1f3001b0c2c006ce93001b2b74006cd93001b07c4006c26d001b3c1c006cf09001b0fac006c275001b0fbc006c3f3001b1094006c083001b0384006c635001b037c006c111001b0434006c00d032f0a641af4171847e2b3a0b7c63501c1057e0f780c88247095c5644103805e2b3a075c39701d503262168ad480d71784041406795ce019e26680678b3e042a029caad15bd0086149802195a6008614f80218042014e03380538a0e014e5ba80538eca014e56f805387ca014e53b805394f6014e0af805394ae014e528805395ce014e029806b8b620e92029c30300a706ac029c67300a7092c029c1d500a70e5c029cac900a72b74029c2e500a715a4029c69700a7121c17c402187ca) (ReplayFast.packedGroup 6 0x661188402802f2b3c008ca77001b2b7c006c023001b0034008cae709350036011800d801a0046008801786960d12008cf19002310b4008ce0d0023008c008c02b00232b94008c00d002310ec008cdd30023350c008cad300230aa4008c0150023103c008c9ab002326ec008c63100230f3c008c56d00230d9c008c04f002334e4008c27900233694008c47d002311b4008cd0500233e5c008cfab0023173c008c07d00231304008c30b00232b74008c2ff002326d4008c3830023397c008cadb00233a4c008cdab00231194008c4750023120c008c5650023004400bc271002f15c400bc4a5002f344c00bc479002f0d0400bcd1b002f075400bcd35002f179c00bc263002f0de400bcda1002f395c00bc461002f39c400bc473002f000400bc655002f394c00bce6d002f005c00cc12f003302f400cc13500332b2400cc01d0033030400cc185003300a400cc4130033104400cc2590033367400cc45d003311c400cc7a5003307ac00cce4f00333c1c00ccf0900331e5c00cce6900330fcc00cc54700330064017c0e1005f0b74017c033005f05ac017c04d0c69005e6d580179e32005e01580179f2e005e7d5801795ca005e2168017801a005e21d801795a6005e2e7801780fa005e2608017879e005e2b6801786ce005e15480179ba6005e185801795ba005e17f8017936a005e1c180179356005e4dd80179c1a005e6a1801786fe005e1a280179596005e034801780a2364a008c00d00230d14008c2cb002336ac008c9bb002326ac008c023002300ac008cae5002310b4008c00d002310ec008cad30023173c008c00b00230b7c008cf9700233eac008c07d00231304008c9b500230204008c41900230c2c008cadd00230bfc008c38300232b6c008c6310023088c008c2cf00230ad4008c2b3002300bc008cd930023149c008c011002f237c00bc399002f0cac00b40699e0e01a63e180698a860a3a017cdab005f26ec017c9ab005f008c017c02b005f2b94017c42d005f0034017c43b005f2b4c017c5cf005f002c017c2df005f3e5c017cfab005f01f4017c4c1005f26d4017c081005f1064017ca7d005f18c4017c2ff005f0c2c017cd93005f0044017c153005f005c017c147005f05240d2401795a6005e3c080178172005e39d8552802310b4008ce0d002310ec008cdd30023350c008cad300230aa4008c01500230f3c008c56d00230d9c008c04f002334e4008c27900233694008c465002311d4008c4830023367c008c461002311cc008c65500230684008cadd00230dac008c37300232b94008c3830023397c008c40f002311f4008c46d00231594008cf1900233414008cadb00233a4c008c1d7002302f4008c13500232b24008c011002f0dfc00bc0c1002f060c00bc029002f318c00bc413002f081c00bcd35002f0f5400bc263002f1e9400bcd9b002f07fc00bc45d002f3a2c00bc4ef002f005c017cd13005f10cc017c187005f0634017c6a1005f06cc0d340179cbe005e21680179c1a005e6e980179a86005e00a8017881e005e5698017879e005e2b6801786ce005e02780179a72005e13c80179b4a005e23e801788da005e232801788ea005e24180178aca005e6cf801788c2005e23980178caa005e0d080178002005e72c801780b2005a015c023005726ac015c9bb00570034015c30b00572b74015c02b005f0b2c017c36f005f0a4c017cadf005f2b6c017cad3005f126c017c989005f23c4017c419005f29f4017c2c3005f2b9c017c2c7005f0d14017c39d005f0e1c017c223005f01ec017c435005f2b44017c3a7005f1e84017c5ab005f0b24017ca17005f0aec017c5e7005f0c0c017c3dd005f018c017c1d5005f1714017c77f005f02f4017c335005f0d6c017c523005f2b24017c05d005f02cc017c183005f1d74017c341005f2bac017c91d0a3100ae17f802b801a00ae210802b936a00ae17f802b804600ae006802b805600be39e802f805e01a65658069852601a65698069883201a62e7806995ce01a62508069894a01a656f806988ce01a60038069949601a61d38069801601a62bf8069942e1a92003c00700d305b4034c37d159100be1bf8ade8057008c015c00d00570c2c015cadd005700ac017cacb005f2b7c017c9b5005f26ac017c2ff005f23dc017c55d005f292c017c271005f0e0c017c0db0e3500ae4da802b804600ae4d5802b937600ae17f802b885a00ae006802b861600ae56e802b805600be569802f8b9e00be0178069874e01a630f806995b601a62fd8069875601a656880698b8e01a60b682dc805f008c017c9b5005f0bfc017c00d005f0c2c017cadd005f09c4017c00b005f0e0c017c02f00d3197c56d402b8526008e2168ad4801b2b3c006c165001b2b7c006c37f001b2b7c006c00d00472b94011c41d00472b54011c0c90047350c011c1ef0047344c011c02b004705fc011ca77004726ec011c6310047085c011c6af0047103c011c2c30047075c011c1ed004707cc011ce0d00473e5c011c30b00473a4c011cadd00473eac011cacb0047318c011c16700470b34011c49b004708fc011cad30047374c011cae7004701f4011c081004701a4011c3cf00470aa4011c4c100470d9c011cd390047041c011cd05004709e4011c4730047346c011cda500471954011cd35004711f4011c2630047))) (q (q (ReplayFast.packedGroup 6 0x44e1ea81138f4a044e170811383ba044e1238113822e044e089831a82932b3c0a4c42d0293364c0a4cd4302930aa40a4c9ef029312ec0a4cae7029310f40a4c0bf029305940a4c36d029306d40a4cacb0293318c0a4c19102933c640a4cad502930a4c0a4c9b502933db40a4c9ab029318c40a4ce0d029304fc0a4c12d029302440a4c20902930b740a4c1e9029307bc0a4c05d0293344c0a4c15d0293055c3014147959e051e573814781b6051e216814795aa051e4f781479552051e52f8147857e051e14981478a9e051e38c8147878e051e4878ade826b2b3c09ac42d026b2b5414f411d800a0476096811d818204761928332801b2b3c006c42d001b0034009cad505250036567800d885a0036706800d9b2600366a1800d85520036104800d8ada00361b3800d80260036390800d826a0036572800d888600364dd800d8c620036027800d9a72003613c800d9b3e0036682800d95aa003615f800d8e7600361cf800d86da0036565800d8c820036631800d818a003607f800d855e00364da800d82ca003616e800d83de0036069800d850e003632a800d9ba60036238800d8f4a00360ff800d802a00366d1800d88d20036144800d83ce00360d0800d801e003623e800d88da0036011800d9a260036209800d8822003612c800d83e60036224800d817e003638c800d85b600362f3800d8e6a003639c800d803e0036006811d94b204767d5811d9f2a0476016811d9d26047656e811d827e0476096811d8122047656f811d9e3204761c3811d873a047620d811d892a04766d6811d83e20476136811d8102047613a811d81de0476041811d8a4a0476293811d80fe047608e81479cf2051e1ac8147865e051e19d814780b6051e1ff8348826b2b3c09ac42d026b2b5414f401394b2004e5678013885a004e56a8013853e004e5678013885a004e70680139b26004e6a180138552004e00a80139b46004e00780139ba6004e23e801388da004e15f80138dd6004e6d6801388ca004e23a80138906004e01180138aa2004e2e5801395aa004e15780139f2a004e5728013805a004e749801395ba004e10480138ada004e1b38013827e004e09680138122004e7d580138022004e22180138976004e5c3801393de004e4da80139356004e7b680138c62004e1a68013809e004e68280139a72004e13c80139b3e004e230801388e6004e32a80138342004e07d80138322004e0108013802604d6565813598c604d63208135818a04d60648135882604d61ea81358f4a04d60ff81359caa04d6745813589de04d60b2813585ba04d6224813583d204d60f7813583e604d63a581359a2604d61c48135882204d6564813584b204d60c78135830a04d61368135813604d613a8135810604d61a781358e9e04d626081358f6204d61fd8135840204d678c838080270644009c42d00272b54009c2af00270594009c2dd002707a4009c1ef0027004c09ac70d026b1aac09ac637026b0bec11e40fb95aa03ee4d580fb959e03ee00280fb836a03ee05f80fb804203ee21e80fb82ca03ee39e80fb871203ee39f80fb85ba03ee56480fb83de03ee05b80fb80e603ee115870c81c32ae400b40db9552005a05dcfab01772afc05dcabb01772ab405d40d5857e0e7a016c0d5005b00b406dc42d15a900b601680db95a60c4a016c2bf005b00b456740d581aa036e2168ad481ab0a7c56740d39a260812064cd1b01933474064cd130193068c209402d95be00b64df802d880e00b6194802d82ca00b61bd802d817e00b656a802d819200b601680d395a60a4a016c9bf005b0e5c016c21f005b00b4069caad01a712ec069cae701a706d4069c2af01a70644069c1e90e81032656580c9800a032610180c983ee03260fd80c987d2032611780c995a603263f380c98886032602680c995ca032657380c9808603260b0819e817312c457240ab802a02ae6d180ab801e02ae2b680ab86ce02ae05580b99a7202e613c80b99b3e02e623480b9851602e623680b988ea02e624180b9804602e60d080b9800202e668280b9805202e610380b99a6a02e613180b99b3602e624b80b98e9a02e613f80b9889e02e612c878281670594059c0b301731c1405cc433017307bc05cc42d01730b7405cc2d10173088c05ccad301730cac05cc33701732b3c05cc0110173080c05cc4bb017302e4064c3cd01931d04064c447019306d4064c389019301b4064c0c901a72b24069cad101a702dc069c78107f9032615780c995ce03260268ade81730a4438840b382ca02ce20e80b3816602e605c80c9865603260c08ad281732b3c05cc011017312ec05cc0b9019307bc064c1cb0193060403440b9832202e616e80b985a202e611180b98dd602e639b822c81672b3c059c41d01670594059c0df01672b4c059c32b016702cc029cacf00a72b44029cacb00a70044029c4bb00a70644029c6b500a72b24029c0c100a706d4029c04300a70ac4029c5cb00a71ce4029c44700a729ec029c053054502ce1bf8ade80230044058c01f14f101ae51c806b947a0042034cad300d31c84034ca570dd501365568a7a8063346c69d402f9a7209e2015c50700571d84168402580620096012803280471214011c56500471a3c72b4019834200660ff80199d160066749801989de006656e80199caa00660ec80198c26) (ReplayFast.packedGroup 6 0x1b656780de80ab2b3c02ac04900ab2b2402ac38900ab003402ac4b900ab035402ac0bf00ab0d8c02ac16500ab2b2c02ac3b700ab0a3c02ac10d00ab0e5402ac11f00ab086402ac25100ab070402ac1c700ab07a402ac191011d01260068049959e012625c8049885a012656a8049802601267d580499c1a01266a180499b2601260078049805a0126749804995ba012610480498ada01261b38049827e01260968049812201260688049860201262cf804995be012678c804995a601266e980498552012652c8049802a012600880498ee201266d180499eda012623e804983060126236804980920156194805581aa0156565805598c601560b280558c8201561db805584520156062805585b201562aa8055887e01561098055819201560698055819a015669d805585ea015623880559b3e01563d2805588d2015607f805588ea015623980558906015632a80558046015602a806d81de01b6556806d80da024e7cb809382c2024e049809d80e201ce17084c080db0594036cacf00db10b4036cad500db004c036c01100db0034036c12d00db04e4036ca2d00db17b4036c1e9016501560068055802601565678055805a015656e805595be0156216805595aa0156180805595a601560248055865201565658055876e015606a805582ca015611480558aaa0156068805585b201565738055855e01560b0805583d20156221805586c2002a024c02d00932b74024c00d00932b3c024cadf0093004c024c42d00932b54024c4b900930c04024cad300932964024c18300930afc024c0d10093167c024c2f7009304b4024c13f0093022c024c055009301b4024cae700931334024c32d00931014024c30900931494024c04900e7110c039c2fd0015012656e8049807601262718049813a012619c804980920d4a036cacf00db10b4036cad500db004c036c00d00db12e4036c30100db00b4036cadd00db2b7c036cad300db0afc036c05500db0e24036ce0d00db374c036cd9300db003c036cd4300db0aa4036c01500db368c036c47d00db11b4036ca5900db1dc4036c18300db3db4036c0d100db3eac036c20900db15b4036c36700db0134036caad00db26ec036c9ab00db1cec036c73f00db1cf4036c63100db1bac036c5cb00db08bc036c04f00db3414036cdad00db06d4036cd3900db1194036c02100db061c036c27900db11d4036cd9f00db120c036c46100db008c036c47300db1954036c11300db01b4039cf9700e71304039c07100e71334039c6050e1901b6567806d801a01b6068806d822e01b6565806d847201b61db81c480ab0abc02ac22300ab2b9c02acaad05cd010e216804395aa010e0098043800a010e0cf804380da010e564804380aa010e1578043854a010e111804395ce010e5698043857e010e021807386620b9a036cacf00db10b4036cad500db0e24036c04300db2b4c1494055959e0156216805595aa015602a806d95a60a4a02ac00d00ab134c02ac01300ab2b3c02ac42d00ab2b5402ac02d00ab2b7402ac2bf00ab296402ac01100ab12ec02ac4b500ab0c0402ac05500db26ec036c01f00db26ac036c18300db010c036c73b00db1cfc036c73d00db1bac036c5cb00db01cc036c60500db03ec036c1b90e19010e006804381aa010e05f804382ca010e1b6804280ab2b3c02ac42d00ab2b5402ac01300ab296402ac01100ab12ec02ac00d00ab134c02ac44300ab01b402ac44100ab015404fcadf013f0f6c04fc04d013f167c04fc09f0afd004e5678013885a004e56a829e801b2b3c006c42d001b0034009cad30025045e1bf8ade801b3e54006cae5001b003408bc071022f04d408bcfab022f130408bcacf022f10b408bce0d022f364c08bcd43022f0aa408bc015022f368c08bc00f022f082408bc56d022f0d9c08bc443022f26ac08bcae7022f036c08bc9ef022f18c408bc04f022f34e408bc279022f367c08bc469022f0a2c08bc46d022f051c08bc819022f36b408bc461022f0a2408bc483022f008c08bc81f022f207408bcd05022f26d408bcf6d022f12ec08bcad5022f0bfc08bca5f022f0afc08bc02d022f3a4c08bcadd022f04fc08bc12d022f024408bc139022f0a4c08bcdd3022f11cc08bc655022f068408bc001022f045c0a4c203029307e40a4c20d0293172c0a4c3ed02931c640a4c71f02931cec0a4c1dd029315f40a4c43d0293133c0a4c36d02932b2c0a4cc63029319040a4c0c5029303240a4c3d502931e940a4c1ff029339540a4ce8b02932b7c0a4cf1902930e740a4c2e1029318440a4c42b0b4d045e5678117885a045e70681179b26045e6a181178552045e10481178ada045e1b381178886045e4d5811795ce045e06d811793de045e3188117809e045e69c811784f2045e6cf8117828e045e40c81179b5a045e230811795aa045e14981179ba6045e23981178caa045e25d81179552045e00a81179b46045e007811788d2045e145811788da045e14481178906045e01181178446045e6828117936a045e7b681178292045e1c481178e76045e11781139592044e72c8113959e044e21681139c1a044e6a181139b26044e01681139d26044e56e8113827e044e09681138122044e104811395be044e78c811387b6044e0da81138b3e044e0c78113830e044e33581139a26044e26781139a36)) (q (ReplayFast.packedGroup 6 0x1264f880498f02012629c80498c5201260888049872a012603780498c3a012606c8049876e177a015cad100572b3c015c41d00572b54015c6d100571b74015c29f0057005c015c9ef00571d6c0d54029959e00a6568802988aa00a605f8029818200a65648029871200a6014802b8dba00ae01580498d7a0eb2015cac900570e24015c6b500571074015cad5005707a4015c6ef00570a7c015c3e10057005c015c16300570a443394029959e00a603f8029883a00a656a802995a200a622a8029818200a65648029871200a635a8029817e00a62de80298e1200a6015802983d200a62c580298b2200a602d8029853e00a61118029802e00a656d8029809200a65168029877200a64f880298a7200a608480298c3a0f7a012cacf004b1074012cad5004b2b7c012c765004b0a4c012c29f004b2b4c012c0e1004b0114012c771004b0cfc012c9b5004b27bc012c9f1004b28b4012c3af004b2964012cac9004b1de4012c08b004b2b44012c6dd004b01cc012cacb004b0304012c765004b2b3c012c41d004b2b54012c29f004b0cfc012cac9004b01fc012c293004b2b4c012cadf004b1dc4012ca57004b0114012c9b5004b0384012c9ef004b0ebc012c08b004b2b44012c06d004b00a4012ca59004b28b4012c9f1004b1de4012c6dd004b01cc012c025011f04cc047c203011f14ac047c2770221022e56a808b95ce022e272808b899a022e16e808b89260ab2012cacf004b1074012cad5004b2b7c012c293004b2b4c012c29f004b0114012cae7004b1d94012c9b5004b03cc012c33f004b2b24012c771004b295c012c0e1004b27bc012c07f004b0d0c012c14b004b1c14012c70d004b0c64012c5f5004b2b74012c08b004b00a4012c435004b0b7c012c18b004b27b4012c4fd004b0b74012cad1004b0834012c025011f127c047c499011f1274047c371011f2b6c047c31f011f073c0f0407f959e01fe20e807f95aa01fe51b807f947601fe00b829e80e7049c039cb7707a501b63b2817a80c30184036c52d00db14e4036c7eb00db189c036c69300db0b0419240618dba01863798061867a048a02ac01f00ab125402ac62b002d01265698049827e012609c8049825a012621e80498e6606ba023c641008f03a4568404594a21dc2021cae700870694021c0ef060d010652c8010805b2b2c016c05b005b13dc016c3bd018500a62ce802980c22b6a009caab002726d453d40118162005a006ce8b001b13bc006ce87001b1ef4006c2ab001b3c84006ce81001b01fc006c7a3001b01c4006c4c7001b07442604005885a0016002800d80da2b4a002c165000b2b3c002c049000b010c002c045000b0034002c005002302fc008c0b700230c9406a400d959e0036216800d9c1a00366c9800d9a860036154800d802a00366d1800d801e003656a800d80920036021800d83f60036009800d94b20036008800d89760036149800d9ba6003623e800d88da003600680299f5600a601680299d2600a656e8029841200a62b6802986ce00a609f8029825a00a60488029836a00a60208029959200a600d80298b3e00a60c78029830e00a601480479a26011e06980478426011e0648047881a011e23880479a76011e17a80478f4a011e6cf804788d2011e07f804788ea011e23980478906011e32a80478046011e02380558eca01560f4805580aa01ce7b68073855e01ce11180739e3601ce0388073828e01ce7cb8073882e01ca023cadf008f2b3c023c42d008f3834023cd93008f350c023c2a9008f0054023cda3008f003c023cad5008f0124023c043008f07ec023c013008f2964023c011008f12ec023c293008f374c023c47d008f11b4023c209008f15b4023c367008f06d4023c041008f2b24023c187008f344c023c40d008f006c023c029008f084c023c0c9008f34ec023c2f5008f367c023c469008f11d4023c483008f008c023c0ff008f11cc023c655008f0684023c001008f034c023c471008f1e94023ce55008f0644023c005008f0284023c02d008f3a4c023c13f008f04b4023c091008f0dfc023cacb008f318c023c0af008f011c047c05b011f09d4047cf19011f0264047c0bb011f00843824041959e01060248041808601060fd8041885a010656a80418026010652c80418022010625d8041836a01060c88041801a010600280418712010606a804186c6010656580418082023e27a808f84c2023e1dc808f8222023e56f808f95b6023e02d808f870e023e1ce808f80aa023e119808f8e96023e3a0808f8326023e38c808f8332023e27d808f8146023e0e4808f914e0d6202acacf00ab10b402acad500ab004c02aca5900ab0a4c02ac12d00ab04e402ac13f00ab07a402ac2af00ab088c02acae700ab06bc02ac735009901265678049885a012656a8049801a01260098049825a012609c804980920156564805587120156036805595a6015606a8055817e01561b1805582ca01565658055876e015602a808f94b2023e08f808f95ce023e008808f855e023e21f808f83d202ca02ac01300ab2b3c02ac04900ab2b2402ac38900ab10b402acad500ab003402ac06d00ab2b4c02ac16500ab035402ac0bf00ab04b402ac13900ab04fc02aca4f00ab004402ac055011f110c047ca37011f1ad4047c51f011f1cb4047c0b3011f1c04047c735035d) (ReplayFast.packedGroup 6 0x11a4033c47500cf120c033c02300cf089c033c9bf00cf3a4c033cadd00cf2944033c01300cf3db4033cacf00cf0304033c16500cf3eac033c74b00cf040c033c33500cf019c035c2e700d71544035cad100d736b4035c22300d71c04035c20300d71904035c59f00d71184035c1f300d707b4035c1ef00d706d4035c0c500d711cc035cd1300d7063c035c04300d7104c035c65500d719ac035c09b00d70f54035c41100d70684035c56700d73a24035c7a500d70964035c4ef00d707fc035c26d00d73a14035c27500d71ef4035c08300d70aac035ce8100d71e8c035c4c700d73c8c035c35d00d73c6412e4067970e019e00580679422019e31e806784fa14da003c02d000f0594003c37d000f0c94003403f807e2b92030cf9500c3002c7cb405b87d6025a029c16500a70ddc029c1e90e8100be357802f9b4600be232802f88ea00be144802f9baa00be230802f855200be0178d9e809303b40cf404384260322018c42d1c1900b62168ad480572b94015c57f012900a613f80298b6a0222013c9f101b5009620680258d5e00966d1802588ca009623480259b5a00966cf802587ce009613c80259a0a00c2005c16500172b7c005cacf00171074005c00b004b2aec012cad5004b16bc012c1ef004b005c012c06b004b0b74012c2d1004b27bc012c9f1004b28b4012c223004b2b4c012c37f004b1d6c012cacb004b0094013c771004f26d4013ca59004f01ec013cad1004f10d4013c061004f1ba40904025959e009620e802595aa0096005802583de0096168802595be009655d80258b5e009600b802586fe0096565802585ba0096516802593e20096012802795a6009e20e802795aa009e111802795ce009e0c480278bd2009e5288027823a009e09e80278482009e17380ca804b2b3c012c41d004b2b54012c00b004b07bc012c2dd004b16bc012cadf004b2aec012c2d1004b2b4c012c75b004b005c012c9ef004b10d4012c37f004b2b2c012c223004b28b4012c4bb004b27c4012c07f004b0abc012cad1004b009c012c0f7004b038c012c539004b0914012c02500532b74014c397005326fc014c44700531fac349402583ba00962198025883a009656a802583de00961728025811a009623d8025889600962908025836a00960a68025823a0692005cadf00172aec005cacf00171074005cad50017002c012cad30525002e567800b883a002e56a800b853e002e00b800b8056002e005802594d200963f88025866a1a4a005cacf00171074005cad500170a7c005c017001727c4005c02b00170cac005c24100172b7c005c75b001727bc005ca2d001701ac005c0290017111c005c02500170a44005c2df001708ac005c1e90017002c016c0ef005b0c5c016c335005b2b2c016c6bd005b05f4016c177005b1474016c0e707a100965678025883a009656a8025853e00962238025937e009656e802585fe009600b802593e200960158025865600960ed80258eb600965168025897600960358025804a00b6014802d81be00b6002802d80fe00b6383802d8ab600b6021802d855e00b60f4802d8b7a00b6386802d959200b6099802d857600b60c1802d841e00b6101802d83f200b61a0802d8a6600b635d802d95b600b62cc802d805a0126427804980ce012654b852080870cac021c24100870d6c021c35100872b7c021cae700870c34021c043009303bc024c5270093029c024c39d023500ae567802b883a00ae56a802b853e00ae3ad802b802e00ae4f7802b945a00ae014802b81be00ae03f802b809200ae223802b8056014e111805383d2014e02d80538016014e40f805380a601b6036806f8e1a01be2ad806f8b9604ca036cadf00db111c036c01700db27bc036ca2d00db1074036cad500db01b4037c55100df172c037c10500df04cc037c24700df1d2c037c17700df195c11b406d8e3e01b6181806d832a01b6370806d87a201b61ce811480a700a4029cacf00a71074029cad500a7037c029c29f00a7005c029ca2d00a727bc029cadf00a71d6c029c04900a700ac029c44700a701fc029c05b00a7002c029c81f00a7088c029c1e900a701ac029c4cd00a72a64029c52700a702d4029c37f00a72b2c029c05300db08e4036c70d00db1c14036c6ab00db02a4036c23b00db083c036c5cb00db0e54036c6f700db0ee4036c8a715b5016e3e4805b8ab61baa024cacf00931074024cad500930a7c024c017009312ec024cadf009300a4024c3af009329a4024ca51009301ec024cae7009307a4024c2dd00931334024c3ad00930ab4024cac900931224024c48d00930f6c024c59f00931014024c18300930bc4024c18f00930d1c024cadd00932b6c024c83b009322ac211402b95be00ae03f802b959e00ae20e802b95aa00ae223802b8b9200ae2a7802b826600ae39a802b860600ae2ad802b8d5600ae36e802b82ee00ae148802b8316043a014c07f00532b3c014c41d00532b54014c455005300a4015c02b00931c1c024c04900b71c3402dc13300b70a7c02dcacf00b7080c02dc05b00db2b44036c01700db28b4036c9f100db14ac036c62900db0444036c2ef00db1874036c61507f90126567804980fe012620e804995aa0126568804988aa012601580498e0e012602d8049805201260f48049853e01261118049802e01263378049945a)))) (q (q (q (ReplayFast.packedGroup 6 0x21e4ff808795b6021e01680878882021e27180878aea021e2a2808795a2021e1d48087836e021e0f480659032019616f806582d20196382806582ea019642a80658322019639f80658e7201960e98065850a08b2030c07300c33eac030c07100c30344030c05700c312ec030c03300c32b2c030c0c300c32b4c030ca5100c30794030cadf00c32ab4030ca7b00c30084030c06100cb04d4032c81900cb18ac032c1fd00cb287c032c17300cb17a4032c14100cb050c032c92b0a2d018606180619ba601865698061879e018604580619a86018601680619a260186039806180ae01866c98061804a018603f806185520186019806198c60186565806195be018655680618eb60186528806194f601864dd80618c620186083806180f201860d080619a0a018668d8061937e0186749806195ba01862fb80619e32018625d8061802601860f280619cbe01867b6806195a201866d6806181fe0186320806187aa0186267806181ce018633580618afa01860ff80618062018618880619d160186056806181a6021a024c03300932b2c024cad100930584024c09d0091015e00b805797160042019c37f15bd00c604a803188b20be2016c02d00632b2c018c37f15bd00b656f802d806200b605c802d897600b604d802d814e00b6112802d844200b6016803395b600ce093803380ca00ce04b80a4805b005c016c01f005b0044016c075005b02cc016caad005b2b9c016c117005b2b4c016c02d00672b24019c0570067043c019c03300c32b74030c39700c304a4030c69300c31fac030c8ab00c30184065c7e70197108c065c345019720dc065c10d01c900ce01980cb80721a5a016c02d0197005c065c01f01970044065c0b301971ad4065c389019702f4065c3ad01970f7c065c74301971bcc065c7e701971fac065c345019704340a74031816600c609b8031813600c6140803189fe00c601880cb82ca032e08a80cb8276032e0658ac882772b6c09dcadf0277030c09dcad3027706fc09dc3890277164409dc5bb027714fc09dcae702772ab409dc2b90277149c09dc02102770ea409dc90f0277245409dc83f07bd032e08a80cb81aa032e16480cb830e032e06080cb80ae032e08780cb849e032e56880cb839a032e36f852c806301cc018cadf006304dc018cadb0063026c018c4ff00630b24018c2810063030c018cad300632afc018c765006326d4018c771006300c4065c375019722bc065c4fd0197149c065c16501970e1c065c39d019704ec065c34501971054065c3ad0197032c09ec125027b035409ecac9027b2b4409ec0c1027b015c09ec10f027b073409ec111027b1b7c09ec553027b14c409ec61b0ded04e61c483de826f049c0ac413595a604d612081358f02146a099c01b011104c635c839e82530e5c094c6b9080d049e1bf8ade82471034091c5b50d5904863b283ac823703540f44119819a046607387ac80c3188456e4041939a01064e381aa80630f94018c98700630a3456d4029806200a2016c041005901660188058801b018400640ab806202aa00cc03100310046008802c804300840164117885a10ea02ec05d0059045621682dc822700b4089c42d0891043e08c802c821b0d2c01640ad806202b2044c0310111042618a802c81fb00c407e405180620142081c42d02cd03fe01881f081f700c409840f78062055a074c0610251017e018805e8103018404040e780621e92071c0310815038622b802c803f007c01640df885a17f206cc5d100590356111802c81a700c409b40d180c21302066c03104e9032e272802c819307cc01640c3852600b205fc2cd005902de157802c816b10b416e40b383de00b2005c00b0a6d02c60058514815f002c18740a989722b92053c4b715c9028e2658ae481430ec4572409f89d62b9204ec4cd15c9026e2198ae481330edc572409787722b9204ac42915c900261c48008812700c4049c47d08d9023e018808f8abe11b2046c26f06cd022e2b6836680ff00c4259407b80621ed203cc0310e4d01d655f801680e70a7c016406f80ea01be1e5806f80f2155a036c3970ce501ae1c486d8805f00b4017c031005f0184017c56d005f0d9c017c1ef005f344c017c40d005f36b4017c02f00d7120c035cad100d71904035c0c500d734e4035c27900d7367c035c21300d703fc035c0d300d70a1c035c65500d70684035c04300d70f54035c7a500d707fc035ce8b00d7374c035cae500d70554035c37900d7104c035c15700d7393c035c41100d739a4035c25900d73a1c035c26d00d70a5c035c27500d71144035c45f00d70a0c035c29500d709ec035c56b00d70aac035c4c100d73c84035c07100d70974035c4cd00d73db4035c49d09fd019e018850080ab00b402ac16500ab2b4c02aca5100ab036c02acb8700ab1d6c02ac22700ab01ac02acacf00ab0df402ac02700ab002c02ac06700ab141c02ac1e900ab1c0402ac54f00ab0154036c62f061901ae06d806b959e01ae1be806b970e01ae005806b85360aea033c02d00cf00c4033c06100cf0dfc033cc6300cf17dc033c0db00cf364c033c00f00cf374c033cd2d00cf2e1c033c4bb00cf350c033c01500cf368c033c47d00cf11b4033cad300cf0f3c033c56d00cf0d9c033c9ef00cf1d6c033c63100cf013c033cd3900cf09e4033cd9f00cf) (ReplayFast.packedGroup 6 0x14e02180539a6a014e13180539b42014e230805380f2014e00a8053881e014e6d280538126014e232805380fe014e011805381fe014e1ea805382b6014a030cd9300c30184032c16500cb030c032cdd300cb350c032cad300cb0aa4032c01500cb103c032c02d00cb344c032c3cf00cb022c032c40d00cb34e4032c27900cb3694032c09300cb0f9c032cd0500cb346c032cd3500cb098c032cda100cb11a4032c07f00cb008c032c03300cb318c032cacb00cb041c032c07900cb0684032c00100cb01cc032cadf00cb2afc032c01f00cb004c032c3c900cb2b24032c02f00cb2b6c032c0f300cb3c64032c0bb00cb3eac032c00d00cb01f4032c0d100cb2b9c032c05700cb11c4032c0e700cb3954032c12b00cb07ac032c32b00cb03ac032c06900cb13ec032c2bb00cb1c14032c57500cb0264032c0a100cb011c032c133034d018656f8061925a3c2202bc08b00af0f9c02bcd0500af346c02bcd3500af098c02bcd9b00af117402bc0d700af06a46d5405381ce0ada017c033005f2b2c017c097005f059428240139e32004e039801395be004e55f80138176004e00f8013801a004e57380138186004e56980138552004e6e980139a86004e019801398c6004e5658013805a004e68980138a0e004e5ba8013802600be04b802f83ca00be218802f843a00be25d802f815200be112802f844200be14e802f802200be3e1802f808e00be004802f9b2600be568802f9b5600be098802f87ce00be07d802f80a600be0b2802f8a7e00be282843680273c64009c07300272b7c009cfab00270034009c07d00270344009cae70027030c009c02d002700cc009cc6300272b2c009c1650027397c009cadb00271d74009c7630027141c009cabf002702ec009cdd30027350c009cad300270aa4009c0150027103c009cd1300270f3c009c08b00271034009cd39002709e4009cda50027024c009c1e900270384009c0b700272b44009cdab00270f9c009c4650027041c009cd05002701fc009c0790027346c009c02300270684009c00100270e1c009c92d00273c24009c013005f364c017c0e3005f0f54017c60d005f039c017c1af005f113c017c71f0801004e04580139a0a004e68d80139a6a004e1318013802a004e2078013881a004e69c801384f2004e6d280138126004e232801380fe004e01180138342004e00080139cbe004e56d80138e9a004e24b8013889e004e062801381ce004e209831c801b0034009caad15bd0036019800d95960036061800d80e6003602b800d89760036569800d94a200360f2800d95b60036030800d80ca00360b2800d869a003672f800d9b260036154800d879e00366a1800d9f560036631800d805a0036113800d804200364dd800d84a60036505800d941200362b7800d81e2003656f800d9e32003600680138bee004e06a80138e02004e40c801383d2004e5688013805e004e1ce801389c6004e26d80138bce004e386801384c2004e3408100801b2b4c006ca51001b089c006c5f7001b374c006c3cf001b022c006cd13001b015c006cd93001b0094006c07f001b0aa4006c75b001b26ec006c631001b041c006c079001b0684006c9bf001b3a4c006c015001b103c006c40d001b34e4006c279001b3694006c093001b008c006c013001b12ec006cfab001b3c64006c387001b0e74006c06f001b0cac006c2bf001b0d6c006c327001b1d34006c085001b1a04006ce53001b0314006c24d001b39b4006c205001b39ec006c471001b019c006c00d010f039c2d1406f95a601be113806f937601be528806f866e01be2a7806f85ce01be38c806f838601be181806f833201be06e806f849201be4ee806f943e01be36e852080cb0594032c07300cb015c032c4bb00cb00cc032cacb00cb030c032cad300cb2944032c01300cb0794032c06100cb0504032c14300cb2b7c032caad00cb0084032c75b00cb29ec032c9ff00cb2b6c032cd9300cb350c032cfab00cb318c032c02d00cb3c64032c68100cb0194037c59700df161c037c06f010f0f5c043c527010f1444043c199010f2a54043ca99010f153c043c623010f0e3c043c75d03a501be019806f80e601be02b806f897601be565806f818601be569806f94a201be009806f83ca01be56d806f805a01be631806f9f5601be6a1806f9b2601be030806f828201be4ff806f828601be56f806f955a01be53d806f8eb601be010806f9e3201be340806f80ca01be2ce806f8b2201be564806f818201be088806f8b0e01be2cb806f810e01be089806f937e01be17f806f828a01be0eb806f807e01be165806f90be01be04d806f89fe01be04f806f817e01be064806f891a01be03780a59032029616f80a582d2029650f80a58a4202964ef80a5871e0296173839e80df2b74037c03300df2b2c037cad100df0124037c21b00dd019617f8065869a01960f28065875201960db806585960196032809f816a027e2a484a480cb0794032cadb00cb22c4032c5f700cb397c032cad300cb2944032c2a900cb0f3c032c50700cb019404fc02f013f136c04fc5e7013f0404385406580ca2b4a04dc09f01371504254408780e6021e02b80878976021e01980879596021e061808795a6021e528808783ca021e03080878282021e0a1808795be021e55680878042021e3ad808794f6)) (q (ReplayFast.packedGroup 6 0x24c00cc025003301fc00cc0230033068400cc0010033008400cc03f00331d6c00ccfab003301f400cc0d1003300d400cc0c70033026400cc01900570204015c02b0073021401cc60d0073036401cca5900730afc01cc091007326ec01cc6eb007307ac181402b9cbe00ae56d802b9d1600ae000802b9b2600ae154802b879e00ae062802b882600ae208802b84b200ae136802b819a00ae041802b8f4e00ae743802b9e0e00ae784802b812200ae14b802b884e00ae488802b923200ae228802b81a600ae09c802b86f200ae26a802b898a00ae2b0802b835600ae0b1802b925200ae08f802b92560ea200cc0730033004c00cc017003312ec00cc03300332b2c00cc02d0033344c00ccc6300333eac00cc0c300332b4c00ccdd30033003400ccd9300332b9c00cc03f0033012400cc3e700330f3c00cc08b0033350c00cc025003301fc00cc2a90033041c00cc057003301ec00cc1a1003311c400cc0e7003307fc00cce550033000c00cc09d003336ac00cc34d0033079400ccadb0033397c00cc0350033026400cc4390033025400cc07d0033034400cc9b500331d9400cc1210033127400cc0d90033021400cc01900573c1c015c109068900661e78019811600666a18019804a006603f8019834200660ff80199d1600661548019818a006620980198822006612c801984da00660668019810600667438019852e00661a680199caa006600a8019881e006620680199a72006613c80199b4a00660498019804600663d380198ad60066141801988a20066069801986f2006600e801981d6006600c802a806b3a2c01ac2a9006b0f3c01ac08b006b341401acd1b006b34d401acd43006b005401ac40f006b103401acd39006b09e401acda5006b024c01ac025006b01fc01ac023006b01f401ac0d1006b2b9c01ac047006b1f0c01ac0c5006b104c01ac411006b096401ac26d006b033401ac083006b1e9c01ac0e9006b3a1c01ac56b006b26d401ac765006b048401ac297006b0a0c01ac451006b034c01ac379006b006c01ac0eb006b017c0cf40038186000e56980038552000e6a18003805a000e68980038066000e63180039596000e1e7800380e6000e0098003802e000e024800387ce000e08380039b26000e02b800380f6000e6e9800388e2000e07380039caa000e0458003804a000e03f80038342000e00a8003881e000e20680039a72000e13c80039b4a000e04980038046000e25d8003801a000e57380039f56000e0a88003851e000e220800389fe000e56d8003808e000e56f80039e32000e1308003818a000e20980038822000e12c8003800600d66d5803584da00d6066803581d200d63b88035915e00d62478035875e00d6293803587ee1462001c073000700cc001cacb0007004c001c017000712ec001cadf00070544001c04b00073c64001c28f0007030c001cad300070aa4001cd43000700b4001cd130007318c001c3cf00070124001c3e70007041c001cd930007015c001c07b0007374c001c4710007039c001ce550007022c001c025000701fc001c1a100070054001c40f00071034001cd39000709e4001cda50007024c001c02300070034001cae7000700fc001c003006b07e401ac073006b003401acae7006b00cc01acacb006b004c01ac017006b12ec01ac03f006b030c01acdd3006b350c01acad3006b0aa401ac015006b103c01ac02d006b344c01ac3cf006b022c01ac40d006b34e401ac279006b369401ac093006b364c01ac025006b01fc01ac023006b318c01ac049006b0f9c01ac107006b015c01ac07b006b068401ac471006b039c01ace55006b054401ac28f006b2b7c01acf19006b2b6c01ac04b006b000c01ac0b7006b110401ac021006b00d401cc267007303d401cc0f9007306d401cc59f007307a401cc19100731f64564400395ce000e05b8003800a000e3e180039f56000e03e800381a2000e20280038216000e1d78003833e000e3b8800380061eda01ac00d006b2b9c01ac0b7006b001401ac033006b2b2c01ac28f006b01cc01ac013006b005c01ac4bb006b2b7c01ac7c3006b054401acadb006b3c6401ace5f006b13fc01ac0c3006b2b4c01ac2a9006b350c01ac02d006b344c01acc63006b0f3c01ac049006b0f9c01ac107006b364c01ac057006b01ec01acfab006b01f401ac0d1006b374c01ac035007300e4029c1b500a70304029c34500a72b24029c25500a71274029c0ab02710126006804995ce012601980499596012625d8049807e01265688049813a012605b804989c6012627f80498092014e04a80538216014e151805383f206ea009c00d00272b9c009c0c300272b4c009c2a900270f3c009cd43002701cc009c0330027318c009cacb002700b4009cd130027007c009cadf00272afc009c0bb00273db4009cf190027004c029c3c900a72b24029c02f00a7397c029c06100a72b44029c16100a70274029c7c300a7012c029c05300cb1adc032c07700cb364c07b4053801a014e573805395a2014e05b80538066014e5658053813a014e07680538096014e0b0805380e6014e7d5805380fa014e06880539a86014e061805398c6014e01680539a26014e1c580539b26014e6e980539b5a014e56980538552014e1e780538116014e20680539a72014e13c805395a2014e3208053818a) (ReplayFast.packedGroup 6 0x9605d802580ea009606180259ba600965698025855200966a18025805a00966898025806600966318025959600961e780258022009652b802580060096004802595b6009600c8025803e00963188025820e009603c80259e3200960eb80259f560096006802580fa0096068802595ce0096012802f814600ae322802b9ba600ae6a1802b95a600ae154802b802a00ae207802b879e00ae045802b881a00ae69c802b84f200ae6d2802b812600ae318802b9a0a00ae68d802b9a6a00ae131802b9b4200ae234802b80fe00ae011802b87aa00ae028802b81ce00ae0ae802b8d5200ae03681a6804b0034012cae7004b000c012c1d7004b1914012c0c3004b374c012cd43004b2b4c012c2a9004b0054012c40f004b00b4012cd13004b0f3c012c08b004b1034012cd39004b09e4012cda5004b024c012c073004b004c012c011004b295c012c009004b2b6c012c019004b007c012c631004b3414012cd1b004b34d4012c263004b3684012c469004b01fc012c023004b2b7c012c075004b3db4012c033004b318c012cacb004b041c012c079004b3c64012ce5f004b3eac012c07d004b0344012c037004b364c012c3d5004b0144012c0e7004b0574012c1d5004b1aa4012c06d056d007e4c0801f8d6e08d2009cf190027000c009c143002701cc009c9ff00270514009c14100270064009c00900272b6c009c00d0027030c009cad300273eac009cadf0027007c009c013004b0204012c0bb004b1d94012c987004b1dc4012c4fd004b22bc012c527004b03cc012c1e3004b0e1c012c131004b0104012c1250719007e56d801f872e007e455801f8d26007e1c3801f873a0d52009c00900272b6c009cadf0027030c009cdd300272b4c009c3cf0027022c009cd43002700b4009cd130027364c009c025002701fc009c2a9002700cc009cc6300272b2c009c04900270f9c009c1070027015c009c07b00270684009c4710027039c009c1ff00273a2c009c0150027103c009c40d002734e4009c27900273694009c0930027008c009c0010027000c009c1450027050c009c013003f030400fc00d003f2b9c00fc4bb003f00fc00fc141003f075c00fc12d003f2b7400fce93003f016c00fc031003f13bc00fc20b003f031400fc413003f059400fc02b003f00ec00fc0fd003f007c017cdab005f3db4017c4f5005f261c34c402b806600ae01e8aca803f059400fc049003f0f9c00fc0c3003f2b4c00fc3cf003f00cc00fcc63003f2b2c00fc003003f04b400fcdd3003f350c00fc2a9003f005400fc40f003f00b400fcd13003f022c00fc40d003f34e400fc279003f369400fc093003f364c00fc025003f01fc00fc023003f041c00fc057003f01ec00fc471003f039c00fc05b003f082c00fc0c5003f104c00fc1a1003f07fc00fce8b003f3a4c00fc4ef003f003400fcae7003f12ec00fc03f003f075c00fc1a7003f2b7400fc001003f050c00fc141003f002400fcadb003f01cc00fcfab003f01f400fc0d1003f1a2400fc0fd003f3c2400fcdab003f24b400fc92b003f13dc00fc021075100660b2801995be00660398019937e00667498019818600666e9801995a600661e78019811600666a18019805a00666898019803e006600b80199b260066012801980fe00661548019806600666318019959600664d58019937600663188019820e006603c801983420066024801980ae0066238801981ce00660ff80199d1600662778019802a00662078019881a006669c801984f200666d280198126006601180198002006625d801980420066006801995ce006601f8019800600660a18019828a00660a080199f5600664da80198102006600480199cbe006656d801983ae0066096801980fa006606880199e32006602d8019834e00661058019803200ae1c4802b8e7a00ae39f802b803600ae382802b8056022200ccd4300330aa400cc0150033103c00cc3cf0033022c00cc40d003334e400cc2790033369400cc0930033364c00cc025003301fc00cc023003326ac00cc9bb003318c400cc107003301e400cc9bf0033016c00cc20b00333a4c00cc1a1003307fc00cce8b003313bc00cc0010033397c00ccadb00330e7c00cc38700330e7400cc35b00330064017cf09005f24ac017c3a9005f1644015c4f7005736ac02c4019879e006604580199a860066012801980fe00660d0801983fe006674580199caa00661548019802a00662078019881a006669c801984f200666d28019812600660118019800200664da8019811200660f580198c22006600d80198eba1a7a009cac900271ad4035400980e600260198009959600260048013803e004e00b801389760792004c0030013030c004cad3001301cc004c03300132b2c004c013001312ec004c22500130884004c0110013002400cc131003300bc00cc3691591004e019801383ca2b2a001cadf00073c64001c0730007004c001c017000712ec001c03300072b2c001c1e50007397c001cadb00070034001cae700070d34001c0030033027400ccdab0033030c00ccad300330aa400ccd43003300b400ccd130033318c00cc3cf0033012400cc3e70033041c00ccd930033015c00cc07b0033374c00cc4710033039c00cce55003307fc00cc0150033103c00cc08b0033103400ccd39003309e400ccda50033))) (q (q (ReplayFast.packedGroup 5 0x260018009956600260048011941e0046005801180060046057801189760082004c0030013030c004c009002301cc008cae700232acc008cad30023009c008c0db002327bc008c1a5002303bc008c005002309cc1fc400995ce00262fb800980060026061800995a600261e78009811600266e980099a86002600a8009881e00260388009825e002609f80098482002609c8009810a00261bf800995920026565800998c6002606280098426002603980099f56002606d80098ee20026026800980aa002609a800993de002606880099b2600267b680098e32002639d800995a200266d680098afa00266d18009899e00261cf8009808600260918009811e00262328009819e002669d800985ea002603f8009898a00266cf800980460026230800980f200260d080099e320022006cad3001b000c006c8f7001b2b2c006cae7001b001c006c005001b2b44006c819001b2b9c006cad1001b2844006cab3001b24a41824009811a002606280098086002669a800980520026131800984b200266cd8009888a0026136800988e20462001c0330007318c001cacb000700b4001cd13000701cc001c0c300073eac001cd4300072b4c001cdd300070f3c001c2a90007022c001c01500071034001c40f000734e4001c27900073694001c09300070034001cae7000701f4001c0d10007000c004c00900232b6c008c0190023004c008c0170023004400dc3af0037295c00dcf190037007c00dc6310037041c00dcd050037346c00dcd350037098c00dc0790037368400dcadf003711a400dc075003702f400dc07f0037008c00dc1a10037000400dc01b003b36b400ecdab003b1e1c00ec09d003b02dc00ec04b003b101400ec1d5003b0074012c1ab004b096c012cd9d004b0eec012c471004b039c012c1eb004b24b4784401b9b26006e039801b8026006e00b801b95be006e05d801b8006006e004801b95b6006e05e801b80ea006e061801b9ba6006e569801b8552006e6a1801b805a006e689801b8066006e631801b9596006e1e7801b8022006e52b801b8032006e00f801b8c62006e083801b80f2006e045801b9a0a006e68d801b9e32006e72f801b83ae006e096801b9f56006e006801b80fa006e068801b95ce006e1ea801b81ce006e00d80258056009605080248037041c00dc0790037005400dc08b0037103400dcd39003709e400dcda50037341400dcd1b003734d400dc2630037368400dc469003701fc00dc1a1003707fc00dce8b0037103c00dc0930037008c00dc00100370bb400dc01b005f0224017c0ad005f0164017c08304c9009603980258026009600b802595be) (ReplayFast.packedGroup 4 0x3a1c000c29700030034000cac900030304000c11f0003000400fc2bb003f0c0c00fc1ab003f017400fc1b1003f1c3400fc105003f0cd4134400181060006000801f8006007e0bc801f941a007e723801f8102007e228801f884e007e72f801f876a007e78c80e8801b000c006c139001b2854006401d82ca007606f801d8006007656f801d9576007600b801d93e20076008801d8016007650c801d8656007650b801d93de00761f1801d8eb6007615d801d86060076031801d94d2007608d874880270074009c01315a10076005801d8006007656f801d9576007600b801d93de0076008801d942e007612f801d8eca00764da80f280270074009c01315910076004801d816e0076005801d8592007600d801d80320076001801d95be007655d801d802e00764f7801d89760076008801d818200762cf801d808a00763b2801d8ee200764da801d875e0076079801d803a0ab2005c01b0017002c001401d801200761c2801d89fa0076247801d891600761a0801d85e22b6a00dc00300372b7c00dcabb0037005c00dc4bb004100660938aca8017002c00ccb870161004e3b2833e80232b4c061400995ce0026004801194a20046569810280130024008c2a900232b4c061400980122b7a006c389001b1a7c1d6400981860026006800995ce)) (q (ReplayFast.packedGroup 3 0x156a000c00300032b7c000cabb0003005c000c9f100030024000c0190003004c000c01d00032b44000c0b70003030c000cdd3000336b4000cd9300030044000c2a90003350c000c0150003368c000c465000301fc000c3cf0003022c000c9ef00031d6c000c6310003013c000cd39000309e4000cd9f00031184000c07900030684000c00f0003024c000c02300031904000c0050003002c000c01b00033eac000c16500030dfc000c345000307a4000cc63000302cc000c71b00030314000cd130003010c000c41300031044000c3d500030964000c0e7000309b4000c1ff00033954000c0cd00033a2c000c0830003) (ReplayFast.packedGroup 2 0x159e0006039800195be000600080038006001655d800591ee001600b8005959600164f78005946a00160b2800581be00165698005878a001600380058eb60016002800994b2002608e8009843e002656880098dd600260cd800985be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000111022020000000100020001000000002100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000111022020000000100020001000000002100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000111022020000000100020001000000002100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 61, 96, 113, 128, 161, 169, 173, 180, 184, 188, 220, 253] 0x2000000010000000111022020000000100020001000000002100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
