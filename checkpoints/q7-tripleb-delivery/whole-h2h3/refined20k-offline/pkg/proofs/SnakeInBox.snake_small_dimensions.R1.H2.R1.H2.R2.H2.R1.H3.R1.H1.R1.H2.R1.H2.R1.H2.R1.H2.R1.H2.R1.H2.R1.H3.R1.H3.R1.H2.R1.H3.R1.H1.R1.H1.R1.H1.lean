import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x16228448889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c436831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1141bf)) (.fork (leaf 0xe61ac31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x132834))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1aa2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c69897)) (.fork (leaf 0xea1cc29833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x73066)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10e1ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778ed)) (.fork (leaf 0x11419b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11518f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb9d6c236)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be3646b897)) (.fork (leaf 0xee1d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10f1cb)) (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6589b)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1101ef)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43b839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea15429815) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b45288d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1a433847) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11a804)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c632c61883)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x110197) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x19626c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5a034)) (.fork (leaf 0x1722a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10d1df)) (.fork (leaf 0x10317b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107151) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0xee19c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b452825) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45682d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xde1a433827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0xea1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239471865)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744d88d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6704e)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021fc3d877) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a432829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc53837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x101153) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d436865) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbdd742e6)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde14427847) (leaf 0x5702e)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x102151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227448821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1161bf)) (.fork (leaf 0xe61ac31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432829) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xea1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c470881)) (.fork (leaf 0x16e2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba56d236)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x13625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8a1)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe618c29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1131ef)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1822c456831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10d18f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1a433847) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a26c4681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbd5732e4)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10d1cb)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8b1)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b806)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61dc39863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc35867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c71867)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d21e434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19631461883)) (.fork (leaf 0xea1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1161ef)) (.fork (leaf 0x10f19b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11318f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1c61cc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61dc39853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844e891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d63346584b)) (.fork (leaf 0xd219c32849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744a88d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11d80a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe263118b0e870f1124228807b08fe076a1c2cb010b921d3c393417f922a05fc48d4383960e2b143d0438182e211b21bfcb1306fb2a64542437b8ec61da41a9437996061bd439f437783f21b5c367437590b224521b9c91d1772246a0ecc1d916050dc65498a4d15c10dbe4d589ad03a50db620a836b8aba14ca1b4c97912fa2c7a1b3c56115a22c1a1a9c92306a50d964ae8957163d0d8e1ea83bb06c30d541ab81d086bf061447e8353924e07721a8cb030e8e2ec43a0434f8aba157c3d2434d8c462bfc07b834b82320d2608d81da868f2ab454c853a868b232c46781d2830b2c3c47c818511f90d0e193832d03b50d067cf8fae850f0a1c6f9433b850e37c2198c2871bdd0c361438dec86070a1c6f54105820a341217fc1051a050bae0828d0085d3041467f42e7820a33f20bac17519ed0b960ba8cf4859f05d467942c982ea33c215dc17519dd05de0bb8cd8857305dc66b42b782ee335215ac17719a50ace0bb8cd085630a0463942af850231c2156c28118dd0aae1408c6c855309bc628427584ea3102153c275187d09de13b8c32850b09dc618426998460a141348c14854b0a1460842a195f2214214dcafd0bcd0a4e3778744851f1d2c36e8724851b07cc30b88d70c1d0a26703885d1c110a1e6f380011bd109ee66d86e519b909ce3d687af0f621ecc0ee8271917622fc58f426b83aa2c0a133c10b00560442132ca5b160601845864263935e26c40e94177999a07e4667417599d633b40b9c1730df61bf45838177162105ce581817302ea2c1c37f8b1084c3336c5ab8cdc820b33e410b8cfa81fb03f4651400b801632cc6518261001609f41408cb3020a318c6398c85001632d464d8c8e84c331dc5a78c78820b328c62c8b4518b5002e1438105050231d413e8c6704f6315c13a8c4704ca098c133826b04e209840058fad1f562f5a005c00b17c909861308bf284e309c45fe426b84d6302a133c2671835098e1318c2a84cb09cc61c4105850209f4137827504ee32246458c7718f231cc6318c6518b2314c6208c33020a09a41328c13182a303c60180e718010416611810518390a1e64f8c8e850b0a145ff81f118010a161328c02850331a41048c6a84fb09bc13d8c5484df09f4140826f04d209946128c27183e304c60a8c0f18060394600428184ee30d213ec275188509ee13d827704e630da13dc275188909de6168003185d09d661d81f3187909ce131826f1851098e13382631831099e1358267181109ae138826b17f509c613882731f563ea45ea427380162f8a138c26117e109be1318269182d098e1338263180d099e135826717f109ae135826f1f523e9c5e9426f80162f82135c26117dd09a613182651809098e133826317ed099e13382691f4e3e945e8426980162f7a133c26117d909961318bf504ca099c7d18fa11799099e0058bda84cb09845f4426384c609947d28fa3179d09960058bdc84c72fac130cafb17cd002e57b8bd8801300245c8800a848b00245c7800a847700245c6800a845b00245c5800a845300245c0800a800f00245b4800a800b00145978006842f0014596800684130014595800680070014594800680030004593800283f30004592800283e70004591800283e30004590800283bb2bf457c8b1a83b72bec57b8b1883a72be457e8b1683a32bdc57d8b14839b002c57a8008838b002c57880088387002c57780088383002c576800883672ba400541b195ce002a0d6cae5001506ae56f800a835329f400541a794f6002a0d2ca7900150686539800a833f2634005418990e2001a0c3c86d000d061643480068307219c003418190ca001a0bfc863000d05f641a800282f720ac00541798e26001a0b1c711000d0556387800682a31c24003414f8e0e001a0a6c705000d052e381800682931b3400141478c92001a0a2c645000d050e3218006828318fc003413f8c7a001a09ec60b000504de3048002825f1814003412d8c06001a095c601000d04a62ff8006824b17f400341078bf6001a081c5f9000d03fe2fb800681f317d400340eb8be6001a074c5b50005039e2d8800281cb16bc00140e3800e16b400240df800e16ac00240db800e16a400240d7800e169c00240d5800e169400240d3800e168c00240d18006168400040cf8006167c00040b98006167400040b78006166c00040b58006166400040b38006165c00040b18b1e0022057c56b001102b62b38008815713fc00440a989fa0022053c2bb0009029615c800481470ad400240a18566001204fc2b100090276157800481230aac002408f85520012046c2750001022e1398000810b09c4000408384de0002040c265001101fe131800880fb0624002407b8306001203bc181000901d60bd800480e705e4002407182a20002037c14d000101b60a2800080d7050c0004069816e0012033c0b300090196057800480a702b40024051814e0012027c0a5000900ee03f8000807301f4000403780f60002019c077000900c603a8004805f01cc002402d80d60012015c067000900a60198000804f00c40004025805e0002011c02b000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3be0778afe81e303c457f40f581ea2bfa177c2ef161517ce0f8803485db0bb458542bd800a0af2237c46f162111de23b8b1088eb11d4588447388e62c422f8c217031517be116850483af075c58141bf837e2c020dcc1b9160101e60018078836b06d458041bb83762c020dec1bd160109b60fc86ce846b08d45834237846e2c1a119c233160d001e003826c847308e4583431b86362c3217bc2f716150bd617a8b0a85e30bc458545e98e462c022f3c725160117964538b0a8bc71c7c58045d991522c2a2ebc24515c117564568b0a86470c8c586431986322c322e9ca87162517465458b128013002457545cf95062c4a2e6c7dd1611172e3c48b048b8f2a2458945c5950a2c4a29ac5351625164e0f9860e89171f7c58442b78faa2c22156c0090b2509de242848b163901365808a3f0e45012e026804b1616174458040c1856e03046608cb9196e048457f40c1855a2bfc6478c9304ee31dc0608c788b831f5c58441b7836e2c02169c2d305b6074227fcb13158613fa064c0cb019207422dfc3db12b60ef22ddc76f06a516e6581819702d609aa2dbc25700b6042a2dacd3b0ea634f2207c40f03a10e56019802d07290a4e581874b052516ce581835102961d3c0ee45b18062076a2d7ca5b0b5b28a45dd8a208acf159c610445f88be3dca2d5c45f1ee10ab61568cac8a9b153462645478a8e31722d4cb0f109a25bc47c45a791562c2a2d0cf4d1e9e16842798b108b4b13b426d8b1c8b472c3c1ea83db1616213448045a19e9a29747a7459f9cb60cbc72e459d9b1a1ed46c7459b9d5a24a475745999b1a1eec6c7459796160bbc04f82f08b2b1d7c10081dd0b2300140ed458f9b9a097c6e5458d9b3636746c68d8f1b022d9c6bc45898f422c1a2c3c3b916920f0a179c2f3161503b657f80ef168e03b22c2c8110fa9160633287d48ae71fa43eb44eb89d62c322b8c17108e915be58582f716660bca2b6c3610a7d15ae12f880b160613c4030826a8ad305bc0b68b0710162c0a27dcb0d05820fc427d4471924a248458f436b919a234418fc36b16250abe145847f08990aa657f80f7166603ca140cb070c660e0a13ec4e9032212f2137c5c31151097e584825f102a2c0a130cb030df21222096cb0314b60de2083cb0b020e04b44534177863e2c320bac471162104160f885ba81fb2c1c37887af0f4503ee46b88d303a5033672d833f1cb9002e1308569020a05d413a8ce902ee0abc154800b04de09f41408cc9196e332c63b8c8f01f631dc65b8c49019a2bfa07dcc5118ca03f463b8cb701f6316207ecc7318c231c46438c9b01fa32ba154c2a91902323c64b42af991e0abc64d8cb10016332a2b4cd071a2109866928d230ad2344c1308d148ad309d467282e505fe0ae66838d0e84eb0ae42b482ad196209d41578c9c8ad3331c1568cab1946331465c8b53196d0ab613a8c97191d09de1348c7c84eb09a41548c8284d30ab42b4856b04ea09dc2b382688ad7153462745698a8e317a2b3cc1d00c6307a2b0cdd9000e376a2afce15000a385a2a8cb0d1c460b6471243f59dc20fd4771454b9e86123c7a2445f88be3dbc2a58f6c88bf117c589454f9f1e09147c842b19f2e00247cc42af8552321c158854704fa318a154c2af0a9e1534154454f8a8e31822a6cc49160a312c1c44289961a3824703828905462c42118c231160d152637187888a8f316404d8c5a8a8708240ed45398dde1d0a297c847116114b64b58965163d148e00082c7050609e228bc78f1609126679384991e51145651b8a268a1723dc587420384062c720a5cb030912052c3a045039606206437984888a0336346c787d3160913fe5898a83177e2a2a27ec539162513ee586834303b6015c19044ef96262b044d18a8289af266c4ce81d289ab1c8458044cf80ba0c62265c7e90fde2bfc580804901e1131e0248b00835705bc118419f88fe12040ed417b833e05ec0d58b1e89832c3418f8b3b064512ee45c88c303b912de1a182f0895323e45874141923e050448a44a79e4e27f47944497927624fc0ee4495946e21dc511448f89aa290458544898e7e2c0a234c48102b61132233c48102b6113a150cb0b161e061447c82910541018e0318b0c849336341248d8e88cb1db43b48b1e88c31dac3b88b1e83ab2c0c58683d309d20f1c18c81d5012201d40ed445f9eda3dbc54d8b0e88bb1ef43db8b1e88b727fc5018b1e88b3269c4d281d2863b0c74586442b9a823552213c91f17422462212c7df1611108e4808b0e8843127c58e43ff9606077c5ad81d883133d5c1168f58828305040c443fd9e4e3ca45048a0b03b90fee12b811487df0774423890087db25fc1b943e59686043a1f1ce7f1d290f8677682291ddd0f3e7bc83ce87bf1ea458343d3961a13a418e43d191be239c1dc43af875e3e0a1e7c3af1f010f364f68b1087932c0439081510e3d0ea656683a8878f2c0c27481d8876f1d343a88b1e876b3c9c2418f28875f3df411d8f7e87531be43d0422582e608941c141df83be2c0a1d2c85d16210e7638f8b0087332ad455f8b1e872f24745e18916831306240ee423f9b1a08fc6c7439582e213940f0435f86be2c3a1c9c8110fb10c86586832116e20c721c8c87914490c861908b0c871f08ec2b8438d87e22c3204dc09b0c6a2c1a1c5c53716250b1616282bf03a1) (ReplayFast.packedGroup 6 0x10963f484248e67030c06281d08e5f2c2c264804905dd1cae08281d28de31bc431e4729820a098a0d2c1a1034a28920dfcb0103722d540df472783260742392c5c30209107e4d98b13083e26a4588472385e22db417a47218dc218da38fc995132e074a38ec7e90fc11c6e587861d0c72051c30046278c4e1ec438cc3df176618d238ac9f913f60772382ca391459103e16580c50e091036206840e84b3094412c8b1c8e2700f4062818f0be51c46103820503a11c3e40387e30c191c360b585f68e17107420d81d08e1306d45af81b68e0f078c0f381da8e0b00fc0cc85f28e07197c2c9470192de2c3a37fc99f1342074a148c291109e2c2a37ecb090fd2173237dcb090cd20ada1b8c8b9065e2c2a122c961048a1fe41b846e99e0e3c7236ccf071e310cc677e8ed906611b567598ec48da30c0c75146cf9d123a8a366ce891d391b2e7308e768d930a2472546c79c6e392a2a8ce371ca10aae15585508ac315842a846779b2636a233acd931b5d19ce3268d7c8cbb359c6be465b9ace360a2b9c5731aa90ace1598d328cb334646994657856634b232acd191a59194e2c786771d8d163e2af86751d69157e18186731d3d0c0e181865d1d150c0e167865b1cf10b3e167858f1cc50b3e144855f1c990a2614482ab059e0c0c6fe4289851238e2155c653055619646e046538ca2195c6d546518c9e19546ca464f8c9a194c6bf464d8c9a19446b4464d8ae6193c6ab457385ce19346a142e785660b9c69742b385760acc68d42c5961206442b98b00806b003c00681f100ba0b1401a45958eb207ec2ca46c59612204433187d48bdb265c0fc86f50db61b3a112c09b04be08922c1c7f9048a25ac5268aa915c1153e5368a6a8a972b742f6445f95b6214a152cadb14a10a5e2c1829684d309a465382a50a9e32fa15dc2690576152c65441898312117a33cc67908bd19f60c4867c8d8719e433e46c19e4a3cd235fcf231e691af67928f328d773c8c79946b99e063c4a359cf031e211ac676883f48d5f3aac76046ad9d523b02355ceab1d7d1a967548ebe8d3739fc74b46999d023a5234bce571cd91a4672c8e6e8d1f0c3472142879b6a0a1a346cdb7050d1a2e6c58d9e8d1336246cf46879b163682342cd5d1ae51a0e6af8d748017002c6a7468180163532134c68104d231fa340cc7b19290ac67c382b085ff3e1415842e59f0e3e2a15ccf851f1503060608d36854f030469a400b8182002c69c4275854e3472060c68105720bfc17280c104ea339a340c2a71a4119fe1538d1e85633e2415843af9ef60eba22fcf6b08bd19f67b4845e8b573d9c2d5467b9eca16aa0c4cf41031119e679f81888acf3cf42b3454d9e76159a2a3cf390a990fd676f854686773b7419d43e19db60f841fa8ee687c30f8477946779d6219d674d86739d0e197673a865b9cbe163e724855f851238d2186ce0506190bae70182ea85d337fc17445519bf60b3a144c3030aa2157c6fc82891c15157e2af8e188aa3154471342879b920a1a164cdc705910ad66e182b48ac336fc15543038cb20c0c2b08dbd0b1e373a2b0c5611bb919666d386579b2219566bd86539aca19466a9864f9a7e193669582e78566345a15dccbd05490ace2a7864d05ce0aec66f8cbb056519366838d088a9f32942a5cc7b19210a1660782848683303414242b186820ac42a78f9485630ac47ce43418682152c2a78f928a970ac47cd418983123d542a58f4a831306247af45678ace3d4c2a58f488acf06247ae454d8a9a3d442a58f468a9b06247ad45478a8e0fd4775454787c23bda19dc33b07ea3ba219dc3e11de90cc619883f51dc90cc61f08ef0861b0c3419882891c250cc62af8e20861b154471742eb85d60c341448e10861b157c70f42eb8aa238b2174c2e905d60a2470742eb8abe3872174c5511c550b3e16782e905123832174c55f1c350b3e2a88e28850f0a1c167858f1bad0b3e2b08de485930cec164858f1ba90b262b08de2856b0cc415a858f1ba50ad62b08de085570c34155858f1ba10aae2b08dde854f0a9c17580c119c60b3a153cd071a190a9615282e905920ad467042a59a0e342a142c2ab0a8e15341538285054a159a325c04b15fd184676b83d71da90fe61fc8b0c8a5f1eb458587b10f661ebc0ee852d0a5d0e3643c887f071a0ee20a9c1f9032e05ac0a9460f83e61844307453996061d2c29c4649961220442c0440995322c3a203c1f9081205640a9408783e602ec04c808684f30004141840704f1191e5608b11158a2b1c1c08b068a0b28cc5298a26851f0a3c580436d86da2c4a242c4db045a12141998504851b199c1464645960a1e445cf878e8317085c240816703c6056c0c5453b8c3a08243e7893d0c9514de589853b16fe14da1f2c3e50225190e3a08b028c831d1c581463f8a762c4a299c533162514f629e8b1288db11b4588463d8f4e2c1a31dc7a3160d18e63c68b048c6f1e2c58246358f4a2c1a312c7431605188e3a28b028c431c9c580461f800220f230dc23b15b1186600288728c2b279c588461393de2c422c5c2450b1503ce0798afe8c1b1f6c584460b8fae2c22304c2090c95181e47f8b0e8c0b23ec5874603800209e2300c8fd161d17fe00186068bfb08a44c745fb91622c2a2fcc8af161517de0fc8152880308a420045f583e6021a07bc0f715fd))) (q (q (ReplayFast.packedGroup 6 0x23ae42b891891d3095c135486d90161bea418c11b15fd20be40586fc8fdf2bfc3f487ef1602010c0784051821e0144085480982220f9404b8057033d061e2fd8129030e07723eecb130fb6237c2e344bf81de014c07842019606202441841fb897e13620dccd3b1a7a07ec10081da80ef06dc03b81b882eb05cc37c81748caf047408f8b1c8b432c043718a390bc50a8e1518b0c8577216c15d43938cca0e4a2b9c5a1105d0a1613d8d2715fe0a146478657160610ac431857284eb09ec6948b031602345441282751a6235123c6c5a10fb91ac62d0878c8cf3168433c46118c221ac2198c86d0c220cc22a3c5a10a8d0f8630883e08cff09ec33f45618fae1582144c27b0fae1f641448e5085d31f5c174465184f61f643288dae85d71f5c175468f8fae1a3a153c27b054d239613d827485671f6413d82b2818309ec06043038fb21f5c13d83031d390aae3ec87d704f60aaa364c7d904f61f5c364467384f61f64339464f84f61f64327455f8fb21f5c13d855e859f1f6413d87d7059e39da471c7d904f6195a46dc7d904f619446d448d384f61f642b942e784f61f6417342bb84f61f6415d426984f61f64134464d84f61f643268d828d0b002c342468380161a0a368c27b0fae1f6436846c38b421b0a0c4c5a1031119f62d0867c8acf16842b3454d8b42153235cc86d0d711ace43686b28677184419d43f58c223b4c1fa48c790da3bfa2b1c86d1e010a461488b0e89c3158c27083f304b615f415648c596121b1440881d30cbe0ada2c2c5851611229e58781d3114e210425448b18b1a22be6b08d6a915b28bc51a8b1e8f9b1f443e681dc915703d459880f2915318145da8600914f236446d81d2913302fc0884891960218845d584d49113296c588438987122c12443c2c7059a0742442c7d904f60b9c21585730b6a34a243fc32906562c7243ace47161a39a473588738b3e393c7188e3a90e321b43088f051c8e2c3471e8e4f1cd639f47488ea51d763b3419d8f011e1a21a47848eff07c23b2475b8ea11d1a39ec435ce651cce167c71886c690d31684790882d0d8219f42a68681875e19ec1e7886a87870f0c3c282d10e65124e4fe84931621002e13d868110e2349c4378869001521c6153800a90df2094689486d9df2107c77d427b99b63374436827b160921b60ae8b008b43168458647d9850a2bfa3ebc7d7161d184630887d9161521ae7c682b090d309d406047458e8a2c3a330c6610c5a164a433c051009e03ca432c4e30979218e2da8d1490c3138c236485f941e28340ee44f589ea1394512485d9586268c546485b9972048465b41818302184a3dbcb0f0f6e2c2a3cbc79716050136580874f009921560e984590dee0dda3facb0b12b61fd23b5c76b160d214e02e884e90a32c040e986d70249213e01e85f290931b5c2f1484396262b142e3483f961622dc51885fa907b139425e4721960a1ebc3904517960a1ebc37085168f4b28fc516439d9602292c371839c8307169c0c185d88dcf074c37387a48d6f0a7c30141818302185229fc5410a7d1ad635b86b5163d17e62fc85fa907718cc3d54839866a076a41bc55d0a7d20d6580874b0dba0a3c5cb8620812b02542fa48338e960772418c74d0c8520be79086c10f1a20b67978f31076a3c5478d482b9e363caa0facd3b03ea34f23dfcd8d0f7e363a31cc5b51a52195231bce8d1d423ada1a0cb050c6e2ea431c4269991e09a2142c34100960a12414ce65104f38ec72747679a761d9c69e48259a7607ac69e482386a6109c1b988570c5207723d2c2630f49058e58186ef0c26058c31148218fb615742e3481f962205d45b88474903b2c0436e87670bcd20567848f1a852b2c3c1488af705291ef63de8b0285ff1e642f442b985720bfa3ddcb0304c21be43dd48079a761d7c69e48019ac635aa3ffcb03160e1bb4311815507bd1fde5818b070dda18f40aa86228f8726bc3fb44979b1a1f0c6c741479d5a125c7574143828e050c300414d8c6a05342c447fd947e288a3fcc423028a12a23fbc8410c3d1fd614881288fe30b5c16881d08fd700e40e847e78dae074a3efcd3b0eb234f23eecb111e2e0ed435d8f1f1e5e1e323edcac10aca2c423ecced50e023b5a3ebcdf5052237da3c5c47d0f151f5642689d28fa736343e68d8e8f9f2b143198281029a18d23dec6f914b609843ddc0ff0c451e8e3d687a28f6f211c2fd8187084517e65cb85f88de32c1c3d786f08f530e2407747a784da074a3d2c1d30da609b23d1c7b3163d1e867528eba8f3f04bc08186408beb02242fa479d9d763b323cdc05f0e2502ae0558b1c824b178c09285e6809b01343cccba909a91e5e52d82608f2b3c343c8cf1f1e5d1e3e1f885868f1b1b0c2a683af0cf60ae41e782fe8f1711ec58e47898f62077226ec4dd16211e1e51f8a5b14491e161df8b7707751e0e6b58d808ef32c2c2e48a3f0bab169c5da85d48ee3185c2c9476d8b86074a26ec47b09ba11d23b5c7b10c5618d23b4c5c90b4e04bc26a42bd857a076a3b1c5bd02091d4e58386ed0f5e18f23a3c179029e18f2094c5d9025217ea1f7cb0f06be0d4c30e83ee8e8b0d4c0ee88470c0d09f6262827c89b3136425e4743961e07741a9861d0c0d1d0658386f90c662b342c4473f955a2c3a39ec5cb0286145a313c627160d1cee5878aab0b51) (ReplayFast.packedGroup 6 0xd821f4c3e907960ef2507c19503260d823a0cb0710321d02506c2b51b2e36b2503c61d03b90f860ac8448861b1ae41f0827b0fae1f642c78eca856b1ae415a42c98d720c32143c6b90d0e361c1438d9b0d1e36c434b82c907c613e43528e53129e39a435d8e7d136a1ac22b0c6b90ac1280e35c82c88d1b1ae43464a018d720a1a364c6b90d910b3e35c82ce93ff2c3c54c84a88f2b20443214573881a130c25e40cb9e2a2c443fd8f1f0ae61b0478486b11e0a129c797405b8196016c2f9447982e211e22e9cb13153223342e946999c7639544fe86911cfa1a6474886a51d4a253c75d86bb12ee1e5435849fd9caa21d21becb1311aa0df24fccb1311be173a477c99d126520066cd858d0b3a20020a2c14511ea23bc0c349b7891e26dc20f84488f9b1f3458247ff96061bbc3aa86228fef2c1c3ff8ba30fed27de69d876f1a791f4e3e98b04892736646b0865c8923124c24844579e2a115c78b48f39e563cb42538f050db119067938f29141623ca066ce5b1cba033441c44eb8c82188c03184eb063127d631089f3972e179a0aec15d160927c606b80df0e89217e3f287f3163d1246248885e93df11c42fe486189c611e203dc07b08a108de4308b1080cf019c11b49ed812e04524f5cb0d06462cec0bb49e98fc620142e649e79462295451649e19cb612ec72e43e7961a13c4030831887bb0f9c1ee49d18dee09b21c0cb1109e20e024e7cb0715721ecc31d46b99b7607546dc40c18d7203044e68d30818303046a449cd9a7634f46948b631a4d23ce79388f31e51093e1278b0c93970f141ec83cb1639168658087e90b41272658584c305060bba4e3c29f16190e06588855d0701271643d8762938721e44c88a5b146e28b24e0c19510a526fe32f866303a526f6586806107e20c620f4c1e903ca2c7248bc915177a245a4ddcd450b6a26b24dace911e5e26ce7528f1f1d7625dc48749ad9a2a19645808d451a8e209469386549357180445483d787ae2c2a4d4cf2b1e363c2449c89a18b363ada36fcb010e961b7c2f3461596221be452d8614923f099413548c786a6077442b891e91833cac2b3468b901a0ada343c68b0d0e36346c78d851af22d9c6bb48498cbe198c13146b39cb639742cf88c1161518464278b0103e217cc0e9804b1091158e308856287eb0fd42b142e987ea1aca15ac2b505d10a9e1538d488d7303046a545638ac61ae23fdc5631e1d194e1f08eb31d950c3619887d70fb209ec32942eb85d61f5c1868e448acb0bac72044f985d638fa1f0c3e1118d0cee767833a849f093c5888a5b09f22c0a279cad10aca2c1a127c4f3161907560ea824f15fd075658087fb160900ce01981d492e3135c4b842d981720b620b1c16316211c6e38d8b048baf033c2eb48ff919a23fa3eec55d0fb9214e05e88528f9f1f3c58347c390ee1f0a212c42516111c3e3878b088e07185c3814571962215742b8485581a221524a4c05b129123ce25188f2915322a458745d58baa2c2a4cfc6d704d91c8e3918b0a8cb319fc32c4993812e04424c7c8831102074a4c6c84d146e17624c5ca990b8d262656285c6883310640e849878c0607424c2c84d1556240a4c1c84d161525de766833a86ff2c4c4d8837e92eb233c317837292e7017c2f9497183a61bcc499496d84c6173a23dc4cd08f61142421cb13119a2a644214963919a258a4b4c8cd162524ce36d826c8baf02dc4658859126504ae55485d681f304ac07c864092cf215c3de81dc92c7098c47fca9911fd2586208841303a1164e30b859292bf0fc41e24855817202d442a40c7818e2bfa4abc1111672044a4a7c6110d65252605e818f109d25062538b10927f0b9c469842b104a349a49ec59b161d04560888b3b022924ee75b8939918e3b241f044619a76118469e41f79a7607dc69e48338e9e20ca2ddcd3b1a7a1d9c2dd41279972049c65b4937954a175a3cecea50f3a0cea499c4d7108a187a497ce5d1cb60ce4586433d867a2c3236ac6d5066124b6584880b0b9924ae2538f1b1e0a3c2248ec6690cce1162470c9a71441237631a8baf0c751cfe39f8b0491572c442408169103d1dc64558afe85b30d143b8413b85b22c3209ac78b026a04ec0cf47c5960e35dc2ce87bf9b02365a15dcaff191e0aea3cac5630f2909260288706847f092411f8b1c813b11b404e84748f3f295452f847087530ea458345a791ba23840e9459391c218c42c9456b8ad215aa2cccd8d1b1e16643e28b1e84ef047408f8277069516366ce858d1aee36020c1c5a703061e7c0ee44978f7e125c0ee439387262c22210cf271e52126421043a59b1a1f346c742a385460e9225bcb0b098612da372c4c3161505760ae86e51601244e05d80bd03a123ce24184a11622076c50488f287bb0f7458e49119d763cbc7668f1f0676243e2b18f0c920f05bc40f49059622139423a4491892227f458849018cd2199c0e9410d82162d1c08648fb961219a447d48ff958a2a3247dc8fb16110f4e4068588878f01841e94033961a2c0c02c84e9063a00cc1e348fd80ae0f9242fc85f0006076a436c86d161123ee3f4860a91f32a6454648f7808a12de58582c3096d172e54c85ca91e7000c0ee48f190b2187a11cc6fd160908d65838239168608d2476cb090fd21702418ca5b10f21e92417c82f161119ae33588310fdd)) (q (ReplayFast.packedGroup 6 0x3a347508eb712721fec78f86c105721b5424b86cc940f1fdc1f744978d921b2c1b884968baf0aec33f80c10d062b545818d271a6226ec5698d710d0e368c5008b0915fe281c42d85d719460a146b68a771b62280c1758b051676202c6bc8a2f1b5a0ad42b28b0d16222cac7b184b115fe3a0c25684a5096612bc31f8d6115e505161ea8a3715561cec2d186171432051259dcb111606368c5038aff10b6175c6518285057619fc6938d3113762b4c6b680c115aa35c453b8db114061a0c3438a0105d62c145958f6309623a0c25684a5096612bc127863f161a2c4426c84e707d229741f883d907aa358432b823f1c62196c1f28d9709f2018c6d68261056a35e4579c65d0b363a647618f1509b2139c1f48a5d07e20f641ea8657047e38c41f286771c760c2c2b089fd1caa396c723886b15a21a443638ad70d363a443658e8d0d4a3a9436786cd13422bca2ebcaff163612c45038b0916062c4425684a5096612bc127881116762c3452e83f107b60ee42eb8b03102212b4257824f05261a843ca874f160a0fbc1a3858506ce1a7c41145d79602214c1b081f9160a175c4d28af096772bfc25884af16160f5452e8b0c95e326fc2c246a18bbe1a843538af095db21dc5934aaf83a618be3178702940f02fc57f45d786c22c0c55781f91622177c2f085d702b21ae42fb844d02e62bb41e683531412281c4544aaf891205cc0ac85f68baf2c445578aab06a622a430b8a190bae074a364c6c9059e1b2c59cc59f1c612cd63a28b33973e0fba597c4b1095e2974586496796222c1c56689a302c6259a596c7411621259e5818b0710162c444d189669657268c56088f88dc31b844e94b298d8e1b2a593c84111e12c960e985c30bc5259e5838b0316220ea4315861596222b3458189670c290fb606983530c520fb2591c92711512c8658583d505dd212e42589d296372c4c58889a3162e2c1258cc05d07ca03742f94b1796262a642e247b78f6e077258ac34b07c92bf639f8ac68a932c14555854894eb363453a8d8e86ef1bd41bb4afb9026002215ccf151e1623cc78d82b891833c2478f8f1b105a230257cc15d0bcd2bde379826c95eb0a4c58181dd0bbe16ca579c9391d761b54785897711e63c6c1fa87fb1e3e1b0415ccf3105712bc61a98372884f215c2134aef909a142a576cb110dde282c1e6470593221c12571cd2715c62c0a414ce47161a2c2c719859f10512bae37988ee95c7238c5714ae98ace1a02573c94f0d752b9653a81da95c710ac431833090d7391c5868e3d1c9e21aa570c9810011230646086808ebf211425447598eb21d7c0ee4adf9b1a365a56ec20903b9190e031864295b72a645824143830a050c0ee4a7b8d921b2a53cc7b10f5e1d12520cb130a82154c29e42b98ace19f433d83af079e0ae249fc633159a245a479cb111e2a3c6c47947d98cfa3cac1d7856705721f5e33d83ce8c7f2c4c2a085550c7d1e362a0854516391ae639f8aab08910aee52082ba8d3329e453d8698819729ec065458f94f61fec3c643319aa2290449f430d94f23544520830c859329e45208d51059109ee53c8a411aa21ae419887d70fb209ec2c78ec4850f29e453d828690d329ec434487194f629e443842859482354414248859aa229044424ad994f61e32358ca7b0d611b2e53c86ca8513354452086b9051119465208d510ca11a6e53c869a87c729e41f142b394820aca181ca791482354435c83028557354452082aa8d9329046a886c88ce729046a886728c9f29046a8864e8abf29e46a88a410d72157a471ca4111c5236e5208d5111b5234e5208d5111a50b9e52082e684d32904134442b9aa210aa326cd5114821932342cd510d09002e6a8800b1aba35d2368ca791aa2290435c86d0875f29ec1d743cf94f60f3a56bca791cf52b566a88d5a95a735446ac4ad194f239f2563cb130a7a2d9429a4ac38dea09b255ec12107e202fc1f24ab986160f92559cb0310222ac62f08488955f2c4437789fb07991e263d78788955b05642fb40418082016a091c2530246264a553c1610bed2a8606483b88157113405580af889202bc226472f96160f543974a9d9626150429e80ad08a10b3e6a88a791482391c167468194f619f43404a9b9b32358c32e4a939472288a548cd511482238c215886f11a52a2e2ed8762951319d415a41b7960201240db44ff934613fa543cb13152e1712542cb7305d906de580815909a606da053ca371332288a03ec0a700fa076a541c3430e452a062e481dc94ff213450a4a7d962623544c54a7b94f62c447ba8acf1eed29ee7ba84f31eed29e65878e7111a239ca341cd511ab61a0a53bcd870b1927960b984f313ca207a1e3c3c7161929d63da8247160d1c360ac870c91632c1c6bc8d8511610dc672d83711cb913f658984fd0a6500be01781da94e70f545284a71921e3c7a537c365084529b651f8a268e4f06543934a6b8cee1582534cb0b03b6011425b4a679b1a090c6c74a63848e35846c78d6b0f7d29761f880bf077929461f880bf078129365208ca310b60b9a30fc1d30b4e187a524c3590771291e4c78a2094870aec520cc77018e31e2517cd6d1b02124a515c4f91ca5287e4098b1e9437195c1f24a1990ee21f40e944fd970a13f250acb0f12b6108a509ca5b1322289a1e6c3cd1772184a508c1970332) (ReplayFast.packedGroup 6 0x11a41a182f88c6f3aec72789771cca0fd431b858e91470f54024889d11461ea42544b8182d2076a5aac78d08a1298e215800514c606e22d5c1890a8e0ebc2d582e5079e0ac2440c883110225c2228c45116aa112a2c5c73f0951134605f84f709be2cf432b810f04be095415b8b1d12020f2c3c2424d89a215141ec824d0b152df620989610fe21c4a316cb030df218b45598458910f012426983d5110e0be25a8c11d023e2d441a547038cae043a345c9bf0d1518b6316870296f711642d64b7983a603a424446278c4e1bc40ee4b7595322c4a5b7c2170199150e2ce8d7889473c9c79483fd094612842a14a13946e284a3e3c7c70c112b966c68d8f0487090c57242ab831a0aaa5b5c25702152d4e65183308c6f2b5c31b89388c8735e46cb849316a60e92123cd8d1b1e0e9412382430b21129e78f88690d823c2478284a70c852da66c68d8f048e090c1a14b6792ee243c4344b638efe1e043004581901a16025adc7fb1e3d2d66397864e888f11345c2844696af38cc5858b0d1c8e167c5944b53900e10aa5a8c15b01552d3e68a8b01160634a44128b1a969b00f457f4b4b9c9e2cba5a3c48f14492d1627c869880eb01d440f4139827204d25a1cdb114052d0626b8a28967f351456942ed85da0bba59dca25178a288259bc5951a79198630b8660965f399456b42ed85fa0bb258dc65508552c6627c8afd856a1a6257ac04b00921762576ca371322289a256c4ad1e5127164bb8eb713892b0e35784d99d76253c4bb84d88e1b39a43528ad1129e3a4435d8ea50e192a6e2158d6c939716b44db8a24938b24e406549bb885619724cfce5b1cba1acc45e8b1e92eb123c51244ff89fe2c4a460c547115b16ac1e7485d915a28a2414ce3d1c9d208e75087d39cca2b5c74647a59cb60cd472e479190d62b5a397cd3b1a7a06e410487588df735b437d470d92221ac2350c90f1ec61a8237dcd770f8a360454d46eb9d4224ea370cdad05691b4e2158d6d1b011a8678f86439e5e175e2a6868085eb0bd4585453590522b5a17ac2f7166e0bd226cc6bb121e12ce3c886b0895b128425181da810315043c6865703fa0204321810e825b04b42748b0c894b1bdc49943cd909a28dc370437984aa043a15cc6d30dd609b2155c2050e19080636e87e90bce055432241618c520dca0a8ca9910b900fe0008900806b00fc01a412d95fe216c74c8b0905720aec33f80c10d062b545818d271a6226ec5698d710d0e2c6c78a8b11191e12b425284b1096612bc12780bf0402328c1428d6d14ee1a340b0887913860de45828d6102a204b412f880b100a204c5838d79040a28bc6d18db31b5a280c15a82eb0aca0aac4a5891d15da28b44f38901147611c437a826d06e60f340ae809b089a1284251853516190aae595885b0c161fa45868d1510a60aac1b08afc825b2c44127812c82a32c3457f8b1116362c2458182b9017e08040b084a5095a0de45828b2b02a212bc4058b070c7e136443c824f0f4a1fa448e85c089b3345415d867f01822b546938d3113762b4c6b8885b19460a146b68a771af228bc6d98a031b4636b415a85650d061a1c34682eb1026201412f8d6110f23a6478a8c8f096212cc12784d909ce0fc442983ed0556252c48e8aed145a279c4808a3b08e207e41b983610136272c08e81148a6b0d2c08a42ab9b463a0c5958f6313863c1443c895b0b36255430587ed1c8e394c348887507c62b443528e911d4a3aec17485350bae0aaa29ac87912b6255457689e706d211c455b88a90c2e1dd43bf861b140a0fbc29a8ac303a5175e1468617121222a2155c4590a6a0fbc06d87d30fbe0ff415586c90d7621ac3668ad71d1a3a8475b833b0ca6243c46045358bba27121f6c73f0d7214d40ac836082a3093c096c95b16060adc37d85cd0cce247457681d30dea04b4136862302a21e0407f83ee86f30ae40b0887916122c441278b010f4a247458287e90b8108e63f48b0482c32c2415c8b0316362c4457f84a509622c2c3978b21160200fc11c880b160e05841038205160a07443f4800106f217020b0cb03161208e44058b0716162bfc25884a5164215bc1008b1b095a12cc2578b0d007e0f5405f83f1064e0c2c4af816106c10de6480891d06cb1bd44cf423995fe12c43978239160105861f2834b02c2055c2fb420196120ae45818b1115fe12c41278665102225fc24b872f16020a4c1f686a115ea1e541bc820101ae248c3a8882312ea2adc564898f06ca255224bc95b10f2255215ccb0916362bfc25884b3095e0ae42eb8205160a125c58c8b0c892f12c425984af1602125c58680bf14ba0fc44b383b8965b2aa45518b1e963302fc1f8885315e70d841dc496796320d82427c3150c05125e58188110df90ae615d867f01821a0c56a8b031a4e34c44dd8ad31ae21a1c6d18a011d862c246478aff095e093c5838d771b0a2cb44008ca31b62216c597828514060f6c1ea8d6d05d638c46c084f905722c3457f8b0916062c44583880b0f2e02fc25884b300c6213c5858b1b049e1eec25684a5095e0fc41dc836102b22c1435c8a06857338c47418b0316222c1c4058b2d10b6328c4b38f630f7635dc2cd8e991a4e2c0468985b50ce636646d682b51c7627f472a8ad10d221a6c74886a51d4a3aec4bb83f5161a358446d85611e2a391c43586c715ae)))) (q (q (ReplayFast.packedGroup 6 0x2cf45888be313462c4c4c889a7083e2c245eb8aff1602093c0c284590f6607c424781c7178a093454e83ed038e02bc5888be31346107c580899116262c245eb80a915fe2c3459e818508b207c45e28ac70e7e0aac741824d1a2a23940608ad5134e35846b78a191b46137c27b8f631e0a391c78a859b0d063cdc30a858515163b0c17e80c504ea396c3c28e9915a625bc1ea83cb1ad60fbc718823f01b60ff414343ed817e0fc450d41c7849e2c245eb8b1117c6269c57f8b0d01522cf40c287b3091e02bc26f84f713462c4c4c8841f160215d40e38b1117c602a45848bd715fe093c4d38b0d167a06143d98a3114760adc387881708e21a8c3548372838f02fc1f8876307c9061605f844c815f2c145838b0d0152137c27b8b3d16222f8c4d18b13132226944d3841f16122f5c57f8b01049e1f2c1268185017e0fc41f6844d08b22f6451281f1091e13441b0818d02b206f405781c70e051ece50c8a2489a30fc454e84d0830b2c1c56689a70c5e18cc4068459143218d43f08ae1144a2a2c3d687b30f121dd43bb8a310a5a06123e5cb09161a02a426f84f7167a2c445f189a3162626444d289a7083e2f5c57f8b01049e15d434580bf07e20fb415b8a2504be123c0878763823a047c32b8b510ddf1e3424d8450889b02cc5f043ed90fa2f8450c40a981522c121d4c65711310d9e583863110160ea218bcd79116228bc6d88dad14062c62082c11b11f902a65848b0316222f8c4d18991134e107c5868bd715fe3c5468a88e501822b543418b01049e3cdc3778459143207c42ee8a25091e28ec5188d611ade1a1c3b1810516022c2457f8bd7161a2f8c20f8b111322268c5898b03134e1bbc50c84590bba093c512848f0ec634546b08a31147607c44d28f37016215d45bf8af1194609a44d68ad315662394060868315aa35bc3438da314022c0c5df88b11b62280c1758af110b6328c6bc8d271c8e166c30582b7050a1f8c409865d145e3a0c2388dad11360ad42b28e530d220f8c761887515a22c4c15b825f191e2c3457883f1017e216c6518bbf1af2368c5bf8f631e0a3a0c74886ab129e22840548311022a236c0434105820a328c13489ad15a635ac53b868d062e2f6405f885b19463a0c5898b031ec63c142cd83ed1d32228c718868f16922c4c1f6895b12aa25f41f7844d12b625544be8b0306ce1f2c402884f06d11f2e4ad895512fa1f843ff84711135113627e836102b2170422687e314160da423887ca96933b0c6d18bbf0b820adc6d88d79050a1f8c4098a03145e11c427c8dad11520ad430e8b48862f0fc405f8b13040e08145b283610fe2074429e85bf0c061cfc1f783170532085c58a4b4987fa1a623e5cab70f96186a427c4710f96213a082cb031022041257ec09903a12ace1f880bf040e08143f881d10c060c5c14c8a0596a20f9246dc0d90781228604b8e9910e2158433b88db074a00140dc489b8fc6256c4aa8369156e2a8c45483ef0eea213e502861a8ec72c0c583880b056d1bbe5848b1117c6268c7b18b1313223c1420f8b0d15fe3c542cd8d1511ca030456a8683160207cc05982d90c5e026c3188ca3160e35e413489ad15a635c445886870d1a02a43778b0917ae02cc16c8617049e256c43c895512f225f45128909147628c430587e3163e2a8c45446ef9d862f447188e830d1e0fc405f885b19463cdc74c8da3056e36c4142825f140628bc08a826709f236b408c84ad15f902a61f880bf162602c42ba8b7f056e097c0868311022a017418b811d023e180c0e8820502b202ac05486570f1a15541c5414b8dee0f4a082ca8b1606052c55985e1173e1bbc08283531142226c303471387e202fc1ab8207010e1e142c380d906260f922eec5dd0ec50bf617e83070b0d0c5659e8b7d05561fc43898bc503a2213c2c3414b960617845458105029622841f740c5818603145a487330fe20d8430183150785032e761886b15ae3a347538ebb12ee032c49c8eb71d323a820b1cb11159a058a5f1c24f0b5a2f5a5f0c2d90c5e026c3188b0707e22daa1e9cb070c660f4a41dcacd0dee20ea5efcebb1d323a925eec2990c052f6e1a5810e97b307543054bd7961a2c0458584d315fe01241ea82ec859b02640854041859a01025eac18f031a07425e9c8db0ac12f4616083d514e62f3e5bf8a5c8083063c02044ad895a3c9a5e6cda30dc12f1e7c682b0975b2c1c566880b17592f161ab8bc495f72b2457d4bc586c225841554bb196062c1c566880b0df22ec42c44bbf90160ada5decd9715112e2e5c58a2e97773a6475049b581360dca358c6bb1cd21ac456889b48ca3194415a44d99d4a13624bfc6f7177104c652189ad15a634545808a2f1b2e0cc411f8cb9026232da30ac97f092d058e0b1861496672ccc4f848eb959a1e241a988ea86230c44189810a89671aec2594bb994322c9c0e94bb78856196a4e2cea11d7627125d9cd6111b52ec63188b78975f3cac2d5c54d0b552eb637c85889757323c1674ba9960210bc21a81bb837a2cc40dd4ba584ea2b4a5d0c9ad15a52e762e68ba70c152e6e7338ad6972f097c44c4b95899617325c9c25f0b992b664878ad896ab1e2c5aa4b91883e101458b4b8d823e2e325c7c667131d2e36202878d070d2e2e2a18d9697132c0c6948825059d2e16433819e9707134c1ea80490582) (q (ReplayFast.packedGroup 6 0xc5434e8502829321f450c866d029219bc24486230a9603fc03e468d85da093c57f8b7f146e16b459d8391133a04ec50c8b0d160a2aac30b8a510b510be658480a916020be41768b7f049e2bfc51b8391144a04ec5398b0c85f32c3457f83d50092134c2028b7f016213c41608b8316060be4183868f160e1a342c28665018e0f02347caff017e202c25f81d50b991a361f882c109b6134c02483d50cf602fc55c82f88d07048c3c5467b8232047408d8b8c8cef256c50a8675973e181a176cb0115fe0bb4586464384961e32176cb0b07aa012426982ec892735e4583864314c6124a330cb371a75175e13b88088a0336346c785010f920da22b0c3b51e0a104c2b086ab15cd124679384911e51160669d87591a7915861da8f630d860b9415887d70a9a3cbc78f890f12ee3aec74c8ea48a7b1fec78f83b51e5e1b042eb44df86aa1ada268c1dd06a6182215cc9a705710bae34682ea894b2804175449d8d1a1a3a1d7ca010d1d0b961d782e4889b2b4434d441395a23a4a1f6cad11d210a9e1538ad48183030456a43cf9b66280a18bcd4715a50c563458b0885fb1a2c58442d995e22c2215dcbbf16110ad62c08b088557038c4f8429b8f2a2c0a13ac0b305b109362018191098a20f20e7c8d70cc1061620982aa81fb15d412640cb932e129201ac0bd0069031646c87c280fb018c14d406980d201f2054c0a9161902b6021811b03ce015403c40a9960a345447280c10d062b540548b0901960aec4d68ad31ae21a1c3318ca31602323c57f885b066235b453b868d049e2c445eb81cf030a2f44718868f018e02b41f8810510fa2bb405b80b3016a3b0c78a859b16563d8c07e8bd11c620fc46b6824f15da3c1406380b10aea368c3d985ad1b62123c20f8a0309f2358432d8b8b1b5a0ad471d89fd1caa2b44348869b1d0603147238e9117a238c471d8ec31c9e399456b86ab129e3cdc7468ea71d7625dc48788691e1224e475b8e991d4103f63898e831d320c546d18db1140613e46b68f051e6e16b46b0865b171636b415a86991e5212b44ea809702322e5c5bc40c59cb61e941858a04815b2c345828aff049e2c445848bd70152073c06381850b36032c07e8b0110fa2bb433181f1016e02d45958bb109ee2cf426f824d07e2093c2d6841f015a0d840ac818d018a272c28885f681fb345447280c115aa0aec4d68ad31ae2198c6518b01191e216c1988d6d14ee1bec6d98a0317a238c427c86830d0e1a341758d77160e093c43e8aed1e0a02dc05980b51d86031c79b80b10aea368c3d985ad1b5a123c20f89a3056a3d8c71d8b051ac227f472a8bb10b3a19745688691167a19dc34d856110d62b5c74986ab129e09d41f88b07159a396c72e83710f4a230c44a889316a2044c04d80fd0e8509d67238b070b3a368c6518d151602216c1988d770cba19dc2b086c70d963a3c7538ebb12ee243c4348f0912723adc74c8ea083e72ecc2b040cb849e2c445eb82fd160a2c3413a824f16222c245eb80a9039e031c0c28aff160207cc32f83f107da16b420f80cb09be2cf427b831507ca15d408e811f0cae1e3424d84508197093c5eb8b0116122bfc58881850152031c0e78275161a197c68a8f15191e0aec4d68ad307da3c145e88e3111ca03043418ad51ae21a1c42d8ca3066235b453b868d0d1e0fc4082813d16563d8c7238ec30b363cdc5818d270196093c5eb8b0116122bfc58881850152031c0e78275161a07cc32f8d151e2a323c15d89ad15a60fb42d6841f1e0a2f4471888e501821a0c56a8d710d0e216c65183311ada29dc346868f027a2cac7b18e471d86166c058857516fe368c6d88a0309f2394c34883171a4e2c0c6b68a2f171635e43268acd10161be43ef880711d61eaa18bcdad056a21d4568869b0156294458683f1020a3cdc1e58e831d221aac4a783171d323a9218bcebb12ee243c78f86c10d860ebc5e383cf0cf615342268f2e81973a0c0658b0316222b3440586f90f761eac3d788ea819735e45178db3140613e472986911b460f8c6d682b510ea2b4474886ab129e032c2b08bb3100e128c74c83168937126c24e834a81570fc4127813b06261fc451283e502b2123c08e811f01551136210812309590fb612789910b5909d613a8b0485fb11642d64275849e2c445848bd70152073c0c28aff161a2c1c13a8bd11c6235dc68a88e501821a0c2ce868915aa328c13489ad15a635c46c28d9b0d1a1a3c723885b16563d8c761859b16023cdc6d182fd132216b217ecdb11e0a280c27c8e530d220fb46bb8d1511ca03043418b070b3a1a2456a8ca304d226b45698d711b0a366c346868f1b62280c27c8e471ca61a44782885b1d86166c580824f1e6e21dc74183e30b5a269c22c8bb106ce323c4128d29169e19cc37d86750cee0ad42b0887515a23a4417e43ed91c20de406783671762323c6948b4f104a19cc37d86750cee0ad42b0887510d62b4456b869b1d261aac4a78d61059e3a3c7538ebb12ee243c4348f0912723adc74c8ea086f311645dc42fd8d563a644a7887084eb2c1c566865f07a611644bf41cf90f22474334866711c22ee20e3c80b0f2d061658989a30b5903160e7815f021e047408f86570dde0d2a056c3f1017e2c4c1268785079602bc2a08451015a14f2057c65706f22c72054cb05015e2c3405484df09ee) (ReplayFast.packedGroup 6 0x1d543ab8b1e857b09a432a429b9cd20fb2107ce990d9907f602483d501dd062619d83f4829324e42c74131860e2ae201cc4af007102c671886ca8157026c5d6408180ae01e201cc039161901fe7538eba80d325244c34039960a15d4054868d080a0bb41278b0109e22c0c2d68aff00722c1c2ae80810a1e2cac29489af1362114445582d908aa11fc23e823506960fc405f83e510120414185807f00d205242d2408185f238c46d18d1511ca030405484f11a4e34c45808b0905da1a345828a430caa0c5c6b8803911622d0c27c8b070aba35e40058687075e093c58185ad076a1014782859b1e6e3d8c6b08d6b1b02020431785850cc6116445580ab0a1a3a0c78b86651d8613c45818811049e1a742448173046a124c3708e3b1caa27f4348844d07da1aac4a786bb0d860b9415887d70a9a3cbc78f890f12ee3aec74c8ea48157157457f8b7116fe15d420280b1160211441c5847d040a081c5ce87f103aa180c0e880c70cca13c412783f10d3a09dc528805d05360f2c2d2825303fa045c1068006810300e46bc8d1511ca02a42788d271a622c04176868d191e290c32a8317160e35846b58d811ec60be47188da3018235c44588b4309f2002c34383af15fe136c5bf8575080a3c142cd8f370162328c1f880bf10b604c457186e10cba38ec72a89fd0d221134055873f0a82195c74183e507da0c4c18586ab1c8e396c7278b2f1d1a3a9c75d82e901022bfc05f83f10162136c32b83e5061604145b8824f074e0e443b8848f071211a445489290802169412981230bae0af2040cec314a20f2c11f8a6b010102ae05f83f10aba2dc45bf8575080a02c4228838b090209dc102820707ca02ac02e898682930f2c20040819d3221c201ccb0101522c24176868d160a323c57f824f09e22c0c2d684db1b462dfc2ba83b5080a3c1417c8e310b363cdc058859d017e202c15d85cd03aa35840a48a25091e00e42878b2b135e26c44248451136e3c5c480847f08fa056476183f10cf6020468a88e5018213c46938d311486195418b8d711ad6361c2c68b4309f2002c34383af1602216c6518ae30cb6365c3708e3b1caa1a444fe844d07e20f2c74185a507da1aac4a786bb03123a343658a6b0cba193c6bb81230371020652880f306261aa43f8403985da2c2405484f11606093c0a48a2514621a3424782f91c622c045828d61101617343f687e303aa0aec57f80bf0b3a16b426d859b1e6e02c404082b50c5a3c5c01c873f0df611c4454838916060aec57f869d0cf6140c3b882d90e021c0a01ccf63160210142478da31a2a239406084f11a4e34c45218655062e35c46b58d870b1a2d0c27c800b0d0e0ebc26d8b7f0aea093c0588451136e114c0ac838b1d862bfc782869d0cf60a6c01c83b507963a0c3c581fd1a7610ac32d8d970dc238ec72a89fd0d2211341f686ab129e1aec36182e505621f5c2a68f2f1e3e243c4bb8ebb1d4e3a343658a6b0cba35dc107821d000d02063468b09015213c4581824f029228942478d61160a202c2e681d516020bb457f80bf0b3a323c2d684db16e2368c5bf8575080a0be4718859b1e6e02c41f8867b0a8e141c33584471d86368c68a88e5018213c46938d311486195418b8d711ad6361c2c68b4309f2002c34383af1602216c6518ae30cb6365c3708e3b1caa1a444fe844d07e217340ea84db0aea02c422b8561010224bc34d8b2e888f1a6422381750e0205642448a5101e61fc403186a88a8f345447280c109e2349c6988c8f1486195418b8d711ad6361c2c68b4309f22c0457f885b19462b8c32d8d970dc238ec4fe8f6316e23c1422889b708a6115c0ac838b0cde3b0c47280c11a62290c32a83171ae235ac6c3858d168613e40058687075e3954348844d076a3a0c1f686ab129e1aec36182e505621f5c2a68f2f1e3e243c4bb8ebb1d323a920c4cea71d7625dc4878f1f1e5e15340c482e5056222b42a38f2b1e363c2449c8eb71d323a82381c84108451bee5658ae08ddf34ec0fe8d3c8d9715445cd8e470d8d1aa601b81128d37391c7274081886a34544728d271a62290c32a83171ad62c0442d8ca315c6196c6cb86e11c761e2c0408d3b036a193c0218a6b033e15441048123165e1fdc4f0466b9606202c2e681d505762bfc05f8b7f0aea10141d983a712b6180c33580f101e61a640cf803d071202242c581d1108207e4480403994a203cc01c87f08cdf2bfc1d983a70c0603c4079803d0fd5052605484f116120bb458182bb049e21dc0a4868b0d3a140a0a4c2f91c62368c68a88e5018202a42788d271a622c0458482ed0d1a2c146478a430caa0c5c6b88d611ad6361c2c68b4309f2002c34383af1c8e394c34888791d8604ec58182bb10162bfc05f859d049e16b426d8b7116fe15d41da84051e0a166c79b80b1194605241f8885b14a22b8c09b87010cb63a0c1558d9707c61b8471d88751c9e0fb4355894f0d3211fc22b866f0e5e1aec7b1864f13fe29ac44586c71cba2e6c3658e8d0d9e3a9c75b8ebd067624e44878f091e3e20b478d8bae8d332c0c228873f0a0e15040ba86570912188c03180ff07ca281a337cf051a2a23940608d311486195418b8d711ad6361c2c68b4309f2002c34383af1c8e394c34883e310ea0fb4355894f160211fc397864f14d619ba347c73f115119be74c88708a97))) (q (q (ReplayFast.packedGroup 6 0x2c4c58288cd10922c5a0ecc06104ae0d2c3fc83e507f6067c2f383f9013602640018397081e0d4c51f81d886f32c2c261856f064e1f2c5888033160a1fa41f883790e0a023c1a584f30fed022e0198b13160a2a64045837980662334589433f8afe1e3a162c33f10710a3e1a28378806700cc57f407b80f611220b5c1d50e0900ce0b580610066102c274857f07e202fc13e8b050fd21c14090828f02d615fc05f83f1160a1fa43828121081609f403080330b9a284416285f904be25444a989471616043451f809b0aee0b342f9428f897a123c2618b0b12b621e42bb82cd052e026c146828f06b20fbc33a8b9f1082211c30884d106c21dec0fc8b24851f102c2bf827d09d212f4261848f1616256c3f488790aee04844ad88c90be50766147881d03b117ce1f786750c5a2e7c423868d160d12d6433895682d700cc332840b09d215fc58282c50c8900ce57f84e9081615fc2f984bd091e09f437280610f1e29741f880bf06ae0d5458287e90e0a046406e80bd03a217340b585cd125a097c019416b960e12d40b582050e622be42fb470580c22e4c08746e5960a1fa43ca4091863a024418c45f38afe17ca325c25f0e6917ce508878f15fd02f605e85f28c8b232425e86150dc918e61f186a48c431f040ee460f87aa0d842b045f987aa28442b045e984ba0ab22f3c1910e0e07822dcc9c103a105e60bc83df0e8d0eee39983ba8a93185c2a445938fd21b8c2f3457d8c3a1002260c2a3098115de3b48b0a8ae722342f1455791922a7c4928a7e896b095c2dc44578ab60fdc1564447932a111a21fc6391485109e3a785e888332a641f743c790be1882137c92504dd08061008b0486b70a8c4de42e386a6109c0ee42e1853a076a166cb050dba179c0aa8644852b1b7422b405b85aa016a0cbc98f0e0902365898a990f91022e4c48b1281072c440b8890480b7016c57f405f83de076a02dc05b1626233402f8ac1011e2c1202fc08b05c2065c588805f04ae01841f8810d0132023427480830ae502360468418832f1f2c582408b811612d40cb426f92420d4c2e482e2832f2bfc02d8b13119a065c560808f1609065e0cb808b01060b82047c98b1625020e588817104ae018427485770afa02fc1f883e51012020c08f808f0fed07b649c88231d6d065e3ca87e91609023e2ab82cd015e07b40f0408b95fe2c2c170805b01160f1c02d82911616256c51f826f10f21fd42fc825700c22c4c46684e909de2c4404789af1362098c48083f1017e0c8408688091172026c10b860f03b9023e1be8b0481170b8402d8b13119a13a41ad806104ae1e3c1f8808f021a022c14a8099032d09be585887b04dd0f1e58988cd0c290d6e3ca87e916090b86582805b10862c1a14bcb930215065e14b835a80b70b5402d408381060c6202dc40b0afe016a0a9c6670b25016e57f84e900b62db425e8a1109d2016c5b684bd0506065c1e3412f96223c5c1da882a80b7016c5858a3f12b62324582829110f21fd457f812f0dba19d2097c8c90c2a2c1427487e900c2256c4648b0505220fc405f86750efa085c3ff8b0680b713a402d8b6d097a2844170405b961628fc57f8b0b04fa2c143f4829109d21e3c52e835914220f6c25e843f00b61b7433a85c909aa04bc2f2405b94220d6458287e9024a178c325805b06c21df40a98b068ceb0fbc1a986748efb2c1422b864501c60aac3be83ee82a708140a9489b886611da440c345155d103e0cc840e8bf317e4585473582e61cd41354875905e34a2438c7e90b991d963b28470867b18e44378b3e8673018419e8339015d124e40185cc88cb059c48243c787aa124a171c46509a90b861f884e9137a0f1c04182e105c6124c0cb84bc8f1f0b543c7435d931e255214bc29706b921ae2ae8478909f1fa4305483d9ad61efc37046398cb22cfc31c8316903708b42384809811e2f6a3ffcb15011f023c04f83248ff304644f647f79622059c240881e859b06640cb81d101920b323f5c3f1154115ce1418573081f065c0e8405f80be103a3e5c7e90f2911566b08d6b08aa2c123e4c5c7179617123e1c11913251e563058ba70b991e4e6cb83ce8ec721f45bd418b8316076a3aec41f1441052e5838acd02951d5e02483d501e11c6638c8b068eab2bfc6478a4c8e8739a422641499d420522390ca6b0b3a2c12096c12d015119ce58286730b3a29aa2ecc9830bb11c4e42688b28e1f254415b418196062c1c58886f90f76162431e813f03011c0e4408b3a8df7202c0ea85cc87d700143c443bf87960fac1df46cb819a08244f046a987961e2a34dc6e10d3335ac3e2468d94f2134228aca190a29184e1a9875d08e100264be8acb1036002226fc2d109bd060630981810e8e0772337c2850cb90b963f685cc85630b94158466b90f2289230ac6650c2919466c08b3f1ad5136635284d88c5b1cfc54c8ac68baf2c1c405830a8b4b2aac2c745439512150c328458f8c3a2c8a0c3c7f9030e108a2c6ceb70675158605f895e8a8f159472945039d720cea257cb6f13c1021e103808686172c1c37687af06150f7e5d183de892703244af44578f12191222ac65b1715114e28b872103aa0e24076436d840e0db2228c6690cce240438f8447908a23c2200c7890f25052675d8eb712ee05221c8c49315bd0c2e1ef8ba30ea50be63e286e085db) (ReplayFast.packedGroup 6 0x368c37049f3931e11644ae4937961e108c1eb89368b6303c42cb85b08e9713cc2ae8b11118e1d2c1a849cb934616ba354c3d90d5100be07884bf005d200e58788c908451f4616187d08fc336146cd417b95762b2c0bd4761946e272a3adcd3b1a7a1d6c3b08b1e8ecf200c3f041df93ee1d9a0afc15f03bd073e0e780cb131d27c609d82c3167505861a9816103b9272e3e0848f13962c2a0f3c05903ce0782483c9071625132624784c9145127b6586829f07cd27ae0ee87890c561eaa0cbca5b032d27a6583880d0c6605324e5ca85139513de27b82ac9397123c3e082ee93832c3472380cd0d2d26ae43c8a37072d14f620f853d1355205e564881714b22b822e8c5d11625247e127891e8b23299c2c883a4930f2a3c55a85c692bb296c5104897947e261a44ac897112a178a3e8c4c310c909fe13f8bdc8ecb037c06b80e3159a0b8a1bbc9a706ed0dee1bd876482af055c5534549882a25721cecb010fd20e72274cb050fd21522246ce990b363a8475d8eb712ee24e4243c3f509d109de13b8487091a195a2cacd3d1a7636346c78a750fa21652263c6e30bc503be57f81d50fd2131c07749b7800629aa4d6c53d162126ae2018b10800729d4001499590160ada4c9cf1508d63c5a4c5c4050f16113a1bcc5c306f1000e2ce83a5160e000c53381da8bbf2c0c2ef874f06a10bfe5808a8105fd262630e860891872694461498790f20e5a4c1cb090cca208a4bfcb09101a21c211ccb0904721e523b3c76715ba017a2d8c4bf0b621c8a24dc49b0cad1a665828d610d3125be58386f310161e241ef45d19332174217fcb0110660bfa37fc6ff150d257626482c310c90dbe1b7853c8ba32a5c2e8440f84c62c4a1cac2cb081d01560f380550236010c1ca8078881b07442068aac8bb32c2c4ad85d8926f18141c480ee92532c442ae84051155241e56085ce841f083c75c490584be0ada47ec17302e21622479c0331601237612b806103c11cd65218734910b22141988b0089e713cc5678b1091b726ac14882ee91a7074c2f0872a854f0a9c69d80c111ca34546898b611a7922262478a4e8cdb031c33646a38d462c3a137c26f160105160a28b0e858b0b1458643c7878e2c12346c0b50d19183e160860e8403080458046758cea2c3a37dc6fb1611114646484508be7234c2f945cb91a6172a166c2cd160115de2bb8b00879b2aac1e645f78816107c202888914d905e616a85f6829f053c0bc47cb8f962c223abc75715fd07f60fe8afe86db0db4589458f8b1e2c3a172c2e5161116962d28b0e91b3298457d48d7977e2c22461c8cb164d22e64668b2a916f093c53245d1962617445e185c4857f23745834279857e09e2049c0bb01250f7e58383df0c7901de12f80768aaf155c587479b85ae1e6a3cac79516110b6e16d89c089bf106c26f462f919e18ba3a3c747067922d600d801700bd22ce010801d00bd22b658884050ae1228e024870891433c1456c4891809603ba232c6d708c919de33b8b0e81132bfc08c80890ee121ee4f48b08901316bc58840479616011c404485f93322a1a384c7091601213e19d8eb71d72166c74286cc9073295c238482b909e2c22411c84f1611202619687228fff2a7c5528b1e8e6b2b8c39a47c98f922c4a3facb1108ee2d74239476f881609f2392c1d3143226fc39242339e2a3c2c4798f1b1e622ba209cc76f09a90196032804f046501ce0c88b0080af2c3403580730686015a09ac135027204cc0cf47db87e201840284615919218523d3c7a7162109061a582410cad0e5e1cb8a248c97192c3e7cb5f03ad1f0651c8a3716020124585464d961a13c4030864d07cd0cf619e8ba084f30a7c13c47a7853a0e023becb070f461c622a4c54916091da651b8a228e8f2cfc2da8ba08e6b349c5818b011a2616d458d44c189822462398cb110aba241a323c9910c8d022e1a58277011509ee18186d504f6166c74241d9962207640ed438783b60a2c1c345cb8be61b82232c7e90b950a6658881db033e119202bc9eb063a015c02e81db0532074237ac2570ff1172e2e58b048beb00dc0e845b985a616e2049c0930be90f8626283e08c1b2c243f188030c191b96402881308e11a8e2388a6e8d1b1bd43d3405b80b62c4a340cb0d049e099418c864d96e60c6a1cbcbc9144509ce1cb88b504e5191e52d8a28867b19fc5818d291a620cf2322cd6b1162361c400461183aa182a2fcc0c707710f5e4b783d680a707f402987568bef04ec16080a7161517ce521867f1a622cfc6b6864d17162c122a1c54d0d010f6e583880d0f9d0f1e3278542876f35e45e9421581322daa0ddc1bb16010846651885b11c507d658083b703ea217c4f941f596020edc1e341b987b62bfa02fcd3b1a7a06e458085b5160607d402f41bf842a0844085407781361a8c085402f837e01dc01745e79626237c277453d96262b044fc44e99e2e14f458844d192ba24da224c5c91121103e39384c9097900ce16a8032872f1e8c45b827286f32c2c52585d8858b04641a582c5053a0c6a02dc55d071500ce0198b13160a016c20f88cd162d016e0198b13160a016c466808c80b72c143f4805b0c1507660cf808b853a11da02dcaff018e2c1402d8379018e2c4458287e900662c4c274808b160e05c4466808f0fb6191c3fb809d120a0a8c14f81d90066)) (q (ReplayFast.packedGroup 6 0x1f2c3ec48b59b46345447280c1001635846b78687094a2d0c3228a43174109263438248914312944508b42915f2d0c2524249849212923f5c7eb1685228e43c8a22914335c4458489b84d219fa435cd711ada29da429cb071aee16743f0459194ea22d44fb8590905b0a2c2b74801801635c434347eb9ae2361440047d99946216c15947cf87e20ef23e6cd77160e002c34486870b3a358c6b747c5803e008400d84f3159a07623cecb11080606723b3c2c105aa225c5854073806601ca016c02d03b5193e0ea8794880f05b420343b78c9e0eda3a4cf050d56253c3ce88a08963093c2588a248e831fa4305473593ea2c02386c3f10e190996132824f1606075c5af891e8c972c0c12f81730c951c860c287f089ef131439384bc8147028c22743f78cce24044c788f085970f5416583bc84fb09f4479425d84ba0fdc27b43b78e420eda293c3c10a4e0ef21adc35b122d1c5e58788b916091c3603082148d8f203c23846b993b2274a31ec7730c791a7636789a0881b1c9c206446588ca2c122d8c5b102b61c22290c1d502ba1c5c29046998afe02320b1cb0309e205c40b1825700c21f3a348caab15dd083e74286cf041d197e3f187668cab18743d889270c11187e12f83de8c07226c30146079626098c1be45b7904a2c0a016c02d00620f922b4c8e7162513a627484d68a972e6c72386c68a570f542b042ad87ee13b4156416396060184278816287032c4414f83808a4b033c05c8b0912022652290c8a3160114665808a4b0b86178a286c0c7056d11565298a311459110607187cc8873093c2728b3a88632c4c466808e84d71f3c135442b9c8e2c3408b8697167213e20d5cb070aba06aa1dcc98d16150cc614884a8864b0f541608a5c86332c3c56d8600856b2c341f889ec850b2c0c69385b50f7d09263228b4284471fa45a68b00844310f42208b20843b06e43c2420d8e220c7a105cf05076a20b437487d8840f1cd432e41eb82e615a424441e190b2187a0cecb11053a11fc3fa41178d22391c72941099ac2191201ec03d194609a45d0810915fe328c22a885b0509042601e8ca304d22e8422a8d1516022094215875480df0874111810a807b00f45888b0115fe290c5d0845502122d3c5828d611ad627e4586819d17a202fc1f88b0b00de1e6c05e82490afe00042d789a7118901be5218ba115fe2c345828455169e00f45888d151a4e01bc32a842b11661f7c40386f907e202fc58488110e822b3410e822313d600141a5811700c61e5a0ceca43174211543248b4e8337197c22c406f960a34545808ba10caa20f42ca842a807b00f4586406994861952020c1eb0c0d00f601e8ba1148500f66d186e1007a2c0434c806908aa2bfc42d80411a2a2c0432489fc808302fc5828b09007a290c6d186e10d3235846b589ff040e115457f885b00de010468a8b0117a20fc43f88b0b03360fc4103855d00de063c03084f104ae02f438881170aea15ec14f827708f1066e6938655085634ec3ef88070dde16540cd819d107a202c58781e1161e14941ac85bf07de07ac33a41e194a2161c1ec83cb0a1a15ec15b898b050a2bac65189bf11960512034cb0300c213c40b882570f9d00f65218ba108aa01a401e8ca315fe216c142403d974211545a78d1500d2349c32a842b160200f40f0820b05ae2c32105c24905a22c320f0cb09160a165441e81e104922bfc4298b0c83d70a4435c41e1901600042a582b6837715d42bd8b1c8213003c00a824880d32e840348da30d321b8205ec7f10f362bca042c06107e20432034cba1160a095c0b88205040e1154580882508562d3c584803d0082345457f8c8f149a02f457f8811040a081c2ae8b0102121a740348205040e1fc4586406992921c441b08001137e1bcc3a481eb138e2c04034808508f213c4586410990220ada05ec83d14ea02f458684f100c21fc41f881e110d60c940528706817b02f4388829f161902f64a482d7161902162188439037500f60208d15160200f4583855d160a35846d186e114862e8422a883d1ad62d3c2ca8a75041610ac32a8d27049e296c04e8b0d0e0e237201ec03d174a11545a78a42807b00f405e8a05010a137c58640bd807a04245218ba1017a1152084cb0d07e2093c5028a5b053e27b418c820d140a0d540208109077214645218da308da2e843708221160a22bc3e2420d994609a45d0845515fe216c14240bd9a2a2c0457f8c8f10b60cc415a8ca2807b00f402e8b0c807b2c0457f803d017a0b5c586404180822e9422a8b4f1485058e581817111d101c627c86971ca60f8c3864041808210145884041808219245038011001a14ac290807102c61fc458641638fd62c32020cb05194609a45d08455140e00440388d15160208342028ca304d22e845848455140e14ac2908071083e010437c880b16021f7c403882502c6037c505416394b6058a020c42b194609a468a86551a4e102c20f8b0100822572106cb07107a36342ca820d0856195469380c90b6e0fc45864a0b959a27aa41ecd791ac2368c41e439187221b82020c011008203241c68b0a940f1044502c2491742290a124ca05179907260e48248940b1c4434c47bf9a622cfa105cb071af2082c3df4a0387aa0eea500cda3168527fe111820d1af21efe6c687be93fb323c5a949f9840e1f145e6445588aa) (ReplayFast.packedGroup 6 0x152c74646519a6225621b8cb07159a1bc20efc29b07da0dc43d28a0d03be1942499cda300e10dbe6bc836e9223217c4378a9a8edf2c2c160832d13191c863cd8bc480e3133c4528b4300e108560c2821503a1050656481408bd30b542bf876e8aab032438681d0871715541c545919d0a0a6a2accb2f0825106658788cd083111ae16a827c87ff1c34390420f841e0f9a18ec0c70c15099651b84d7144500b6127826501220c740b2802c835f1fdc0ec41a3835e068c1ff43cf9af2360423583ce87e715641f985e88967151c1f644a1941a164442540519c76078a001cf151d063c1474c8a2b05363a9475d805112ee2cbc4878e4f096638ec7938f29141a1284504800286c71cf41b1436f95360dba357ca9b176d1596317828e83c722844f5415f83c6057a25ccd791b022c1c3c983cf0b2211ae6b089ba88c71aec14d89108677203c13942c997b21c22119c9971265083e231846b04d5082e7538a1a8333093c2718a208313204437e8d15062d00566938b031186238c00a4029919a2a32011ce990b363a8475d8eb7031100360cc8b03160a22140ca8b01161a00a450a8023105e2c1c57f885b1e0a344c47282851a4e01a44968da310e226b45a18e331c762284585859f0a6a15947418e8d1d4e35846bc85b5137627143918b6914d62d5c3678ebd041e0cec487800b0d0e0bac27c8513161e1abc723800d0e2e3d8c65184b9191e3c1474c859b061a0b247848f210d82082c11949c5942a2c2c1ea8afe80a32c3c741859b1d1a2712016c051005928560ca8b0103322c0c0068b0516121fa4418891d0c15112e04f844a935b22c4322882f1ac50fb614d887307d924b62da8a9b0725244675289110a850e4e2da8da3160a20bc6bc836f9b02212a013c15d0e6900360ca819916022c0c0068b07105e2c12006c027032a2c040cc8b03001a2c1458487e915fe00941c98b0d12521e741a583f107c901362e4804c80cf23241f74011960e025c033400f8ab2154c58e400d83322c0c01380250052004400781f1001a2c4c50a8393125a2c1c2e6860b15fe097c58687f906de237c58884e312960fc44e382d300ee02440ed82a3122a13cc4d688aa8dbf13cc45544499602292c36f8833089207723cecb1109c61e72243cebd1d6e194c19d848694373c1410786cf12723af47848b66942b2c240ca8b010fd22c124d6c41f080626b2357ce3d1c8e1e447278e8d08263a9c35782e90b363aea1b7cb0906de199c3054885961219942c2441988322c3a37fc6ff16250ee650c83b88c27214c6b18644845f38ec442422b80c6184a085c22b045e042a508caff10b6323c6518da3160216d46898b0503e6282e4178d78940f27440e94a0584be202c033c067022927fe58087e9106927f60dc83bc8d3b38f42a8420f8d3a083a237cb1108de2e1c239464b8c6a0afc325863a93f3368c5a149f79ec6147c7b049e193c22c2c2cf8b0c819b03345864513939a1132287c50f0a26161a4facb0b03b60d0c4c649ed862e0a1468a498d87aa2632461cd27118527ae1f689cd9c8e393a0bbc17716ee0c6a4e3c3f102090fee04c8061069602ec1fd482d96160c9c41642f396160c9c14582f2802b2a6c431885e80272c3400a80130fe20ad24d0c3171ad50bd614582f48cb3097c15b43178cb22cfc18b89cd00d10e1e233838684d709ac581484b9ac22c1450686e10b3a35e44dd473d85822c3238ac2c1161915562aa855b10fd0b36166873d03ba1c5442549958686263602287228273172409c4959967e21bc13444a78ff6129a4aac95912a9262e4dd886f0cb9105e38381db03de1cd211bc417053e08da4a4cb1109c61fd23eaca4b0fa9184e030848886f30de458542ed924a0bb430941ab840a06aa263cb011496131a2c9c593160124d65a1842a899f21c445842d3961a0b4c26781d09263186c49a893103b922ce45986ca923f01a44dd44c78b86131a479c84d12b617ea475cb0710161622469c44f16da112a465cd810f2509a61348b3f062e273415e48c3913634c418b82851a2a0af22dbc85f153634542da85b71a2509263428248915f21ac438868710a622ba452c86b10e21a1c45888ae8117022c58842b391360aca1f6ce6b07d9104e7358412889b39ac22645659cd2104a08bc565022d22862b28e5489f313e408b488589f239521e7cd99079d1b866cc86e0854f0a9c6b74877854e35c2005c2a7001503060608d6e90e303046b8486b8182002a32dc8850cb51976442865c90bf22146b646599486196233fca430cfd09a613486588f5f292c479420d8f5e23aa0e5c20d162507260e581c886df0dbc589480190e22c22348c995161117ce4df88d2878f17cc1e3468d81a21a32132ca5b04c914ae3488b0e82a323540a841eb858214aa0b6c16d03d51f3642f8b12880f063420344b1827612c23a0c7411611195631586548e8f21dc461414f829e2c1a223c8cb088d110606a8440894b368c521867f0182328c3ec885b0e8e200445084a5168621ac3e68885105e345244fc5c9114a227c33a48f38dc61c544268aab13a523c651f839691d30d1c1f748a1900222823f5cda31685131e58087e9098d1f366948b031946216c548433d9b4634a41538b071aee1f3452184a5067a1faa45acd61116a290c33f80c10016368c6b78687094a2d0c3228747191e))))) (q (q (q (ReplayFast.packedGroup 6 0x28dc092879b15562c442e885bf02f6061c05f8b0d07e22c3c0648b0b009616fc0888b07109a28dc46484d102a621e42ab85fb10f228dc3358a2304ca06844ce86690c1a0d720c3c5871492061c1b084a915ea07e430b8a18830f02fc1f88b0b0b7e2134278879b1556161c5248361095207e40a282170a2e26f40ea829d069905ee05f83f1161616fc4268a3712be0ef4468887915ea114c0c3416b9616213451b8aab08a6061a025cb07009604440648b0b161e18bc09d80b704c9012e5868b77027604445878b070d823d8c647867f10d616746bb868901922c2c4268a371c622c4427881250b36209479b8ca30fb2216c05f8b3f10e2214c24e816b00962cc457a85d90baa1c0476181a51c8e063c6d1899716860be427c8a2b1c76144c727819b00c22c1c3d886550c560484325817b0e09066e2578b2f03361aac7238e4f165e066c74c8ea50919063e08c84b482d72c3403080bf16ee04ec583811101922c2c51b8b1109e20494587818f02a6078c1d18a2309ae05ac334886d058a24142d3418f991e19fc4358b070b3a35dc34480c91c62049441287d9167e21c4429849d017e216c6518b0d16ee04ec0888b0f0d823d8c585884d146e2c44278859b0ba23cdc511841f031e06e41ec83a1073617ec1f989f91c8e368c4cb84f905f2008c72d8a410671063e088813b01922c2c51b8a23083e049405f8b0d16ee2c442e8818f0aea15ec0b5811d023e046c13b832f0aa6003c0f48119162213c40308b7705f611bc0b381db06660c6a0c7cda3031d0bee17d84cd0bdd0cbe588827709e2022c0b3881e82d705ac07840239d060f8c515829b0d5638ec5a58e3b1d063b0c011418f991e19fc4358b070b3a35dc34480c91c62049441287d9167e21c4429849d022227e405f8b0d1d062c3c585852b1d861b047b1859b15563cdc74c8d6108a635ac4f082f91c8e18da064cb11161a0cbc09285d100920b04064818f110a058a0c7cb0d17a21742064c2cd162207240648555031e25ca0e4c0bf03910cbe583832f090e199440682b6890f2c345e885d0865f2c3c583859d161a167c45a8125191e19fc2cd882519461f6442d8b3f10e2214c6d1899716860be408b8e991c8e151c3a186a51ac219745358e3d0f22066c752848707aa2c3c5558125009204445868b110ba2018416083f117a20c84229832f02a62324426895b10f2099438985bd0ce9121e5878b0702221b047b1859b1e6e2d5c7478ea1090e1b34741441d8cfe1f6459f885b1946265c2ce8da3141a263432d89c50421106e4268a3715562c4450088ac88030f8c3554381904a2a6c6d182f8839310740e442cd9622106c1c041a99a2a0c5a092cb0f024a26445808a390fd21b8c55582cc824b044458088370ba22c3c586812509d22f445854125824a2c1c2e88b0f15562c3458884f116021b8c0d48b11115a120c3ea41a997a22c2a092c1110ba22c3c5558b0d160228e42c987e90dc604942d0897f0c16200441780e7101e2f4458584010a321f545a0866d035222dc2a7867089d32c0437184e88a332aac5808a390fd21b8c0928518906f1fa430588fb12a6199c26b8a92822304444658b0c8e171e6c385411196022c3c0198b0c81b303640884191978a20da02ac19104ae0152295c9270c3a169429588d1043928565898ac5086123ae39b88ea8afb037c2be4a098cca031c3fc48dd9b460be2385cb110e160e040e845a782ce09aa246cb0f1d063a3424643f78cd2169c1fb4451971e1142465c5e90ba1156e5838d770b3a232a1aec36906b908f611e8b1284bb15ec2ad825c83932c4427883f10f4e0e040b8870d02c607243c9cbd511b90b3609282cc89731e4c2ce84b89403120c4e9492f8b9638ea41bc403160206440b88711106e10344978ba893d7002c3438d61054d27367198826933725ac095418983122e9221ecd290b9510a621e84290a6d1f8e57582d9092b266c24a42e785ce262a0cdc9cd082502de05a80b705f900be57f8b0116160124269802f05820f542cb418d8b5e1614362819a82bf06340af4571865a02b221cc95d123a235a21bcb11080a10e421b85708e7b01a41b7468b947a0e5a163c2c70c750a563f480d501c60a5231dc04909a60a0c59045b1936226bc34544938fc6124a0dbcb0115fe2c2c1ea80490e7a16c2017cb0115fe0f5402484d3036e1ccc01743eb83b60fac31d44419b1e11046c648f38042007c06645e581a603544f0401981be038c4f04017802e00640664551961e0d4c2e9409d9622171c20184f30139078e4798b0a829f2a6c6d182f8821338c405885510825040e4388109140103ae08180eb0bc905260a783cc80473a640f18e8d1d4a008c0a444d18fda28d42684713946e256c38943bb87aa0d841dd49c59a2a20bc69449979536217c4718d15105e34a2497c0950e0d248e2ed856490eb24446c0465d9aee2c1c4dd865d11c621d468a45198a32135c200c6170ba6248c20046379c761a5c1f18a2b07da1a94752863689d32c043f4851909d11b064cc88fe8ba7185c46788a8869f18ac1a743bb8e7a0eea210c0511d4a3aec4bb84a7121e24e478f8eb70d823a842a18e8d1e5e2cbc497842089fb2c4c56085d2847b2f1427e4007847a001a105ce8d041526365db884a8d633c5458889e10c821ac23d2cb0d07e2095c1ff802c8de3) (q (ReplayFast.packedGroup 6 0x9a44388853093a2c341f880330e0a3a0c79b81190242195472384af191e1d5434b891107c6156c515829b0d56253c6d182f91c76393c0648b2f1652082a02bcec30b363a0c257829b0d56253c03083f1160202fc2df8e990e8a3a943588139158613c41f3899303ad008e0978e311aee328c44d886b160e1674344885b161e166c761802d1e0a2c4478b83b5004615fc79b8da3075e015c5808d15035221c44298b4309f202f417c8e3b161a228428980cb0f362c44278806107e215ec2ba8405017e14a428d84070fee022c4ab810f04aa089440f846d0d520a7c2fa877081973d8c06586ab129e1aec2a18f2f1e3e243c4bb8ebb1d323a92056c3370159032e7188e3b1142368c583859d1aee216c651810914d6358409240bd90be323a02bc0230af615d40168b11080a2c1c05f87e9100220bc12f8057161a0fc403087050346047408f832f026a141c00784cd089d015e0978e311aee328c44d886b160e167434480231b460ebc4178d291a6225644388853168613e458787e90afe3cdc2bd8575005a2c441da84051e2e02fc42d859b1d863c1468982bd161a0fc4382811d023e0cbc74c851b001e3d8c0fb8a9b05f238ec45085130d4a253c35d85431e5e3c7c48789771d763a940848a6b1ac20492011c0231602015c2f48b0c80af3cdc0168023025e2c3c2cd8ec31e0a3a0c6b08e991e2e2c441da8d771946226c4358b070b3a1a247188d1504d221c4429849d1b462d0c27c83e30d4a253c35d885b1ad6049446e8a6b1c7601440588ea51d1a3aec750897700ad008e01187e916222c1c05f80cb06ae0d545ea8b0d07e202f42b585cc81972c345888a3f017e0e3427a83f3077e008c07e8b0f0b061fa4202812f160e0fc40308705052e0474197809b09e6003c325822d0b9a0cec40780ca8047008c74c8b0f0fd200b45888405025e38c405f8ca31d862c341f887050232046c0b589f71b4604420b5cb1109e206ba011c023067e2c32011c0bf071a04bc51f8b0f1e6e2c346bb8ca3113621ac583859d0d1238c4689826910e2214c24e87e9017e0fc410e87050aee04640908655191e12bc4fc84f9194609a442d885f1b0202fc10e8e310b3a166c6b0829505ce10645de8e471ec6008a097cbd1161904961738c8e822335dc44d886b160e167434483af1d06166c5808d13006609a479b887110a62d0c27c83e30e92014417c8d611ad5032e3bc852e81932c1c2ce8d771b4629ac6b082e680af3adc48789391e3e3c24797812f0b55012e58581850c760742016c111009605ac5868b0f0192174409280570276032c08885d1024a015c0168a39161a012c0b58b0f019222e40bd402d961e00b4088804b02d62c3406488b90276174409280570336260c065817a83372c34088804b02d62c3c06485d1024a015c09d80cb00962c34587811102d603242e8812500ae26440cd88b902762c2c02483d50f361c840c2876f0c761c8c11084d307821c440e8832705de0c24183809503b61c1c21d8445085a05942f885370426075a016c1250222012c0b58b0d161e0324585804907aa2aac09d80570ba202fc12b8bd1005a0214464894512a6220c04d827516822f643b087a9066103265558991146e213443c80c901721b6c11986b90ec506861598b3e819303242e8419b94b628a20c7c7e90f29061e3f4879482d702fc088804b13222a4c5868b0f1172015c09285d102d605ea016c25707e20184016417b96160b0402483d50e4203f426982ef16160b0402483d505e21e6c31d8221036e10b4388824b071505ae4c88a371445032e58581850c761cca02bc04b160e032c58780570c5e05ec09d81cf14322c2c58680bf02d505ee583804b101a032c22389bf056d015e587804b160e032c2e88057161a05240644057817e2c3c088804b160e032c4c88125161a0fc4030817b08a2257454989ab1676288c5ec89051616093c24787c103fa02143ed826b05821c2401b805682f7044402589910ba22f445858a37144505ae1ea804b019617443e78b7f078202dc1fc888110b224fa0a4c153131d032609d8bd1161621f450c83450c2e1cec053cbcf14a1016e4bc895480972c3c588812502221744586879b09e203245858a3700960b3438881490c5e05ac0bd8b7f1446029c20f843700b505ee08885d1161e2c4458684f101922c2c0258125029218bc0b580a70ba22c44586804b024a1e6c16687110aba08f20b5c87d1432135c36d841a82930b343cd8b1103921552025cb0f01922c2c4268111146e38c45888b0d0cfe166c5558125104a174479b8b070d823d8c025862f0c2a20347618e8312fe1f8c05b8da3067a34540d48d2909ae01a443881491536214c2ad82f909f238ec02883e30d56288c50c8e470db609b4727840513a6120c4f28e990ed63a944f08b2f0919012e0258111161e2c1c3608f63191e19fc435859d1aee1a240648e3116222c34278859b024a20942e88f3719461f6442d80bf07e2018459f887110a612740bd85750af6368c4cb8b4305f213e471d88a10a2605ac1d38e831d8601443558e470642393c74c8ea5091a2cbc72e85e500320ce43c48553080a11f43fb808b103e043c0b9861e82d717440bd8b7f161a012c5838b0f01922c2c4268a37024a2944464895b10f22bd40b5417b961a0fc405f804b160e2c3c0648b0b109a) (ReplayFast.packedGroup 6 0xd5474180f700b228fc3f4881701b6034c493861d0c52163c1b98aa307f225ec08481f90dae269c39985e30b7e19d444685050d6a1f1c58f41098c5218744938a3f0e8e1fa431785650e4a170c34a85e30ef6182207bc0f7016a1b5c15c885510a2178c4f083fd113e391c18b8e31126503de7418d1311ca016451f874700663cdc3f48e991e2a22e47b188170c5e166c78285650e4a170c49185e11c8e0f240ee83fd05c634a44f08317108e1d9455b887700d219d426789651ac2368c2308d6b176e09245a184a10d2e12cc1f184d881c3037458683f10b0d03765878043161a00cc09d88f080f301e45858bd1161901e606e80791602008c021803d0afe2c340c6816280f300f406e8b010aba1014587804311722c3427887210f362b1c0e582d100f103760c3802280f30a7c35b843308f1016651f87e91335010e01e8b1102e210142ae84dd00462c3c586881f059a1e9c23e80dd160203f40c287210f361c2c3998711012a05ac3838059008601e42ae840501c214dc2178435036a07543ca4079821215ec09a8079066e06ec12c824b046203da084c711160206142ae84050ada10bc21a864f036903de01b80f681bb1f2c01140cb9a2a0c5a041cb01162215742028083049a0b7c16e847f0321032647280c110d616746d18287134102b63ba87770a1500f6011803d161e02fc5838b0d159a052c31980c916fe02dc2b2834511022c2c1ba83d5015903265838b0d0c66203438c8acd0296205c31780c907aa0b041f883bc81932c2c3a38565143226fc5458627041a215c42388d1127e08744bd883f00ae1df2056c2c107f20f0202bc7ed147604aa01ecb07007a19fc6d1802312fe062445780ad1c6221c44298b4309f22c3c0708f630afe3cdc74c802d16220ed478b859b1d863c1474183e30d4a253c35d85431e5e3c7c48789771d763a9402882f91ac235aa01ec0bf1d3202b47188b0b005a2c441da84051e2e015c583859d1aee2c3c2cd8ec31e0a2c342f4879b1e6e3a0c01e8057161a1e6c58880c90a3a101c1b040c980462c1c27989e9161a02b45858b0f043a032c0568b0d09e6008c583880d13d2015c01680c9062e34540c78022819319fc3b589e11d0617a479b8e991c622c3c2cd8ec31c8e032201ec7f701ba0d8420385311b4619fc6b08f6310d603043448853075e2d0c01e84f9052a0f8c36587490536391c51540dd9d0602b45858023161e087406e8b070b3a35dc33f886b0d1200b458884050fee015c2f48f37015a38c458583b51e2e2c3c2cd8ec31e0a3d8c2998d610182214c24e803d052a1b2c723869707c61d2414d87eb145503862d888fe81bb2c1c1ed80ca807b19fc68a803d062e040c5a240cb8c5e258c47f84190cc6176c2de887d0e5103267b18b070b3a35dc435868910e2214c24e869707c61d2414d8a2b0ab635846b540ad97a22c3202bc023160225fc583402380462c2c5e88b0c804700b40118257017e2c343fc89c7095a3a6403083f1021e2f44718870d04ba2c3c05688b91ec6328c44d859b1d863c1464787d912b2015c41280fd07fe1c842f4879b16fa294479b82151d060374070827f06961c1c572816502b6391c15a8f151ac20324651889b10d621c43438da3075e1f643228b4309f228ac1f186a5129e1aec2a18f2f1e3e243c4bb8ebb1d4a01440ef841d1af103260da84cd093609042f840579946226c4358c8f0fb225644388687161a018405f802304ae0fc4087811d010a026c74c8bd11c621fe44e3825d161e02b445c8f6310b6166c761802d1e0a2c0468987e9147e00cc3aa885f1e6e29dc24e80c910fa391c06585ad16f63a0c46780570aea17346d18b4308560f8c352894f1602160c3f48d131d32166c7828d610402196c2508e3b1c9e108478a89db13ba246448b81b304dd015e5878023015a2c3405f89c704ae1fe403083f1021e2c043f480c9019600cc43e8b7b119e185c2568abd17a238c445c8f63017e0fc409d85bf1d06391c651889b10d61f644ac88710d0e216c689885f14ee127458080331e6e28fc3f48085013600b47828d610402196c25c842b14560f8c02b80d3124e042202bc0bf07e216fc1558b01147e0bfc02b41099312163c33a877b0ae5032e43e813b160228fc03083f104ae093c52d80910696085c0b281d70272105c0f786d709aa0d14447888d0ce903265868b0f160200cc47880ad8046095c05f8b11080a157458689c70ff205aa045c0611e4e3ca424c84ad093e02b40574023805a3c147618b0d1d0635dc651889b10d62c1c2ce8689025e38c40648d1504d221c4429849d0116368c5a184f907c62c3c2cd885b017a0be402886ab129e38ec01188b901963a0c2f48f371ec63b0c78280b11d1a3a9c75d8977121e21a478489391d6e3a6475040cb9b462c1c2ce8d7714d6358409240c981162094587802311723d8c0978e311aee328c44d886b160e167434480bf10b6166c761802d1e0a1fa458683f100c200cc38282971d063cdc478811902360484080809b027612b432a8bad1c8e12bc6948c8f1a62238c4ac8a9b10e229dc2ad849d09f228ac1f1829b0d56253c6d182f91c76393c5978e8d1d4e3aec4bb890f0d7a150c7978f1f041e3c52045cb0f004622e47b1812f1c6235dc651889b10d62c1c2ce8689017e216c2cd8ec3005a3c145808d130fd2))) (q (q (ReplayFast.packedGroup 6 0x9cc4f787a280b31dcc1ef400f8196000c58788c916222e44007825702e2157458684f1059a24a43d381d907f62f540f3400f961e166c651889b00b23454134887110a606940a48e31093a00b4065800311922c445c88b07161a02fc0078da3168613e47238a2b10b6209405e82f91c76144c7278b0b191e084c20986ab02a602bc4b183b51e2e3cdc7828e991d0606c2007cb1109e203741f8806101fa2c1c042810f0136046c08e811f065e13cc2a9800f0c9607a426687b5090a062a0a4cb0f005a000c4648b111722032c586857102d605fc283850903d502be334890480b32c3c00188c916222e440658b0d09e2016416689290f4e05c438383fb0f25016600187e9161a032c58788c916222e445838059160e000c3f48b0d01962c3c4648b111722059c18e84f100c200b41f8882f02910166585805902ce0c7458884f100c2000c58788c901fa0fc404280dd021e026c197811f0926182c2e684f30aa602bc4a5880f1036246a0bfc4d3070d059e12f85cc8293134c13581a3021e059c157834881972c0400187e903de032c4a5860a81972c3c58080cb161a05fc00188c904ae021404d83730b76328c689826911360524267802d112e1dbc25687671d322c2c2cf88b51c6622e442d8f370b363c14723869703ca08344ed89e314410836278835a83cb3c5464787551d06001c1e783e314561a9414d87a105d21aec0c382b102c615347978a710b1a3a84746820d0a6906c674687a11d420ba410a417f960e0526580800301962c3c42a8149072e28cc34587e9063a2c3403083f1052e026c0bf894b0c1505fe42a8acd11920dd448d89010e3a197c36340cb961a000c58788c916222e4406589290f4e076c080c0bf138d032e0018b010fd22c340308b1109e22c1c18e8b0f11922e441f88705052e046c090809b020205ac0cf865509e6032c585864d0546245c4a5860a81972c1c5888b010fd223244ad8a3f10f2016433588eb019625f40f2891905461934239857702e6059c1f540cb82fe246c06581e503ae06c447e42158d7616343504213800e0be46bb8b070f222cbc33985e5003234a43c485d710162784365820f87be1dac24089e481972074065420d9b46001c1c9843c8417226c43884cf132e29da100c86f0f7d07f60b182b083ef3a842f287d2834309a443781a083df254c41141e5960209bc36e837b0e69078e0e186a083c31afc0e183b51e2906ee78481ba8197032c0ee41df8abe3ae418641cf9d6e194a0e6c6d91e5907263fd8f208387243c35e41bb921e3c820d9cea71d7906be75286ac83573a9475e400b80161a220d2c86b0d0d066e005868683231a14343418f9ec21b0a0c6cf610cf906267b087d6830f3d8c361417b9ec619f20b1cf630fad052e3a58b02813b1f2404e41398ff22c32099c811140904be0f081d282571164503412581a615f2088c92105d904260c78b0881ef062458440e18ba62c3a06ec57b07e5032e09c8b00819307340e188bd0f72117425d40c388061f4203cc0b90d1901c611b8b10808706ac583403d800e196a011c4b31619001e18b885e8007000c589800711722c3a003c007161a2c44011800316261f2c5808b0f119a2c5c424858502c5008e0018b13004622e458740179626233400b4023817e001c0018b13161e233458689c70dea005e5888431172213cc0b5400780062c1c4218b0e80072c340018bd11615000e74c80070046010c001857f030e345447280cb1b462c3c317874700e222942678b43161a10ac7238d791d323cdc03c8f1511723d8c2cd8ec3005a3c1406980df074a030c7188a2b1d060f8c352894f007a005c25186bb0a863cbc78f890f12ee3aec75283ed141a36046b08d6a807b3d8c14d8ea51d7625dc25389391d6e3a847468b2f1c9e38ec5068d811ac235aa003c02d1e0a3b0c587859b0046010c001857f030e345447280cb1b4618bc3a38071114a133c5a1803d161a2c042158e8307c61a944a78e471af23cdc2bd857500f23c5445c8f63000e2f4458640079c6228ac0648a751ac235ac6c08a0d1c76393c21081e504960944099800681933c1432084af08c5030e5e88b0c816f2c043cd81d112c201242698283110e0ca4195834302b601ec321870880e3203405b8315173a116450387731075000e01e80dd16022c340618b0b007a03745808b0d00061c841f885868007000c016803d008603745808b0d018638c42f48f370e421e6c6d18d1511ca061474c80791e2a2c3c45c8f630b363b0c78282d10fe21ccc38880951d06190425780c91c8e01c418b40c99d32391c6b080c88007008c5878043007a03745808b0d018638c42f48f371b46345403c88b91ec6166c7618e4701ee038418b88e510d6037c06983a51af21a241d78e83005a000a07bce471d06037c06983a511ca21ac6d188b91ec6166c0168565062e21c434383af016e35e400140e1901a1ec441d4003899e2d0c27c83e3000635846b540039b02283400140c38e421e6c0c283d506c60eec1e180c30822148c18081850e2a221c1418a0281bb2c3406e8bd116150376586803d01ba03843cd8bc507e2161a001cf051d321a944a78f151d06000c25980171d4a128c56140e181ba28fc58780430e8e2c340198f370fd23a6403c8f1511723d8c01e80230c5e166c761802d1e0a344c47280e111a2) (ReplayFast.packedGroup 6 0x36c06a881904b90b1e2e4842680cf256c03342c592b6185c481426b8ab209ac10142bf900e2ccc2c0404d809a2c0215cc7d304d60a4a15ac8c31a4e2c0c5808d130b6a0af4369423d8b3601fa119c78b0fe9073614f85b8831b08cc35f818d0562062411e8f2b039a01cc782419b854e066a159c87703350aae0168876854b090443b42998d5e212a14bc977031d0a564be88d885170d944f940c19ac2030212ac7a10375078622f85ea831f0fd40c741bb929e25dc143403782c60ac200bc01703763c540f083b5006d063e12a828a802f2d6c35f818f0562062411b892b002d0a4e34e86f085173c14139428992ee09ca106c59b04190a1e53881c3006d0106587835f06a60102139c1bb03c2061c13982b0806f063c11b8036808f011c5b482f515c90a0e5148a251106116213acaf7148d09ce0b18237002e0ed478a881484df14e45cc829284db10141a3426b91e600644db4269924a24843cf885c84cb068443a425d8f12077437687aa84b33cac11e421d9d32087212bcd610c8907f64a7897703f909565ad86bf030e0ac40b18073046d07f653881c302f608dc0fe425194e208dc0b1424d878e0edc71e82888193179400c80c8805b19fc01680708483230c44d8650831b3cc40c640179e62005a11ecf310acd05ee797817a846f3cbc00b42339e163c6a118cf090dd108b671e88a0844b3cdc46041879e6e061a0c7cf37031d088679b8678835f1d0c0d7421d889a06ba10cc3e3035d08563a186a484271134352420d889a1aaa003c00714ed082e54d8a768407152c20942018a963a3a0f7c89115fd057e0af8b8883c71b24586402f83c600ba097c8a9025d07a648e83f68197032c53441e79316081a0bbc177161907962498b0883c706842db400994be00220ebc7270a91074e4648a4883932c3c555875e814302841c741b79a7634f437782028363261c589415f82be0b3a097c8db0c09005600a88e3025d0696397867283430684038408b811607ca0d1cb071aee167453d418b87722c2a064ce5b1cba1acc064845d0c422c7a0afc15f16510156589826300a9061633f831710e2001c53b8b4300a20a6c04585ca8303001c6c04149961e11c40a4417f96222c0c52d818082e329ac2ca81f282d72c3c202855d06d623a2017c98d0b6a165468a802e82cf2c1c31587b1057d059642087e70709057e479872e82932cb4300413993f60f32097cd81072104ae5dd81b2821f283c432410985aa2192077c3890631037658381d30de60f7a060c0c10349032e58584c305860a2c19382f6816f101440440b180c616ca057c4590b5d02a612f822a810b349c0428b02813b28c452a866a811723cc00c872e810b2c0468985b5123d020e78581c880e70ed44a040718cfe27b202ccb13158a0162030c8771161016646685c680ab2c4c562804f9626237c2e7404b9626237c4d18906806f06241584033991e24bc727402f807a2832016c201062d005e79b854c801f2c24001c003161e003c00b8b0d00e600cc016800f161e2c3401985e9160100b6589837d142a268c5838431162213cc30a817100e2193c0174017801e000c00b85e708162c3c2bf846b1619005e00b8b011622003c016805502e2095c2728b0f000623245c880bf006e15fc041403796262a64410809d02720a62016cb0f160e210c00b8b01001e17a45864017801e2c3c0198b0c801f00b45878003001e18545858017058e0124269864f0e12056439981b6805b0424007401796020424007401396262ad4218400f961a003c08c80bf0fb60fc437a8957009e005c580877107aa2c2c02c802d1e0a2c3c2cd8003001e2c3405f86f5160e1f6c00b8b011d06368c651889b10b6323c0d0887110a62d0c252811907e2255c02787711a2a1d541c0811707c60f5471880510d563a643d082e91c7620940a980af12c629d479b80130b1a3a8474680b114d6358432e40178fd2059a009cf0516223c5c1da81e2801f000c58788c9001e210c0468b07161a040400b400f806e00b40018b0f0196003c5868e9900c2061412b88b9104a216c6518f370b36232478280fd0e4202fc1ff825d138e1c343cd83f1010a1e940458b7d0096368c2aa809b12b6225c43c827f051a345405b88e10f661c1c0ed82691c62085c0ad81651d06391c0098c8f0eaa3c54252820b168610ac1f186a501ba042c21c806f0432075c29b85f1086602a206ec36f1c76008c72787a105d21aec0c382b102c615347978a710b1a3a847468b2f1cba17944498674817b17ac1528888806f032c0078b0d00060164585876f09a60124160882d03b6056c01b895303de0b2201bc0cb001e2c3402c8b0b005a1dbc26982c1105a076c1ea804905e20cac1948b2105220b1c3cd80bf00c22c1c5668b0f000610e406e808502be02f40e8894b006e03bc30540bd82b60fc43cd80bf01fa0184042810f02be026c08e860f0af6126c3c6891711a60a8c05e40dd961e000c0a980af08b204bc4e88a230a42059a05ec6810eb901665838acd161e000c43c8397147628c402c897912fa252c3d189050cbe02145968471163e026c30d89cf13aa27645104059800621e45878b0702a61d1c1cb8a3114762b3446484970cd224045bd812b0dee093c52c80bd04be01640b340bd80062c3c4ad83f1017e01845838085021e026c090864b0f5a)) (q (ReplayFast.packedGroup 6 0x16e4489803b0551063e12d82ac82b7391c4134081807e0d645bf8b0b07aa2c445868b0900062c0c19280bf031e056c584800316062c2c01f8b7f161a0c944428ca310b62c3c2cd8e831d320d6416083d51622349c64788e30102012449484d30b2e094a0c7cb07101620bc436852505761734580894703aa012410c87a9039225c2040cb09161622d4586859f1c8e1a5c31c80031a4e2c0c4428ca3054a230c78b8e331b462c040408a11135a24b434e8b570de22d0c02886cf0d9a08f428181cf031d056e585803f16fe2c441aa8357161a075c58084e3017e0b041ea80d302b504965558b070b3a35dc58480031a4e2c0c6d18ca3059a283441381a50fa6049468a40fb82f6035e12c8232806f2c4478b83b5006d034e37e87cb03fd02c606b80d302321fe41f2825f016103462c68e991d41022e3e9808b0de100fe5858b0d007e0f541608a50807f2c2401f8b0700062c0c436852504d22c240018b03007e2c1c292886d10160adc2e6888501f6296c3de8797123a03445848003160600fc583882f160203ec52d8b0f1616202c15b891d09921ef437c85cd161a0124161825481a327cc13a870312ba034403e877f0f0225344a181e1054109a63038b0e81f72c445848003160600fc5838b0d161620bc58080490df6202c15b81e510da14942e687ed161e09e407d850d1192086658584d300920f544a380530f52086207dc80b0a1a2bac555870309ae25c407d8a5f108a09a449b427996160c6c586412f8fda2c1c58186f91016232414a83df04aa1ddc3ba87bb107204ba0d2cd77160e1f4c37888f30032069212ac37111920f7c1a9877505f500fe585803f07aa2c341608a5084a318e412a40599b460614647404b84a20ac201fc03f00b22c3c586804796162c240018b03117209e446b82b704be201417b804905e23c140238b090fd2182a023cd151612000c6938b03110a328c15e8e990b362c2c2cf8e831c8e38cc6d188c300c22d0c515829b0f4222d434b863905d2134c0248d7907aa0b0405f80470b2e1fe402f836f104e1f4c750804b16ae0bcc53542f796122c043f4860a85e735844dd42f1852a232452d8647155617b44c884d1167627c4247826905ee263a13ccb0900062c0c48e895312b9012e74c859b109e1b340e78272807f0164585804b06362c3201ac7e906ee00fa006c00d006900fe2e0803f0e2108ce0b182b082630af4017882700fd01665858b0d058201645848b1100062c0c442813116262c3458788c9172224a458584d300920bcc1a58b1107aa07ac1f880bf061a03f42bd80930e460f940918329060a08ca02ccb0b161a0b0402c8b0d02622c2458087e9162624a458586fd0c16097c50483d513ea254c184815a84a70d2c58483d5017e13ec5ca81ff84be1fe2098cb0f161a016458582c101e32c2458580031606221454c88c901022c443ee8b911156134c02482f3069602ee5858b0907aa0fc405f830d172a097c3e1409396160f5405f813105e102065848b1115321f7458082dd0dfa23b458b825f080a28244a9830680b32c2c586805906362c4a02ccb0b064e012458480031606221458788c9161a2c4454c87dd08061e7413c88ab069601643ce88ab06962c2c588827905b6138c161857f03ae1c4404c80bb0a7e024c08a81db02b6096c04040598b8a0dfc02c89af12020adc5ec83d504be12dc07680f100ca05bc489408184a602040ff83dc864f2c2c586832706362c4a193cb01161e23245868b0b05ba2c5c18dc57f03d501fe3e982b911e60c6a033c8271d06019c03f87d3057223cc5ac431b80322d6216ecb0905ba23b20cbcb090bda065c333882a86332ac4581431590520a4c59c87d283df18e414d81ee82a72c3c0a9895b10f2258c20c86690bb9014e5858053061b2c2c1ea804905822a0a170cb0f05c20afa06ccb0315d60512027cb0f12b62c4c54c80c5135e2104027890b1005021e043809901b10c26127897510590c1e4558b0b05821dbc17389f5049e2d1c4164125824a2782180cb0b058e1eda092c6e30fd20492170c9650eb501d603a8b10836b1f7c15f415b9622157420288ab132a0b9a03ac15b090201d40da42878c7201440f7c94f0f4225dc5888f17076a0a1a095c29b025505a6588881f129205a4170414794ce29d447b8ae481c70e240f74067961e038c06b814700323a0c03f87d300ce2732145c6690cce24741454037902a05ec12c803685f71ddc09742f9904e1cf201ec03d14190a2643c87868433101423384690522162a026ca3f009a019a0d9cea11e0a08640d9894f05110ad66bc8b071a4e2c0468982b5057a128201ec85b0079019e0338b0e8103046c022832d01010bde30b812e85eb2eac366421d9ac2081a0feca3f0bee1e1c10e8a2483ef3a0c02881ab043207f20d5ce8300a2209c7418b0f0f4206ac0fb814685df2c3c403875b15460fba163cb010b921d3c3cc82c685db12544b8421d849e0b9a095c21d0fa604aa173c8ab03b106ee58883b51e2e0144200894f050e25dc74c87a0825704ac0dd42c7858e2c02107cb0d160e179400c86cb13c21e2410742c980e2349c58188e305910b8e6bb8b071c622c2c14987d3116619ca16fcd27160609740b842dd8cce19a413142cd9946230c6938b0304220b260c088630da5097642d82068273264409c40d581c6) (ReplayFast.packedGroup 6 0x70411481c5124207643518a0902462104449825f04b61e2c37385fd13ca03e41f74087892e0adc4bc836904be1b9411d87f90cee0384173819f0522020426d84ed0e62137c0f88afd07510206131887b073223e201fcb0f11922c24006803512b6015c0018b0310f202743b48b3b155612544ce8901092e0adc05f803f0dca1ce439589850b461844071407d90f20b743fe4079883e02da02ac8c301ee328a01acb0f119200344ad80351612000c5818055052a21e402b8747056e240448e89e700f2173443d847116c501d63ef82ee80ab2c4458684e30aba0154262840b006a2c240018b030afe02fc16a83f109c221944428193141e0adc08083c505ce282409186a91292207c0e6821b0129019658184410fbe349c5818da3076e29ac68a8a0b040d00fe5e0884d155600fa02acb09160200d43f485cc80932c042bf816b008f28fc16340359d322c240018d2716062044651800d006a01d468a82bd008e230c4058d7910b6368c64782cd0722391c5868049008e00d45848b0f1172000c58188110202097c05f87f901023c54256859b1d06202c651889b1b46230c4528d2700c22d0c08b86391e0a008c3d082e90d76003403a8d151af2216c032825f1612000c5818811161a02fc3fc804701fa04041f8857f05aa003401a80751a2a2c3c45c82db08162324741803b1946202c6bc885b1a4e368c02a80fd0afe0b5426282db08163a0c587885b001a2c240018d271b4621946b08193141e0b7c30785610c5a072c52083151c620f2c2c7827f1d4206dc257807c80ab024c0c98a0f0c1e15843168ac71c620f2c043858f0a8201540db8727095e3584750827f00f9024e58480031606003403a8d15161e256c02b8879098a23242cd8e831022328c4058d791a4e368c25e812d052219dc49386e50cc211540f9891d062a125c75089091ac2073c14686cd08b2078c2ee824680cb205407d8a7100ca1632040c57f05aa131416d840b0aba21940cf8193141e0db40e581cd04fe2e04430407d95ca077a03acb0f0e8e2c243f483771202182a032cea1062a08740b840559d062c0c4088ca3101635e441382b91ac2081a023c035001a2c2400180471605014e72380228093003401a8b090006270c581404796122c04418891d1055010e10a8873042500fe1468909058900ee2bc84e708ad00d65888b0d09c610542ae8b0900062c0c408825f07e202fc08087c305cd00760bd881501ad003601f801d006a2c345858bd11612000c581801d14b60034583880b0df2188c3cb87bb110a20bc43685250b9a1fb401d8b0b161a0b0c58480031606007452d800d160e20bc580852510da11642648049101607942e6812f161d00ee3818283034e02f403e40359626239c277400d96162c345e8801d161a00ec58480031606221401f800d003a2c3458788b9006900ee0238b0e806b0b6c1aa871108162c2c16184d300922dfc1ab835501fa283c1ca863f03f6139c32b8092801b2c345858bd116022c240018b03003a00343f4828b0b8100365858b0d17a22c3c2cd8e3316122c2c45a8da30006349c68988e516062c042da87bf105e01845a184f91d323a0c31c84c3161a0b0c41683d5028e1dbc6bc801d0e2e167c442819719463c1415e82b502b601443e987a101a23a84174803b1e2a29c435f800d006a2c240018b03110a00fc1d883ab06b2007452d8b0d041202c408c87f907ca097c03182b71296052a01ac4ad02f60ac40b18259102a073c3668b5705e629aa006c03b1e2a2c3c2cd8e3316122c2c45a8da30006349c68988e516062c042da87bf105e01845a184f9007e3a647418639003a065c782888519460ad402887a105d22c342cf815b0fa6034453886bf1d42102c38b8b7f001a00d431f885b07620eac26182c3105a0f540a3876f1af20ddc29b85451ac2014c58480031606221400e8b0d1616025c3fc81230266096c43f82b7008615ba029c4ad02f60ac40b18259102a0bd40e74043852207a201dcb0f16122c2c0018b03160220bc01f801d032e2c345bf800d006a0d8426182c3105a1dbc1ac855d02de09b411a8243105e2c241bb87e90dfa182c1a0825f03d2252c02188f5136900765868b0900062c0c01f8b0b1622020458988e7003a2c1c405882f017e173458081d50092134c0298b0f011e2e442798074803b2c2c58682c11612020401f8b1311ce2c440018b03003a134c4168b0f162e10c41bf8b91135e13cc16c88ab069602ea00ec01d1612020401f8b1311ce1f3401d8ec31e0a22d471980031a4e2c0c6d18b011a261f2c417843f19460ad40308b4309f201542cd81bb1d05015658480031b4602045898b010f96328c581882f056a38cc6938d13087e01845a1822f161622d427c801d00763b0c588803f11ce1f341da8f051e2e2c342cf8e850256391c413401d961a2c24040803f1626239c3b78b1100062c0c20180cb003a01545808b0f162e0dfc4d782d900c9032e58884e305ce10244104065823202ea02acb09161a1fa418e80d280772c240018b0301022c4c5858b0d00aa2c1c0788b0d1612020401f8b1311ce2c2c26182c3105a14f4588803b01022c4c16e837d161d00ee5808049161e2c5c421843106fe26bc279890111560f5415b8bd90696272407680cb04be00ec0b7806481e32c3c16080f080ab21b429280548077)))) (q (q (ReplayFast.packedGroup 6 0x88c1b0809503a102c60278aff17a22c32050c0bf15fd00a6562802881073a642cd86ea809f0024582404b9276070c0418231046e3cac11082250561011654a89990051009e38b8b11161a01140138b00808b2bfc0228b07001e2c12022c04516222c1445c8b0e8013002457f404985b60d82022caff008a0024582404595fe2c3416a857f161e2c2401383251616105452e81b90f1e14c413e8b03160a2c0458487e9106a0122013cb0915fe0b5420a857f00961314087878e800725445828009009a2c04584866700062c0c013894712a6013c37e81ad160a2c24580887b11f62c2c589824513fe1fa45878a990e360c045228013083205943514027809e0284589802715822c42013c0a11626251c0268b01160a003447d8b090cce009c1c48b0f15321194453402792a22c14050804d160223ec58486670dfe130c589800316061fa400680b1009e2b1458384f3128e2c3c54c808d0e3602dc0228005055e20cc013404587aa031c0268b01069603d402281db01a62c3205bc8ab161902c602780a11626100c5608b1081430024582404f961225443338669009e0024582404f92da2c4a026cb0915fe012c58980091609012e58780b1009e012c34c8b0480972c44201804b009e0eb41d380bb161e02c40268aff160a003454c8a7d016e256c3ee890d014202fc08c80ef0ee102860cf81691619012e0508b03160e02c405d8ac50b9e21b4025404f817602c4065804f161e02ec058808d1609032e5838ac50b9e0284581880b056e21b43338262809f013c58640bd8d06067a027c0bd01762c3c57f80bf07e207ac585861502022c1458884e30806013a05ec0bb161e2bfc05f80b101422c0c1cf83ab160a29f40468b17158a2c4420f8b07110a02dc58684e3009d02ee57f8009160902de57f80bf009a026c08d87ef0b821994133825f0b9902c657f88df16260024582404d809a02dc58680a116062c442018b0715fe02fc05883f109c619240808b05009f2c3c58988df001a29f41bf804f09e6240417386590f8502de05885e6809b0284581880b009a252c15b404d81622c4c46f804d158a24540be80a1160626c4480803c81632bfc0048b04814300fc582409f9946216c0d04093962213c40ce4067891e28fc0338b0a8103237c589407d94321db42f94075924225ec1b94067858220b2032cb030e9e03ac1a8404d96262b142e7404b8a4a098a01fc00315fd00f6584880b056d00e668a803c801f003c4178b028007000c584401d94e2007201bcb010b920e7200ccb290032057a017ca17030500265848003160600bc0048b0710161be41ef85d7001a2c3c464895b16062c2440585cd0eea1ddc3de8142801300bc584800316062c1c405800d00123c5c5888b0d005e2c240018b030bae2c1c4178d1511ca2c04405859d1aee00346938da305aa138c2bf8415110a06a4286870f1946323c43b88af10b60b6c00382c9161e3a0c0a98b43141a166c08b8e47004610041da84c5041e087425e8a6b0326283c18a860f12be08f47188b290d9e16341fa86bb006a3c145388037039e3a643664009813a149400485cd0e1e21b40f287ed160e202c58784710cee210406e87750eee22a201ac00d1612000c06c402f80fa2c347418b0900062c0c0068035007e3c1458788c90b36256c02b88851946230c44d885b10f202746938da3017e00bc2d78289052a0e5c48e8b011a2a125c46b82b7057a391c4bc85011af20184452825f100a1b9403a8b430ff22cb433b836f0856323c2c7889d004607cc2578d611c62100418a86d10abe019c2c681cf05d209ca017cb0900062c0c01a8885161a04041f880bf00fa003403c8b0f1192256c02b8879013a2c442ae804d01fa028458480031606003401a8b0f007e2c34442810116221574026807d1ac2368c65188c31a4e0a9412b8b4305660bac1da89291e2e0fc474180791e0a23242cd895b00ae216c04e8c8f042200bc08b80811a2a391c011840101260ecc01c8b090006349c5818885191e08446d18ca310b600bc741859b001a08240328315047a0ba474c86bb1d42061c2c6804a80730b9c0cf81db049e00e440f8291013e05cc33b83210dca08aa049c03f1612000c581800d006a2c3c586888502022c442ae804d01fa24a41f880bf00fa01e40c78093161a2c240018b03006a2214588855d161e166c6d18ca3118601f469382a5007e095c5a182b305d6323c1088d6110b60034080804d005e045c7418e47004610040408d15076a3c5c782820900ca0c5411e82e90d76061c1588163046e0344538409385ce067c0ed824f09b61cc440f866b091e024c1b0805d010e0f92050c497056e25f44bc825f100a1b9458f87f9029219dc11d82e7033e07f41c4829109b613b440f80390cae024c1cf8770810f06fc0434093863e290410d821f07510196464895b1a4e2c0c6d183b700ca0afa043c11f023a19ec32b878d0141020658480031606003401a8b0d110a04042ae887903fa282412f86fc809b23244ad8879160227fc51f81fd009a0b1c1048b9f0e8901f601a8b09161e22e4588855d00062c0c006807d16022c34494887b153201e4464895b00ae221404e80bf07e2040407e80871612000c581888502020fc405f88b9162221ec54c88c9001a256c02b8879013a199c334894b04c6020445188f90332) (q (ReplayFast.packedGroup 6 0x4ca037c1630c622c3c4678acd161a1be452d8aff02ca2c2c05f83f11612202c1b3822b0f7a188c3d5815506a6033c05c869100f2231409b806f02161a3c01e4165961a2bfc2928bd082c700fc58240b7810602da008ce830021057e27c822f104e080c109805482b71e840a9412f901a18cc0974153810602820a8c03f1a4e27aa04cc3b50131038623880e0829700fc69381451a2a01a200acda3007e349c00a8b02827300fc58187df0271052601f8d2716062bfc16c821082732c3c01f8b03001a0b844b58138828f08540d7859b0b2102063c18080828b00fc4178b0280ab253c02a41438d9624f40f6405593660002026c03f118601543e58ca2804f00c40138901009902760e38b028103368c506405b809a0024582404d960a00fc5818081009a00342e0887b056e06c443c809d00b61fb450f413d88fe112a026c04d16021d045824139836a2c3a09ac00d028a2bfa02bc96b00ad04ce006873a80ab00fc02a413192b627f2097c4f30aba18d204ac20f0019005e04a8016825b1ebc006412b85fe003208fc675001904761f7800c8087010c5864079881601e208dc1d307a22c4a087c26f160503f62a8800c806f00dc006403b84b600ea07dc2c7001903e609c800c81ef00fc15a40f584ca0b22070c0e1001903ce0048151162503c62c7800c81df169400640ed862a2c32007c00f15fd038e4ff800c81bb131c00640d995fe22d206bc645049224d2069c2930105034605f8afe813329c4000c6bb013208dc00082b081970d642b440c59ac22c1401f8d27033502f66b08b05007e349c153400d801a2bfa000c1890002058a00ec001003902ee5628b12816f00040d940b1800207da050c001052d02660008186812b0004139408993962c4a043c8cd162501d6000842880bf00040e5404f919a2c4a025c0010c7d01160008ac6807b000429b4031935e2c4a015cabf162500a646a8b12804f26c458940118fa6020a003c62900e9000658280b1007e001c5848001161e2a645818585109221ec585870100ae233447c802701622c2c58488490b5a295458788cd0d261a7c3cf8399084617f444588931445001e01380b11616013c584803f1606272c58880110aba2bfc0008701161e015c54c88cd07960f64050887b161a04041f88029009e009c57f8001161e2c340588b0b161200fc58189cb162200442cd8e311b46349c651824105660ebc44d885b0202157474183cb07b23c5c0508e471d86107c4cc8f05191e0ed4455800704be202c3fc8d79099e270417380cd05922d0c27684db145608fc14d8a0d0802209c4a787d30d7608f44bb8a71046e088415882251e56205449d8e991d41001e01380b11616013c01f8b0313962c444cc83b5191e3c1457f8b0f0b3638c46d18d271946090415983af054a216c7418f171c8e3b0c37e8b011a2a001c5a184f914560614200894f0d763584098823d12ee29c411b822105620894795881512763a6475040298b5a093c3cf85a308460a4403c88ab033a0b9c1a580d30ff2048c1f28b0104b62d5405e847b08ee0c3c2874011809e009c57f8001161e2a6474180b116161c04584803f1606272c78b8b111a4e391c5868e311b463b0c5838d77158a00f4007880b0b3a06a4014800b0ea601146478b011a2a21dc3098849075e3c145a18ca3076a13e4515885b030a06045068827041a0b8c4a7823d08321aec4bb85e5100e29c433982371652088436782b113520892000c02701622c2c027803f1606272c58880a1161a00041f88527027600440258199135e013c5848027007e2c0c583880b0b9a075405083f10a4e2bfc0078b0101fa00f456280b1161601e409d803113962c441278b7109da0c4c0cc89b1005605d413b87ef170a044a025c0b11c62391c0278da300222c1c2ce802716122bfc0078d150002216c6bb8ca3007e2c0c6478181141a209c69382a510a62d0c515824105660ebc27c880b0b9a0b945808ac50ea62c2c4e58b11161a02841f8852702f20ed403c8f0500623b0c02581d5004e013c584803f160602c458580a107e2149c03c82d705a200c44e58b1110f62bfc240847f069603cc3f78389033e02244338b0f03a2044c4668a9900c60c3c454846d0f3e05b2025c47508ee3a640b9829d061e0e0c107809b0ab2044c0d78d610232253c12e805f14d6068c13d8303161e3a0c0d583150d9e140c2cd804a805700fc5bc813d0b110046013804f161200fc58180b116162c34050800107e2149c03c82d705a200c44e58b1115fe04043888011004e013c584803f160602c45858b0d014200041f8852702f201e401889cb11562c4457f87e9160203f401584ed09b60c4c25883e5091e04d41a58087103d00ae58688ab02020b441f8819d00560b9c1a5830f012e044a008c5cd04be202c00882e7033e0c4439880990fe10006586804f161200fc58180a10062009c0588b0b13962bfc2c288110f2a21242d6824f012a00040588b0b054603145874001804e2c2401f8b0301622c2c03c80010b0a21242d6824f0f2a20444e580a115fe11b401581730501025646281f9016e0fc429382d1012a01e4455819d05ce0d2c3f74031809e146c28f878480572c445868b0908da05bc04a82e70fde00ac0188176816f00fc5818b07158a2bdc379863c812b2c240ea84bf04461c440ea8b09097e) (ReplayFast.packedGroup 6 0x2c0416a804d012e344c74c8ec30042050c4728285160616d46938da31c8e0be200dc01b12ee1e8414d8e471455006e0328f050036007c25681c30f3a2bfc045833f06aa0fc458780330816025c5818b09003a296c78a829d0aba11fc430803d02e6086c10f87110912204403c406b960e202c0358b0916062c1c4058a5b04c101ae58884e3053a11fc3e2846f02e613ac41989270c561304169806b027900ce58080630066025c5818b091022018c2bf808b15fe0b5400280bf07e21a9c5248091049e138c588810f013500ce72380971a4e2c0468988e5050a0acc4388b030b6a022c2bf8aff1d320b5400d801f00ca12b47828ec3004224f44798da31946216c19283f1057a38c40488e8304160ebc2718b4313823c5451586390536253c3d086bb12ee007404187d30065019605480cb00ca03bc582406595fe15fc58682d501322c2c054835706aa025c587884d07e202fc09880a50116029c0658005015e077457f857f16160fc416a80bf026221345848a3701d601942dc81f9026a2c12032cb0b109a041c5818b01089220cc2e480650fe61f942ff8813117609c445f87ff124a168a052cb0d07e22c2c16a8b091622138c14e8a3701220c8c1698063066a02942fd846f143a05b2057cb0f01f22c12054cb0d15fe022c19f409b8bbe058204ccb0d01162f4457f4097807e2c12045c009160901e602e810c809b2c2c261882c804f009c0048b0480532c3c74c859b04a1008e014804d15fe008c5808b0d00f22c1c3fc825f0dfa2c1203cc02316020514582404d817e2bfa014c02316021f2c5824027961e009c0148b171609008e0118b0480873c1404c40239d0601340118b0d008600241f88aff017e01bc5888119080a01e42ae87f907ca048c113825b103e1aa4053830f062611b203cce99127a010c011800915fe2c345e88e311b4605441d7806f1622328c01f88c31a4e21dc12b8b4309f218e41da8f171d8629d40938b0f1aee323c1668a0d00a21e844bb856300022d6c041829314d63584103404d9d32010c011800915fe2c345e88e311b4605441d7803f1a4e328c4618061168613e449e806f1d0618e46bc8f171d8629d40938b0f1ac2391c6478207002a29ac02888270de2056a021caff004604646518e99024e24f4587801712d22c1401f8b0d009a03644218b170f9a349c6d18b071af201840138f051686025c76180bf191e045400a8e8304be045c14385cd1c620f54265402380462c14016cb0f12d200fc58b862f16061b142074023961e01e430a8ec300de3c5c5888e99127a082457f8da300462c1401f8b0d0c5e2c0c69382ab005a391c362887b02960ed412b8d611686035c0448f05008627847418639129e000453889770f420a6c5158bd11c61010e01f8b0f0c2a368c69382ab005a035c0378b1104ae2d0c1da8e471606015c58686331d863c5c74c893d0fbe035414c8acb1576151c4cf8043129e000453889770f420a6c7414089807e0bb4581402380f201bc5888d791b463a6449e83b5160a358405e80c5007e29d43f08d2716860bac038883d022e08e468a80691d0618e4723803f16062c3c30a86c50c5e368c761806f1e2e3a6401187a112ee02842b18083000203b45388a6b1e0a26ec51b84951a7a2d0416c872d11dd01e60068b04802f005c581803f160901de2cd8bde80df005c581803f16090156028840080333a640a34017802e2644586808914b62c3c57f8b05001a00242f68a130a2a04ec4678079014d005e5868aff10b602bc044806f1af2368c05c8bd1161616bc4d389a5160a0b6465188c3002e03dc6478014802f2bfc52d806f160e2c3458480b9017e0fc40448bd1161616bc4d389a5160a0b640588e471c62368c0578d271946230c0308b431ac202f406b8b0f00ae3b0c782885b1af2209c02a8f1513b627744ef859b0152006412f880510263a0c02980770802018c4a786250222022c57f806f160e022458680b914b62c2405f83f117a22c2c2d789a7134a2c1416c80b100aa3c547418019102620144ef80a913ae276c7238e31104e2c3c02b8121002e1f4c2f284af133e033c06d813f154624c200bc0b9161a01bc0448ec315fe2f4458585af134e269416c8d61017a368c0578ca31186035c7418d2700c22d0c0298b0f1e0a166c200894f047a25dc04180168117226404d8e9912321e8446789770ec6005c3c38c8f01062c0468a808a80ef204c4028b0f00ae2bfc1f280771d32048406787d3016d033e257853b133d0066586808915fe02e45e88b0b0b5e296c0378b07017e0fc44d389a5160a0b6405880551e2a277c7238e31104e368c0578d271946230c0308b431456358405e80d7020a3b0c782885b1af22c3c244862301fe323c12382070dfa29ac1358b011a2a083400c894f040208f44bb8083002d02c60828f29095a2754054c1190ff202a41f240559c8e2c340448aff01722f447188da3015e349c0378b0b0b5e269c4d28b0505b2328c46180611686358405e80d713d60ebc6bc8e9915fe2f44718882714563b0c782885b00aa328c49e8a7502be29ac337405580aa085c0584055961e03342cd82150ab2015205cc08900122c12057c03f16090226044800d160901be58784ff160a2c2401f809d01722c2c03780af01d2235a05cc0b9161e03cc58240b9961a2f4457f40798c2e))) (q (q (ReplayFast.packedGroup 6 0x1bc58880070aba323c33f80c1075e345418b88710c262d0c21586391c8e28ac5808b07101613cc78b8b0d004e3b0c0118aff0c5618cc24884af0536216c3d0897707ea00045ad8083160a1d4c092401b80e2027c39b83d2802b000c0058a5514be2c24585806f1622001c2ae8b07160a2c3c02b8aab10f60384044400b80062c2c0058003003600545848b0b00de2c44003855d160e202c51b8b0d004e2bfc15b8a25026e04ec05389b90b51006e00a8003161628dc5138b0d15fe2c24001802700de2c44003855d0276029c01a8b04802b000c5858b0f119e002e51b85ad133a1eca003cd61160a00fc6938003161201bc5888da3000e2d0c71880bd00160ebc27c84051c8e28ac587859b1d323c5c58680271d86008c57f8e830c72323c038801516162c240018495007e349c7188a2b161e166c74c806f1e2e009c7618da315fe202c2ce8aeb10020bf45808d151946216c01c8059104e1e8403f8152802b2c1c6bc88ab0f06033414d87a10142020c3e988270dc202141c880690422345440887e90b99002e0c881511ac500266bc8014800f02f4582803f00e2095a001cb0d15fe000c0658b0500120cfa001cb050016001c588855d082a000c00d857f15fe0074022803d06ae0d54507820503a21ccc5808025125208e4010401d803e1cfc01f8b03001a007408e802f0012000c57f8a0f067d00be0238b00803f00fc58180071622138c005855d082a0b54001857f1612038c507819500be0a7c301401d961e0b5457f800907ae029a003c007161e007416a8aff07ae029a003c037005e007c5818b09160a038c2058033161e032c0038003023a2e7c2558040806f00bc5808b05001a007c5818a3f01f500ce57f801d067d00be00e8aff0006283c19f4007803a000c03680330076007c5818b0100060574582800d16121fa439a874d0ea20e14071802f00162c3c205806d05aa006c2bf8aff01960d541b08733004a00dc39f8b9f15522a8c02483f10262047c148804b01be001c581404b804212ac03d4049961e0d4c0ee874510ae211c09888950a5a18641fc81408077007419f8afe806f2c3c1a9800d01e204740ee8bb512d62594098889510ae0fe430c88c71592116a017c00b161e102c001857f1612110c55580450196283c0778b0101c600dc06e812d01fa1c7a010c3f11629001e4088006803f00fc582401d80122c12001c003007e2c12001c01d0afe000c5888415161a0424005855d003e000c58884150afe2c342628108803f2c0403a8239009100765848b0f160a000c78b8b11076a3c140048ec30b363a0c74c8da3018a2c342bf80c31c620ebc6b080bd082a04242628d1311ca349c5818b010b6a1efc3228b4309f218e44a786bb01c6002c494800d00d20a6402887a112ee00740a18e47104d000e2058002800f2c0404d8007130207d2001cb0d00060b54587857f161209f4582800d161218545818aff067e007c0fc837700662c0200fcb090c5e1d1c58188110016220403e85e116022c0c2058a5b141e0d541ab8aff091205cc00f85b880070b54587800b003615fc5848aff0202012405f83f10076000c02d83e9067e029c1ec827d03f6012c5818b1d0cae0082001cb050afe0b540fd803f16062bfc16a8003014e0f642bf80bf07d20fc42fc800b00760124080801b1612012c0178b1c80930fc457f80bf05aa002c1028b0500120cfc4b380a6805f195c010c1230092076c02e815706c1002e0058b03007e2c12005cb051b4635dc0108d27160e1674005806115fe00242bf8b0d05aa161c06882cb1c620ebc587800d02620ef40178acd162201341aa835701963b0c58485d7082a138c78b8e830b363a6440580351e0a0ed427b8b011a2603ec2da842511ca01a408f8285108e2104081814f12de216c27c805100aa26fc64787a1129e328c4bb86bb03e6034c00e406187e22c32017cb0d07e22c340178b090afe2c3c582841509c6018400482d515fe161c1ab835509ed018616a800d160228fc1f88b0710162c0421280c70bae003408d813100c100be58280091612175c0068b0f161a0b542bf8aff07e2161c05f80cb0262018c584857f161a0b545878b0500122bfc5888bd1160e008400683f1017e04c41b386f902ce175c405803303f202740bf828f143203940174063960228fc030c0fb02ce2cd201acb070bae00d2026c4150afe123c51f8109141e2c02010c03f1609006e586801b161e025c5848aff05aa01340108b051606038c580873f011615fc05f833f07e2032c098811d147e03ea010c01b161e2c142a285410e7e102c04b8b030afe2c2457f82d5009a022c00284c5017e0cfc1f882db00660fa4065835706aa283c28881f902b203c427b81fb0212103412784e70cae2c74588817304961d1c010804900c618943ac8833037901261f280ab0225008658188110632220200dc0650816022c00d802100672bfc024833e804313141f081590145007e1028aac80370194205809716062c240458aff05aa00145808b0f00660cfc1f880cb06ae0d540358b0f0066025c5818b090f3a006c4058a5b04c1006e3ce809716022c3c0198b030036296c29c401b80ca3c140458ec30afe2bfc74c893d1d06368c04b8d271602344c472828505660c9471883af00c22d0c27c8639129e23cc00d8e8315fe022c2bf83251c62) (ReplayFast.packedGroup 5 0x341f880bf10b604045878e83003e006c00c84f300563c5c3ce82e71af23a641a58ae5041224f43e180810026001c09c825f022e1bf42e682e50c722c0468a81d5133e014c3ab824d00ee38c40018977059e2d6c0104005801e007c00d80190dbd00067418b0f002e2c4400f800117222c12000c00f161e005c00f8001115613cc00d8b0480032c1457f800f0002005c0118b0f006204040ed80931606202c00284ad1e0a007c647800b00222bfc04f8ca31136133c6d18b4301b2216c00481171e2e00a2008cb0101c6019c078812a80032bfc0078027002e2c440118b0f00623c1400f8ca31136323c04f887110b62c146b0803f01b2004400d801500020dfa00acb91002a2c0c6938da3005e13cc01581490dfa2d0c4558d7901ea079c5808d15019a0e440b8859b022e08b47418e99004900a60138053005100c600f80311609009e76180271611003e5828b07001e2c3a010c3f50d9a1b540104029800200a2016c001005900ce000804e806300043e6402f800200c2015c0010175009600081ee804300040c6401f8002021a009c0010025007600084fc80370004047401980020232008c001162d003e0008842801700045ba4007800200aa001c011161d00065848027161a2bfc5e88b090006009c7618b0f1b4638c40378b111e2e000478284051c8e002c5838007101a2c1401f81511606349c1d780710556214c5a184f914560c2c04a8019129e010c4bb80770ab2209c6b0869a800f3a0c5828da31c62002c6bb8ca3113603041d78aff10b62c1c72380011e0a000c584806f1e2e2c440138ec3161e00fc2ce800f1606349c4618b011a2a0a9412b8c8f16860b3427c8a2b141a0164413820d034a253c11e8006802b00fc32280708017000c587859b1d322c340008b0900de2c44582803f1c8e368c71880c5075e008c49480cd0d2e02f47828f17004e3b0c0388257168628ac00c894f008625dc3d0829b1d05001e4bb804280030004581803f16090006001800b14aa2c24585806f1622001c2ae8b0714be2c3c00e896b12ca16647418da31c620054647867f01820ebc723880b09e6166c74c8f17004e3b0c57f801b10e2184c5a18a2b085618e400f829b0f4225dc1fa8021141a209c3e9808300e62d6c00040218aba35dc58384f31612000c0118aff0f06358c01f816701ba1e8c6938661025e0844369401f80062c3c4b2896b161201bc588855d160e2c3401184af01920d3a00ece8300062c2c00a887d161e0de400e8b0900de2c44003855d016602d40c580e7109a28dc0948b07101613cc245814d0c6a2c141a980ac803b3a640018b0f0b36368c7188b091616)) (q (ReplayFast.packedGroup 1 0xc5888b05161e00cc00c4003960a000c0028b0e8007003c57f8027160a00fc581800110f6138c647809f1946226c4388d610c8a368c5a18d2701b2) (ReplayFast.packedGroup 0 0x5868b09000200b45824001960a000400184031622107c00e8b0e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000804000000404001000000000000020085000000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000804000000404001000000000000020085000000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000804000000404001000000000000020085000000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 84, 86, 91, 101, 156, 170, 178, 206, 215, 235, 250] 0x400080000804000000404001000000000000020085000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j10.mp hpred)
