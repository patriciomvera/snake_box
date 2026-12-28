import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433847) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23bc678af)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1a233c668cb)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe5dc4250)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a472869)) (.fork (leaf 0x102a03) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12a824)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc157b2f4)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x122894)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe35bf24e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c53867)) (.fork (leaf 0xea1942a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12b826)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbf57723a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45582d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xce595242)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe6dc638a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x116a2b)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12789e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xeddd4254)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0x107145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca31452865)) (.fork (leaf 0xf21d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668c5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x114197) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6589b)) (.fork (leaf 0x1da1b435865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b23542c855)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4f01e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcd593242)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe65c5388)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239464869)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11f88e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114195) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f478881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219422825) (leaf 0xecdd2254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11e88c)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2b44682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1298a2)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d197) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2c45688d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xcf597242)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c728e3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe75c738c)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023846f8d1)) (.fork (leaf 0xea1cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238460881)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xee5d53a8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0x10815d) (leaf 0xdfdb836e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd2d9e33a)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeadce252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x11018f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12581a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x73066)) (.fork (leaf 0x1ca29451825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121892)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c678cb)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe65c5250)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235462895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a472869)) (.fork (leaf 0x104a07) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11f80e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f195) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba24c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f47c881)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43b839) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e80c)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10114b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129822)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee19c2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbfd782ee)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb2362)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1622b45288d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xced96242)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe75c7250)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc568ab)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe25bd24e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1131ed)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xcad8e240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbbd702de)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda19416825)) (.fork (leaf 0x1622b45588d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe6dc6250)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc658523e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc578a7)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x115195) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10413f) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11318d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xed5d3254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba354668c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c5b877)) (.fork (leaf 0x110197) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4e01c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdd5b3364)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c45682d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de33c5786f)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x122814)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239452865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe7dc8250)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe2dbe37a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xeedd63aa)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc4581300)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b899)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023fc78881)) (.fork (leaf 0x1422744d895) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xeb5cf252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xe21a432829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcbd9031e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce38c51863)) (.fork (leaf 0xf61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11318f) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24444878a1286ab27244ee435389aa297c2654351920e280a1a7c76b14010d3627381e709a10d2e35085f6865b26d4196434993f6124c0d943478cfe1a0c50943438fc22a4c3ef433d83ce135a19dc7ab15821ea219cce7303c639d219ac9ab065b186c36d432b8d661ac40d043298f360c620dcc1b913f50c9e3728ab50db90c963f387e914250c8e3c28a0286431dec3eb431f8fb22b043eb431b883a29b420f43199026227443d43158d5a26ac36d4313903a0682188c6ad140d0c3e0f1851a861b133c503430b8b9e27da184c9fb0292122c0d742f78292105a17ac37506e2068a172c947129206ce0d989fa85c700244e4894313462772170c70305a90b7e3ed8abf0fbd0b765038975159625c216cc8bb117a068216ac7eb0fca0692169c55b0fd61eba168c0f301ea068a167c307060a067a164c3030602067a163ce951d49096612c8cf2858b096467842c384b233ba160c25919d90afe12c8cea83f707ec60542bd83f6302215dc1fb180d0ae60fd8c04856f07ec60141ff83fe2ff215ac1ff17f50ace0ff8bf8855f07fc5fb429f83fe2fd2109c21317bd0a661098bdc852f084c5ed429584262f62148c21317ad0a3e0058bce851b09945bc428b84ca2dda144c26516e90a1e1328b72850b05445ab421f843e2d1a13fc21f168908c61188b3884d308c459b4203965209a41018b1a84fb09a458b427b93e21db213cc9f50af509de4f982ae84eb27bc1474271940626a43c1890084df27ec33c8a930ced09b63b189130f2d025604a819e81d703ac4fc42679a0a1e14683425999ce0004674421d8dd21bac37686ef034a1ff43ff8a12835f06bc4fd404993f2039c02480ec843701ac0314079969e2d4403c89fe84272f4c0d58bd483ff2fc45f9814b8c3a27ec0a5861f140507f65f08a4917c507ee5ff81cf180107de2e889fc81bf2efc5de8b9114822e4a069cba701a62ea2005c00b17722e9c5d48153001608541328bb901be2da45bc8b89001609940a88bb901be2eec5cf8ba117222e4c5c28b7704da2d9a0a9ca3f16f9037e5d48ba716be28dc5b0400b84de037c1328b7b042a2db412c8b5d043e2d340a981fb03fa07fc10981f700163a8c7508adc8017002c57541f783ee2be2109c21b160507fe1098b1083fb07fc59041fb83f62cc20a9c21d167d037e132821502a2087c1188b8d171e2df45bc8b6916d62d7c5b08b59168e2ce406f820303fa2c6458d8b151612054c58340df96522c8c59280df04cd09be132821502a22e8c5d28b91172609ac5c48b7916d609b65ab8b4f14622d42135cb93172228f45be426984d22c140d38b0684d307f458442678bd227e2132cb6f035a2dc210ac15104b22d6a0a8c26504ce085410181fd16562cb45928b1916362c545848151160d099e1188b3a84cb087c5a4425984b208c410e8b3c84b3087c5a542319666000c59a421f968206a45a1421d83f6085459741fb83fe07ec58f41ff842607fc58742138436084c580421b843608747508e9f15b508760058ae8843707dc57b421583f6080c58e41fb83fe07ec58641ff842607fc57f42138426085474f8e9d15b108560058ae6842707dc57a420383f607f458541fb83fe07ec57e41ff83fe080c74e8e9b15ad080e0058ae483ff07dc57941fd83f62bec0fe81ff1d323a5c56941ff80162b820fec1f715dd07ee0fd81fd1d363a6456a41fd80162b8a0fdcaf103ef27cc576400b93de2b7a004c009151a002a0f2c0091516002a0f1c0091512002a0f0c009150e002a0efc00914f6002a003c00914ca002a002c0051446001a0e7c0051442001a0d6c005143e001a001c005143a001a000c0011436000a0d5c0011432000a0d4c001142e000a0d3c001142a000a0d2c9f513e2283a0d1c9f313de28320d0c9f113ea282a0cfc9ef13e628220cec00b13da00220cdc00b13d200220ccc9bd001505f63c6800682cb18cc00341638c5e001a0b0c62b000d057e313800682bb16f4003415b8b0e001a0acc585000d055e2c1800682ab160400341538a9e000a0a8c54d0005053e003854b000905360038549000905060038547000904e60038545000904ce0038543000904c60038541000904be001853f000104ae001853d0001049e001853b0001047600185370001046e29280088233146400441178a2a002208ac5130011044e251800882230b1c0024105858a0012081c2c10009040615f800481c30af400240db8576001206cc2b90009035615b8004818309fc00040bf84f6000205dc277000102de13a8000816b09bc00440b384d60022058c163000902be0af8004815b057400240a182b6001204fc159000902760ab800481370554002409982a6001204bc1510009025608e80008127046c0004091822a0002047c0a10009022604f800480fb0274002407781360012030c0990009017e04b800480b7025400240598126001202bc09100090156047800480a7016c002405180b20012027c0550009013602980048097014400240498096001201ec049000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10ac68c42af8852349a12cc259055e0d4c66b42af885a339214ac2c5052a0d4c66a4295885a338a143c2c3050e0d4c6694287885a338213fc2c104fe0d4c668427f885a337a13ec27d0576054c5f482b284fb05c460a426984d20ae4157829517cd09a60b88c1280f30a1c205807904fe09a413e843e879f0f3c50188b51401135672182851c89134e45c86010d4e11d21d3c8a7074e27e2268c0010f461df43a84063835201a403144cf8baa27f2135ca030a0209aa1ffc00107fd13360d480a5010a018a1cfc5d513f90d560d5839e801300241aa426d800a09b2265ca07130e22dc4b7408986ce29b41b4405780ae02241b244c586d628d41b244b3953e21ea256c191148a064a051c1ad014512a62698a06894f132c50344a589aa281a20bc4171405001e0038746894719dc4fd432f865e27fa250c0010ea1127e0f08956893b237c500449b9206280a24cc90b1405123e4828a0283c7078c4e0448d800a1e5a242c901140512064848a0283cb079429440c9819227da171c8a105c50a060008280876b02344fa85b2823f06ac08f4331866227fa199c33313fd0cde19b89fe83bf077c1da447d839e18d223cc1a900c5030e06189f6819b03344fb40c5818a27da063c0c713ed032e06589f6805b069c01641b5836a27ea210c4211405107e20f8a02883b1074501447783c2129a0d8c1b113f50176001805c88db11b4502446b88d6281223ac1ab0bed09ce003827288df11bc502447191c22802234c8e31401119e4728a0088cb07944ec446192ea281a22dc00913b9115e4b68a0688a31c5c4fe444392ee281a21ac973140d10be4b78a0681d303a44fc40e781ce27e214bc4cd140d0a260048532846310bc21a8a1082a70a5c0a98bc717922efc5de80df0512054c5e380df177a2efc5e485ed17522eb45cb823103ee2df2144c9f701f627e45d38bad172e08c42eb8b7c82a7110c1448ba9174e054c1448ba708ae110c228823117322dfc143840b00f209fc134843f04fa2c4c5138b1488af0a245d3844313ee2e4c5cb84510461054e5c88b9702a608c2228c0a916f90f066d383c11b51113616582cd033d112e4fd8173028606ba224c9f904ba0104073444798821a1462140ed81da27e221fc43f164d0a261448bb08833106473444458832399a221c289176501e603c8b528817102c5b144418ce227ea20dcc910de2324a1edcc910dee324a1c7c69303b6069400281a286a733341098cca85e7327c6488a6319250a3e6ab87ed1ab10a2e4fb80c51476030a142c949091a280a135c2ab084109960a4841e808f011c2bb89f8836f06dc4fd426384261cc439989fb13f2125c02281ae842b051439889fa842727f410982630e7627ea109c73d13f107fe1a98a0683fb27ec30d83da83f704d4127818e82a30e3c4ff40f18836280a069c9f901d628d407840d186e60dbc50840ab9aae0bcc6ac400b83fa11040fd81ff043e2fbc109828b050a002c0a8821504ca2f3c5de8bd116fa09ac0688b7d177e2ef45a78b510156177c4fb40d196ae2dac0698b7d177e2ef45af8b6101a2179c4fc40d396f22d9c5bb8b8b173e034c5da4285850a2e1414780df17350a2e14780df05162e7c5db800b17a111060b88c1883fb30ac614844103fa306a220c21f17d60ad415e829982e2305a10fc29908820a245db821f05162e82220cbcd05122ec45d38ba917962efc5218bbc8513087c5ce8b9b04d608c61018b80843f080c1428b8684070a242208443043e08c421f8202888701e45aa444188162d9221fc43f13f22c8c2bb8b24887f2c8c0238b24885b33640038cda8857344c0028d14885334843d38d22884f109c4fc8dd5074e374a213cdd3114e3752212ca011c7624cc71c4419940239941f78e62882b3a140f28e86851b3a340048e8e85170a145c5828d081608545b442858516105403c8284882b102c5b34171981a303c0b88a0484cf341c1338a03055a3412209c61b0e621b8a208c9fb0916103417a840f827e06f40db440d93f6070401d81b2848f32441238c9288172d7c0468b6088132ef45df85f50be60692203c61b0e620c52195ca0712ea25dc40e832a88071574446833a8803281c4c3869f12e90ffe15282cb05010ff637686eb05a90fee70d84331c390fe61fb870506490fde383870b05a90fd61f78a0087e7134450340d986c203641b343f18c7e27f21f7c98909d2281a1f6c16b025a06f40ca40478af2011c4fd43eb87ae0f540cf43e988e611ec50843e78ff620040d243e591ba28021f1c22f03450f8603a80c487bf386c48b8e1c87bb2a8443d420d841228b410643db8cde27ea1ecca0508da29bc23343c78842293c20d43c591362284509433d8a0a0cf204cc09903450c4e40f831287871e7c0d043b989120ee21e0c86310ba06921dfc75b14010ef652681b48777311c62e4233992208cc64943b985560b9a1d6ca030c320eb2077c0ef13f10ede50283c909120e721d9ca0507920ec6245839c875f185436d43ad940626ac16c83ab920a2afc48443a98c760e7e2ff85f6873b1194502439b9c9a078472743999b4e0ddc6d4439193f20e2e12e80f0870b03c44fc437f85f6133a1bec99d134e0c92046c08d0b6227e21bccd7b1b210d7e6ef81df1bc10d66737835886bb29d4269435b8b9e27f219cc3391cf10d6619c8e7686af)) (q (ReplayFast.packedGroup 6 0x17366e48dc70b9a22644fb46319d060a32317c447183518b650182ab0c57122420b462992d2259c2424039807200bc0164627924e24940d2462587260e5450844b3911e12ca311c48b140918861518371098903ee5df80fb177905f60be84808c3f010445189f8817b1d6c1f240b9817a02e4197404380861876018802c8c2324cc500417d82fa12122d9cd771b1e367c2d9460d85aa06943b187b28b3316643d942ed85da068a302c14b0dc5180e64886fb192509a66c482039b3636b206fc20301be09a22fcc2c7006a01e22fbcd371a9517d66208697188517ce70d89271c39012e064804b018917ae62081c518850e1e6d383871b5117a650180f114d6107a2f3cdfd1c1d171e4fd81fd0c36171a2f2cc6918e1128e155850106d5058e4fd860f0dc6058c25145e381ea27e22f0cc910dfe324a2efc7db157a1f722e9cc410d16310a2e8ccf5069e33da2e6cdc70aae37222e3c159094516ce298854d0a6636fc29a82c30b65170637485c08b87170c501459995221ec2087c6eb0b3104265df8bbd0212043c0d145c588ea06822e1c2a9078d125624a82888b831bbc50945bf9b3e36c2032c06508f116f6244846e8b770b540d287750fc116de49882d28b6714e46f985af1c0216c67098e2282a305440d145af8a82109c19c84f505320d6415e45a78dda06922d2cc711909168e30786eb0dc5057e0b2815f0dc5168627382968b3f157449887aa8b3b28042bf85888b37220444883568b33184c3714327882e0d840a5808d064d0ec60b583b08b2f190c32081a08b2b05b40cf43ab8756280a1d9c3b313f5164e31e863b0341164601883e08b1f04940a2811e8b1b18ec1aa458b834a0b543bb87e08b13280423384690ec6181c0d2458790fe222c1ab4585916222cc0d045838eb612822c0c5a90dda072e3728aa90dc1071e0e381cb05e915fe4898915034915f61e783c91402261c217457b8eb613421dec9fb077a06ca1f7c4e707de10ba1f0c9f7049e0f822bcc9ab140515de15482808ad7281c27381eb07e50d361a68a068acf07bc0f6819e8acb06f40e082f487a30f4c1e8819e8ac70634529818e8abf06f40e081a2878f0f1c50143ef87de28022abc39713fd155654789f7006a223c062855380ea27fa2a8c8b7117206822a7c8b70ef612822a6cdb11b660e646cd8d7f1b11152e4fe86390e3a11422a4c5db13f9151e32b864908a1151612282048a8727dc0668a2f018d14866fd8e0c858337bc6e582c08a1336ac6dd44f19b0a3672276cd851b2d13ae6ae8d7289d334cc6a344299a6635321a9c3530851139664b8caa89c7325c65842b7856e3202270cc6d1901137e6368c86853f0a7c62e417182e230e2216cc1f187110ae0b88c32857f307c61942af855e13c46cc42af855e13b46c342af84fe13ac6ba427f84ce10b46af426784ce10ac6a4426784ce09fc15782bf19f9099e1338d3484ff137c13f84e91985137e26d84e51959136e21284e31931109615b84e119050ade15b84df18dd0ade14f84db18bd0a7e10d82b71891086e0b8829f186906a60d480130592086a0b8c29102e230821c7c68b03a60e3a1a5c641116606ac30b860106950eb6093811d07590ea60d588b90d6a0ea220cc9510afd10564e9876e85271484149420384061422134c203175a09a42128bc48523080c1488415175d0e6e1cd841889e713cc20c44f7873613da2a0c4f309ed14fe70c8e288a7b385c714453b9c32389a29cce171c4d14de6fa8e068a6b37d470245339b860b12298cda51b6d14be6d18db68a5b36946da452b9b4636d2294cd7b1b25149e6a98d688a4b35546b445239aaa35aa28dc2bb1a7d096665b82588a3332e412c4517991e328a28acc8d1945144e6478ca48a23319463c400b80163152287c00b18a514265d68290840714241018b828a132dfc5cc428d9cfa0a3215ece7b05190ad673e8e80853339ec740415382a630f213ec1531875002e0a9800b187d087e13e8c2282a7142414c82bd056a054c10f8bec8a1309f461344fd84fa3092146ce7f05190ce673883388833398420c44f79cbe1062222ce5d088913d672d8444873738dc1cd44f39c6a0e6a21fce33087d109e718843e881738bc20542c59ba20b12161cdcf05850d7e6e6835f084e37621afc35f1bc913c66c184ed9ae213ae6ad842d9a8a10ae1338d308577340c15d42b99a020ae2159ccff056510a667d82ae84cf0afc214842b19f2099c684442b8856345a214c4291a4909666648258852b331c14a4287998a0a1a1a9ccc104fd0afe27482bf085a32fc1a98cce885b10b466e44e99952139664a84e398fe138663584df98b6136e62282b798620a7e0b88c1c85232f0c1344171884a05c415b829f17ca2f04148417182e23042212cbab082b2dfc5ca4079962a01e2163cb1300f10a36163828d082a3a2a146c28d1d250b1e1638425082a3a22212c28d1d210e6e1cd8e4b084a39021cdc39b1ca910fe21f8e49084a38fa21fc39b1ca5102e2058e47084a38f2205c39b1ca10b1616284271bb90b161af8de885870b0c2138dda85870d7c6f342c18582109c6eb42c186be378a15dc2bb0582099c68842c18856347a15dc4291a590ae615c82bb04ce343a15dc42b1a390ae62148d2a85670acc15c82671a190ae62158d1a856710a469442af855e0acc1338d0a8567) (q (ReplayFast.packedGroup 6 0x15602a8059041509d61a7827486bf36b403ec6771b7a0d7a03bc077011e082a02fc05f00fa082a323c6ab0d52068207fc021003e2efc5de810901fe27dc2f689f88c6328046fb8dfd1c2a14fc2a083390c620d6427a8647084d14266ab8a711ab10b0628482c08e0327f431c873108a10f0e3d083c28953281c14b8a7709511bf64e889fc8df327f454c84508def1b8455386de8cdf19bc4fb46f598fa106c379cc8519351076501848b083a29b4344468393ee2e4c341440f881e27ea36cca9b10f50f8e11683e28dab139c26b40db882e036c20f46d1902220540d0423181ee03e411882d085e732841798c7d190915de1e585768d9f180c2f081a48d9b10e45084051809e014406146c9810e11e2363c0a5014e067a361c6751c011aee15584c48d731c8449684648aa7154c2eb46b380ea27fa34bca030916105a344ca030916107a338c43b122e280a026c04d035627f450088b70bbb176c2ec81a081d3039c51d80e88baf223c19944078bb627f2026c04d035627f425584b5098203642ea85db0bb227e40d0840708bd16a64d68978897b0ab4262445f8f4612843bd877f0989101e2e789f7069e04ee4ff8337145e0cc208cc119140104a631380030345048635c89fa823312745518466816b1ab44d58978809b01344ff40b3828a105a048c08d0116101a026c9fd13a2147428f84ab097a130c2eb81190242117c4fe85db035617640d085cf13ee03643cf85a90d2e0244094813b009a17742e780b5016617e4025404d84121a9412689fd0bc619c435e854b009a1a2209dca010aa2034423f857b140504a609d812905e91a5e092811e8d13084c13945af8f02128209dc13b140102ce2f185d50bba02d405986bd007a03aa2d4c1ab034227ec2458a030efa13545004579930e25e20b6c9f70216092c06141218232175c4fe89d10a3a147c25584bd096a130c0b684630241135645b8254836b27ec0da8a29036d04a6091811f01360822090c16d0f4e06ac4fe85a90242173c4fe4121824207544fe86a5035604a44fb803313fa1a940d580910d12064c50180d90bb617640d082d91402261c304875b09aa24c42bc89788253047c09480d90bb6176450081a1130e15444bc875b09aa127415688ed082d0486090811f1402036409d45a984e227dc2e789fc8af323b447344558bba178c3374271824a093c10342558f3e160a0ecc2f1142107560ea81d901a105b60b6846a8457095410341198bae27f44e8851d0a3e12ac25e84c308aa113c08c4215928e09c205eca010342154405e4211911e0cba0edc69713f904ee4fe86a50122261c359897905ea04ec2bc4119835627f450081190c2211cc092811f029604944fe80d103aa092410382110d4a08ac05985a9140608540a289fb0a96065c1ad85ae8233048408f81db02321a944c386b301b225e208cc209040e046404d82490d76068a35ec5cf0bba178c06645af806627da2d4ca01130e1a9400188af0b3a26ac2d485af081a27e235dc38907d11ae601d86b784ba06ba35ac5d513f1175e03a85d713ed076e17a81db0af11ace08f88af140604ec17a46a78a920682090c12105e91a8e45789a912f1178e2e785d50bc627da34bc7310a951a3638e872303211a264fe8091028a08540c9854b13f5175e2e789fc83b704ec0b6811e81b3176c189404983b6012406c81a2815302a42eb89f883b727e4079808101d9074e6208c4303a6076c0d146878746022c1b0418f831e027c0c840a1840e0284105468581ee03e450841118222068a2b5ca070d0a0f5c2b583ea8d0b281c27384a9094a07a4164456b859215aa1cbc3970f360f72341c0df052203ec5d3468193fe0bec33fc4e7065d17e644783a710f517364fd813f037a06d22d9caa108a116be203815d082513562a885828857173c4fe42c794020b1c70a853f0c8e16ba14fc4d5185a27dc2fc8b93085627ec1dd862f053d158616385cd0ac2359c6bc8d610b65087e26a8c2f13f6306c2f5821f186e312a33ec2c70b5d13ce16384f28a67173429942c18ac21734160440b858e102a1afc5cd06bd13f626a84fc86a717441a942b38ba20aca15cc5d10571146e2e8851a84fb135413e417189aa087a03cc07909aa05c20a9c4d502a5099e26a85d100f2099a15bc4d500f20ada212c4d500f21092157c0790ba21354157427f80f213542e8827f1ae519ee03c84d50855136e03c84d509b632aa33cc4d500f20a7a10dc4d500f2086a148c4d500f20a4206fc4d500f2037a288c00b0a211506163854087370b1c1cd44f7858e13da21fc2c7087d109e16384268a6f158429b45358ac214d2161c5cd05850b162e68dc5058919de2b08df08ceb15846f9467393ee03d401980cc828f051c08f4671831e01340ca4323940606942bf877706a10ab615683228cdf032c51280c88ca706c452b81b88ca32814249817507390e0e648824519250dee1bd83831421193e50386ad135a115a325c9ab0c361b8a2f6cbbf0bda2ef2134c9ff1b020e6413446498afe22bc1d546479c4638941ef8e0b1c1d18fe70d86271c39031e4fb80c7145a032a31ac149036d18ce19c84f506b218c22d4c6ed0b521b7a287c917087a280a005c4d50a1e002c2f58c2c801709f40054561940a37ac1e78dec89ab2f8409a8be2858f1354502407980f217e44fb8561058d) (ReplayFast.packedGroup 6 0x174c2044307860e1f621bfc4e706fd1fbe1c78c428fd335843c747dd857e0eea3edc1e903d6067a25fc3a707b912ee0f484bf09751eae01a87aa8fb3021c1b047d38c26245430386eb08f908261048a4504151f461dd8c7284ef0ab413b47cd877613823e5c44506b11f2669c8d4a8f8f35843c78d888d171dd400286ce85ff310462181d3035a1a2a143cd951912179465982950b66321464d85251a9e32bc6b2828707f234dc2948d4b05fd1e1e63987868f8b0a1c6398caf0f0f31f437a8c850f0d1f066cd835e8f7f32bc1434479877631cc642406780ce11e2088c36b00b60442224c08b089112ee0f584bb033e0a9414047bd8a721b0c2d8c5b10ba11eee2ac87ac8aef386c3c48e1c860b0c142bb4191849a0642247c619091d1ed604080ec87ef096c07542e187ee0b82167c2cf033d1ea604580e889d713a427547a581d227e23d0c9fd0d5a1c023cec6b10f2f185423a47958d0a034a3c8caa90f211e4e61689fb0cf61e4a1c0c3870346369c1c08da88f270eec31780588f2304e40a6876a839b388c70781cd0c651a2e345869303491dd6648824519251dae501857f09320eac3bb87498c260692341c1ad03490ffe30c8354806f00bc01b42cf859e0ffa176ca031c12383c17644f589ea0d6233ec77b06850bce3ba8682858f0bcc15d82c70e9101663ba876b00b118c617986308ac30bcc16342ff85fe0bcc2b0429f8ed61dd414f45d185e619f2275c2ff09d514a617f852886f30bfc1bc40798ed601e215bc76b0eea0ada212c76b0eea1092157c2ff0eea1dac2e882ae8cf71dac33d44db8ed61dd426d40df8ed6037a1ddc775077514463ba851080171dd40058c6518f50ce6179833886b30bcc1ac478f85fe35da3c6c77518c5169e3ba8c6087f30bfc6bc42e187f20b841924037806e00b213fc6eb0b4d099e3ba82ff0ed6099c275850904fd18ce17984f70c651e2e1198c7c8f131d340d686268f0f327463484e0807b00f4173473f8a161cfa3c2c7750ed619ec2f583ba8eff08f450844e389c60a1a385ca07130e1c2a39cc435159e1ce23bcc097084514262848d4285e70bcc5018e6b136e39b2179ce6b0a1a39b20e4cc8b05e5071e0e381c901a10916122824103451dd662b8c590d5f1abc4fe47738d86384a3b8c7a30f4a06822cac16f0b29139627283528edf13b4160476d86d228e41b546838ed6074c07f805884371dac4fc8ba901f6086a250c1a10da21282148c76b05221a0a3b5c0a916f917b62d98d4e869b141417d84e7061a2a141a642918522037c2f68ba88167280c1e882ab01650f9609a83e48ed300d43d8476793ee03d43a946878556142c343476586ea02040444761850e326c657475f85f2067a3aec2fb0ead1d661b08a7306c5110e22184568eaf0bd431083670102068a143c5d1050d0d4e2e88352852b174414a45198ba2146212cc5d104b1099e2e8826684ff174413f44dd85560d0a221cab108850a7617c829d0501136626c84dd0e211d5650182ab04d6027420b41e589ba07923a9c9f70066150a269c61509a516a650283c908d5089640985a88443089411081ae8ea318640a586150d2e27ea02dc36b00b60d82031c1eb060e021c03145e5993e0bcc20d85e48e9f0fd44c382068e9b19c428781a2879f0f3c502474b8e62191c0d086150dc91a66620869918851d266fb8dfc8253143c094449b94061214566849a8b7b1a6c4fe8aa103b50bb670f8e2107be37e429040ab9aae356405582ec876f28142de8a55076d1d1e38d872514251d1600281a4825319c4094462b940618ac2448743813a1082315c62b140518de08e81270c6e17fc30a85f0816b273405a473f9406052434b43e79aae0f9c6ac473d8c3211d239dca03092e0bda39cc43f08ad1cbe4cf86ef0dbd174665e82511975054e2e881530e5630da0a9c153189d1cae6208c43185e296c61642ff9ade35b417f89fe8be315442e245ef8bde17c40d2472980ea093c103872794ba0812391c035049e065a2aac7af0aaa1eca38fc88f0bae040419742f79406140c17b4717940e0b242d045bd879216f2021c16f00851c4e363800c88d3280424e8ab908d11c460e181bf14211b3602f807700aa028a350cc1b085a312c62685eb185a0afa33bc9ab0d3e043c2d386e28ceb01d4103443f85fe27fa0e6ce1f087d07260e481cd05e9145e6488241192513be27781e48a27145c2898c91192632245318c7c8a6f28044c383e48a6b281c2178ab5088514ce2998536858b0b1429b42b3858a14d2143c287056509f613e8c4e8ba3054c62845378cea14da15dc6751c050ae615c85d105763502324c2b91a7916ce15c8d3a85873704161458f826619da065c9f701ea1b1c065457b8c92280a1f8c5b313f9010e0538042876718e41f883b287630ec4502454f9032153a0b3c1670b1d0996458857a8353280c2818264801b00340d44169808205a226ac81d09a90fee70d8e1d07f61b32329c65313f517f635085fd0c7611d213dc34f04f510b627e842c8e1b26b421a43cd87960f340cf470b8d4a10ba384ca0707d60a5a383c5590f611c161f582808e070f2450146799b7e0b0a33bca010afe181c24e448f8c0211d20fbca0312261de424740a9815207dc4fb40ed93f203b451480ee8c3b14cc29a4169814e05a430e4059843619e41dd85eb1859)))) (q (q (ReplayFast.packedGroup 6 0x23e4fe89ff011e01d42e789f6914b223419485cb098a27e2104c5cf13ed023e4ff84c1095612d426189fd0dfa22944ff80b70506082445a89f91152023c4fe8019114d023e04781a2914b229419848b58baa27f2440c9fb02d6124c440408f811e22b626285d7065122ae4fb824f00660a2a454c9fd003e229e2e780a913ee093c05086730345229605485cf0baa27dc4fc824f0142201a24eca010bb617742ec85510c021272078c3c701e227ec0a585c48ff322f405a43598c2e1712176ce091bfe383c1768e2506b11fde4fd8493008a112a10ec7f90fee0872083c9f700e20e4c08380c28d3b1a743cb48a389fa27ec6178c3710d1227e6388c8b0bc9226600f801901020bd41b3481b9406251c40d4061811e018419842f985f20aa426240a386ea020407980a28bf704742fd489782220f1a39cca0305520f2c39c44458b2e1112319c4270c6522564fd81b701b6157a383c7eb0e0d1ed64fc80f30f69224e4fc8ba901f619ea448cd2f066918ce27b863309ea274414c48898efa160a34bc3c90d2d221e3568456910b10fc1b8813a91070bd409d4881838200fc1de487d8f46177243ccb9313ee27e45d480fb0849201635787008213145c08443078a020aac183844c8ff317043fc821c85d31dfc17481d880cf067c3ed86c700cd03ae4fc8045100a03aa1f8c21307e100b6053802c8a8b01bc2a2487386f214aa177c2610511091e0b5855f037508f6021819e83b3324464982470eea08f417781d890e31704371444b84ba112a115c25104551b36156842087c70f8c36681a28e4f00fc17882e68e1b281c356870c8d13280c0a48688821b04340d14433887210cc508422b8e4e08aa437c0ad0409039e40280e686130974184486d8c2211ba42ac17510a91996173879b0fda16621f8c14b0cca06ba121c21307e108fe121823f034508a609e822890d707a40b348698bd6174a3aaca030a021d523d4c9f9008a09743d447478e8e219e396845083bf03e40ef46df9c5a109a36ec6dd15661b7a432c2e70f361fb43d9486380de0332421c5db0bb2210a366c06f0d99218627f8a1090bb280c280862c90b307a40f5844c8de731c437987be8027280c28080128f5327e41d187a890133654134854d00fa0b0c404485582e6067a429cc9b05291d1637d87450489214627082910fb9080610081f906191aa606f829117521aa45c9435189322aa41a8482f8b6620ba2fdc60b0bf617c2142c2851409213e4fb8b93043521366b283f890032ea43a0c425056e106c272464b9a8631f4697880082bf280c457815e866b350c14784ea82bf280c4d589fb0c360cd432585c702ba057a240c5e107061fba22dc5d513f10f9e398825115421142055c0ab035a0f9a0bec89f13661d0422d415f890205f40af81a490971b3c0018774856b021c044428d856a0a32419c2d901691bae2e789fc8bbf1cc434d85de8c1f19246a744cd806612b20f7c1ef0999095e128867283cb095c0f245df8c1e1bac41942cf87d60b3a2ddc2d50b7615bc2ef4849869606822e2c5970b89211e54b86e49087161412a81a090770914102483989ce0bec19e47bd8c3a1ef2410c3790e7e203215ec9f9014a208214cc2990579206e501861b10351e465018791064520de41289fc906b09342a148338dca2a5c2d146f58dea1efa2f7cbbf0bde2ef2418c0df057d20be6a7882d9aca1cfa414cdff1c1e3894213839b053220a415e420b89ce01d4105482b9bfe383c712842707360ad414688298f96102c7108df70a41209e697878a904b17642ee859709a5208e45780b49043021c077481b940626d43c1849a8ff736846d841d79882075c621478b88520a3c3f4442598d21094272878b06a51dfe6488c93048e1dfa3f7c7ef18811c4e70d81291c3918de15d86308167181c23e40138026003c0594529802600543894519825e1ac431b42b98a320ae212cc2590571146e28c851a8673096428d42b586720ad214cc33905310fe61fc85288f1b0fe46c7473f87f2363213ec27d0f19054e0a9878c852b32d414a45a7989a169a286c50d136e280a1bfc37f140d1ce639f8a028d571ce4503434d869a281a2c7c1410b1d11562e7845513ed1aa62e489fc881322cc2044063814a018a14ec283053916f62de89fc86370c6c501458d8d5222cc30c858c8b5b00cc07a81c1007601721fbc9f90d0a0fdc508432d8d5616b4398832c89b707ac034820682132efc5de87fb02110a6e14d828080cf01ec033435389b60d4a40cc0730145138e64d84e2902b04d4103480f8fd615bc3f1480d8a56367c30e8db10f7b19e47048a03140237dc1ef87bc8b6314e42d8480b8776137a404c6c31bfa384c7078e231c3e0d6621383588407080c16148078ece0bd20c9c195144a064a10fc21f0b4d1a8635085a68f1f358c3c7480584261142222c7310df10d661cd840b0672111415a835905190c1e1d18306900701c40d1410f8b02043c0d24801851e0a1a3fec06b0d911fee00285ee81d303a44fc47a98f5227e2074c08b04ba03a2191c14f027205341914191837e0642247c2bb1c2509e6023827888131a7424742f39722306c20483bb000a0bca3eecc1b13f630bc2f587dc8feb352c3f447958f2a27e23f9c033032d1fc665982948fb3386c3a68e1c8ba7312c2d34409972227dc60d83bb00b2) (ReplayFast.packedGroup 6 0x27f42e785d513f227dc047804d01ba27fc4fe85cf13ee02a4018824f0a850376031819e811327ec2af81a3027e06d2014c9fd0b9e27dc0548029111e27fc0d9808f098627f42e789f70baa27e408989ff0322165403d84c1096a18840148875004e0d3c352851d0a3e2a1437e80f705a20224068873108fe0744218854b0326025c06e841e836701d4337408993fa17544fc85d90bb628042a8845f104900a64fe85d513f2173c4fb85d900f6044c04784c1098627fc0c88029011e130c4fe85cf13ee17544fc811313fe06442ca807b098212d431080a90d4a1bf401887310a96093c0c740298052067c24e81ab011203643b884be831f27dc0c7826480f727fc50180dd13fa01ec2ea89f881bb009c1a789fd14020d2c2ed85d90485032e304853680f7044c11e89f701ba27ec0b58a0300f6009c1a789fd0d4a023c26084b50a3a147c37e879b04ea0c7418b837506e60dbc0e3849d009a0fdc01880cb08e6120c17a81b503660ef404b814b042626ac0c9831514021b8c2a382d302ba15ea13ac4c501aa09dc158829304e90996168854284870b640d0831309a108f62e789fc83ab035426240dd93fa176c06e41958f4e11aa06ec9fb008227f42e7808f022600a426084b5098627f44fb8191093a067c1b381ab009a0e9c06e80e3062601c41cb866e822727f437e85db02262802095c0710cdd044e2ec88130d4a26b402e407b93fa04ac4ff811300f627f4352808f098212d426186fd0746064405b800f005212741b682ab140603c4500412b8baa27e208bc2d1011e01340d186c70ea5044e03d808f098212d426189ff022e0e8c0c888990225045e4fc85d513f9044e02680b7889a08f203dc9fd0b9e27da032c07b00c901764c3855112f100a60408087016d009e4ff832f08c6117422987a7022e10ac4fb808f098212ac25a851d0a3e2a1437e833f004a00a4013805d065e009c014802508c6045c21589f713fa1a9426084ab0a3a147c37e881d103e221409d84cf0b2e0dcc4fc8305100e0b44128824301a5017621589f7027627f42ea89f9034e1a941b8837306de0fdc154812f0256017405c82d11402063c0e88987032a24c405e405d81a6084c2a5805d025628040e8855104ca160c0c98a03055a02b43bc405d85ea075402e81131402154413286cd0b050aa64fc842b13ee27f415482d10bb20c12154c42b13fa1a942a180d304a2084c154433f898212ac4fe85d513f2127409d432f93fe27f419785d513f210ac4fb808f098212ac28e851f150a0cfc294816f0baa27e44fb813b14020994501837306de0fdc239847f08d514a624e813a867f27f42ea89f9022e10ac4fb84c109560cfc09d449d898606441ba80b687ef27dc053803114221a1441a433f811e130c21589f7032216544fe851d0a3e1bf41ba8373009a1b1c0cf8031006e0bd42ec830593ee27f4352859706090cbe08b842b13ee27f4352808f098212ac261851d0a3e1bf440e881f13fe04ec267859706ea0dcc4fc804d03221b1c2ca819f006200dc17a83058e62152c22882510a86063c23986848413280c0de81c10abe0a8c44b4191810e14a208bc35b0dfa2a1425a84ab098227ec08b819108ba114c4ff816b13fa023c261851d0a3e27dc09d856506ea01341828969041201d4197430593f605ac3d3813b13fe0dbc1b983750aca1a942ea89f90d8e06d40a58075065e1b241cb85f9033e228444d861f0bb617641fb802503660ef40f08213060a27e44fd85cd14020b440d18987104603b402e834502260f1a182ca0305b202d44d5898310e108264fb89ff13fa28bc10489f713fa1b1c0da86c90296067c0d38025062617f425642098baa27e20c8c9ff0322173c4fe419193ee0dc409d4117822e0d6c4fb411793fe27ec4fe808f098212ac261813b06ea013405f85d513f102fe36381690ffa067a05bc04d033d023e05b820914060c1410486fd150a147c28e84b50956130404780b713fe02fc229845d08c60cfc20b8421013a280c17a81d513fa1a94000849d13fa045c17a836f038e173c2ea89f713f200cc01d823100ba044c508819104b616f4208449d93f610ac39889f700661a34154433f827622944fb42a988a217642cb428184261ccc20889f88413147c28e84ab0982023c05b89fd0412114c22e8463050227f430d85d90bb61cd2140c2811402261c43b8822850327fc00085cf13ee04ec140896913f6071c1bb837113ee1a942ea85dd13f206d40a585fd032604d404b847505ea0b4438a80030066103401d825d00ba19dc3f6877704da2802140c5cf13ee27fc1cb8075065d082654284c1011e02dc0008281055a0aa424e881f0412251c31486170d4d082654289fd0956130405b851f0a3a27fc104813b06e60a041a2833f13f605ac05485d501da27e43428473090611aa0cac1350c12065239ac0010d462802104c20913f912764fe80010bba1fe44c38a0081e3261c24e40b7811e27fc26084ab096a147428f8a850dfa03c44ff80b7098212d437e831d114a01d44fb40f193fa1cd405b89fd115a0dd42ec80f113f91cd62ea89f88d471a940d085510c02171224ec8130d451156308846a85c71cd417140f1862e28044c380bb016e0d3c35280010bb6173c05485dd093a15444fb86010a6e184422a866f0e9a03dc078834b13f605ac068848308d5)) (q (ReplayFast.packedGroup 6 0x1082250c78109410f4e409843f0d0d0eee1d385f90db219ba179c3d310d50afe29185250a12353a14fc5010eb90a0e14189f90baa27f2141c29f05062ea406f86a10b96306c2f583bb0dd6213a14fc2831752037c35085cb0fba27f46168c1b057e0bcc07d85cf053d0a0e2ea89fc802b27fc1418616801f003c25f868d002a1f6a346ca05092606e2342c291057d005e42c83b6801f003c00b87da8c0722343cd86030bc20b543dd860c8d0727ec0a486b68c2f008c00e888313fd156650087631226119a1b5c7070fd6156430b40d581aa04041b54677986e174a33acca70fe10d9606a836488cf119c50045cb83ce329c3e244b781be0a445d485cb17250f1e286843f096e1aaa19bc9ff1406068c17a82a3066e040c1e340ed93f208c4076430f94220c3c48b843314050b0e6ca8d811b12368414982b304d20b0c361853b1011194e5d485cb1725042e06882f5049a042c3a940139406125c00946519912327a327cd43051e1fd22e8c6990ba1126669785b3093118de286810e893337dc6a1828f1a9e149c24c4401935610020dbc5010da904f609e81bd036d18d60d2827f0b561b9a314c219041516564fd804513f6051424b81ae86bb281c281835c85370a0c14d447183420f0c2ca446788ce2a9423844999aca208221bc783135e250c24c44318cf201f41628636846308c421884370d09187e11f861f047e08e4241461f890608ec0d1431593fe01c418a461795721eb21d0c1e508f628120efc13b07420e4c0ef833301c2200a2fac88d1725073670981cc8be327ec0ba80410611158e2ea89fc877b0e541de427386e209cc17a44178ed21ecc308856284d7280c24483c904d50db617d82f506d90576371815d0db50e763ff8691082d06e6502844d073906de4fd81b7145606e22f7c5d513f117462fa868303a50d461a88a02878309fc22e41518782000c0a845cd85460d961b8836486070c0c50345af8aa21c2a2cac6d10479160e2ed85d90aa2209440e870a8af7140417d8620885f0bec21743038aa2261c181457985aa0d0a248c03b01a5032e49880ca8907120c2488a10811f023c19944dd855a13722a3cdf71b4214c414987bc855336246d085310c3a14e415485d08197032c500453780fa14a61cc8dac8107020c40c44ef8db221ec054888f025513360a581490db5130e2868501093512fe50282cd0ca112d6502848b079211b207ec23b01f906ee12e8045037504ae4fb82d10256068a255c12f024e04d42f88a00894f17544fe449f93f6122c31a449d8626281a23bc4f910c105362448a04828305340a080fb0bde27e2237c2d505bd09f613e8c4102a605c460d8a5918850a06398828086b304741ac43e787ce27f2222c44513f90c7618e89fe86130c244fd44638d2e280a225c8b1111108f6458823c83db112c4fd41e5872a07920a3c3d303da051a1aeca0706ba129a181ca0708c22b24217406b860601aa032c0a500c9028e03880a288bb211c371444f8dfe1d12021c2cd008505460a88da684cb09944514449803a00640e940c18046007c0e94095889227e2015c0c100560252215ca05073a2954237441f940222bc4c3859c882f24fc24f43e5910e281a1dec47b09dd0d9e1f4871108ed07365008df7039905466d4838702a107366fe81cc867f1a944c38460839b280c70483df03990cbe09a872886430d3c2cc4273848a04b410240fd84b603f413942a18542280a0d8ca5303610c76039831586ea0cca185ca07139a204c3868acf0c9d0c162a88a0683df1c140cf406b80d607ba16ec9d113f90a86150873a85a7170434d81ca85633684298861d0a72150414684f5084e0aa67118e130d8619e4149c3991b6109de1fa84e708c109d62e489fc84cb174c22386a084871d0c20b409981320814057809b0ca508f63ad85ae845b281c34f89ab05b908a64578a0083ab280c4a3849a83a30e9c44e836683670e0c0e9418f80ea0c2a08bc89d0641044e3528578813f08b41144099812e027c329408f80960bd2030c9f90d8e067c02080d2804f009c500405380a60262026c9fb0346157c04d81b4804f1e6c4ff80270dfa27f402685cf13ee130425584b5098601d42ea89f900c2009c4fe85cf13ee01d412780a90baa27e426184ab0142201a030c5d7097e018403a85d7065101862628899114e035409d404d93fa01342ea89f8809b01341a789fd0b9e27fc01384c10956130c4fb824f00ea082c44280a100c2045a026c81313fe257c4b48027011e130425584b5098601344fc81130b9e27f2089c9f7049e01d4014806304e202841f28595033e1b1c30889310062063c40381d5110903764fd816b09161884206808880f7018c05b404d8baa27f201bc4cd034500a61278674804f27f408989fd1402009c45b88b90bb9009e4ff80291402261c0478027069e184437e89fd0b9e27dc02686a512f201ec23388ef0a6e1804227845314aa130425a8a8501ba029c01b85dd09aa117c15683750e9a1082089c5d513f1037626084b513fa127422f85dc809b28044fe89690a6e180406c402980f6044c01384c1096a27f42e785d513ee27e401489fb02d6122c02680f501e6022408081d4809b130c4fe85d513f200a44fd85cf13ee02a404784c10956013403287b5074e27fc1ba807106660e5c06c81ab033e00c41278542809b) (q (ReplayFast.packedGroup 6 0x9e6097835884e31ac42fd40ef87d603ba091c173024507560ea8a0284cb0d244fd42598b9e27f211ec33f140d08564ca86b88197032c500420784a60ef20fec443140d078635b89fa83bf0c345034163886e280a09cc799089504de653829109fa054c4fc8ba901ee03ec132813904b21a6c3f88163026e01640ed8c1a839f1e7c0ccc811047905ee65387f0826f30bc4fd89f9175203ec3c240d5994e30bc13e8c7d01aa1aa412c88a3026d05de289817682f31fc412c41778d2e096209bc1370fe1059606f84fc82c731dc63981c882c331f420d86508273002c63b8512826f31dc64485e481ef27e45d480fb00f103be50383cf079a280c2008a0081c309f4634800b18ea144a06acc7d00161454289841b18d231d2069c731075d033e2e5831a819327dc2ab80c8817305ec0bc80cc813f01d4273809983d209c204ac029049e04b40d182d1019d024604885d513f1024650280910b9e27da048c9ff0d5a26ac05489cd0baa17642ed82d909ce01d404c809f0bba1864048809f0bba02542c68a00812b02a44ff80270baa018c04c80950f6a0b8c04f85dd035601d427385d90bb60b642e789cd05f61ab44d5824f07421d9c50080b913fe093c3b3879b00ea018c27382fb004600541b886170e3e040c0cf81df01c200c418c80cd01aa03dc27c84ff08ee120c1b340b982d6093c3cd86190abe068c0e7812d017224c409b40b98e46084416a87e702ba1c54398870f0e5a11d435b83ab119a0d5c2c38464812327ec0488731128e165c2e281fd0b8e04d402380ef0bc61cd42288251045608142278412812b0bec04a833c816b0904371409f8dce280204cc5d90bb60b6404c881d09a20efa04cc1630152009c4ff879b146a018c27385d5139a0bec2ee81ab0132141441c81e704ba0f5404f80610bc60b44383836500ea139c18c85cf0aae1c7c33783e0813334bc05489ff02c6329c25b84fd02a6173c5c980fb0baa2ea403c826518ee26ac35689cd0bb2176c16c84e700ea0e9c1d1879b0bba18640b28c2f0f0a31cc0e487f10b66002c2898339051e350c1d28d8118fa1e1c3df8d371a961fa46c4813904261c54396847502ee04d44ff807509ce0bec360816101320b5437f824f040902663cd82e313fe01d42ec85db05b2175405482df008e034c2f180b9069e105c445887f0aa621d41b982f5016a02640cc8253142607843ca40b993fe01d430b80b9107505de64981770c0228020bbc3a31b72329c5c980fb175230bc3c289ff1b020a3c6a18d4f1aca1cfc6d082930cf2149c1bc83990a5a0b14356861908ea04d412782130356009c3cd807500c6139c4e682fb18d2081c27084c70972139419a852900fa0aec0bb858d140105de60d85eb02d61d9c15782c11bfe385429f8e2d05da122c207828107621c1c2a980bb0632018407980dc827336041d1828f1a8602a44ff84b709fa054c00585cf172603ec2ea8ba900f2099463b85131a5e058c65383390a4e0de41cc89ab0d5a27342ec85db05b2139c03a83a70f36177430c8165185e1e1463981c90fe216cc6a78d650e7e14b43c387bf1a6e352c3f48d891b420a4c6dc8679058a31f417d86db02ba1b8c0bb86c507fa20cc11282df10ea0ed42da85b9082a106413c813902aa1ec41088ab904f505de6178ca713fe0e8c3cd8db9146a01d42738b93139a34bc07d82fb0732360463482150b2605dc7168c1b049e17ac3b3835304e60cd42a98529063201f46ca82bb09da0b046ff8e150a7e0bb424585010b9a022412280a2842b27fc3cd807509ce0bec23a8451026a058412882d5040a090410a8251100d08562a9813b069e085220bc599049e105a10ac599082d059639885970b8a114409a82510d9608ac102841302ba1bec2c5416393fe0e8c3cd83a700ea139c2ec85db05b20bec35689ab13f61cc430d894702c614140f384d70e1a085424284bd06e20dd4453416393f6251c209815d0b16058c0b285970efa2432386c9ab13f61c34500473593f626ac3868a0084231ebc3d6834f04211c362ec85db05b227341a580d902251b3619283c50fc106c64fd849702921b3412e8045036104de30883ec8247048c09b83d7023d1c1e4ff82fb11051c166ca826885130a24503470395421142294cd8113fe13c4294441f9402261c457841f034a2ae42c745bb8f3616ea2e4c5c913f9160634d87330b011a4e6208c43089215dc349822f8bd627ea041c22f06ea020a373c79b103a112a19ec02707d6139c19e46d593f61c440b581b483ab186c0ea44d789ce0c3401383c909ad13a63f4878f0a1213a234cc4490d321a2a366c9fb008a125c34142a794060a9c39d448d8ec612341bb89fe8bff28042ff81190d931d6c0d0458b85aa0b7c4a3856f0b151586502816b09690e366fb8dfd0c6227442b04389871a0e243884349808a0d2235bc16b0046007c00d848b01111aae2e789fc8c5b052c30d85fd8e0621721bdc9fd0bfa03621aeca03079a18b20dbc2fb036d06be0d881ae85130f241ae41dd83ba0dea0e6ce090a72073212fc25f05111a9e07a80cf8066033a350c369098a023428686da82ff05fc0dd469f93f630b422386768d2f227c3f84687902e27fc273830d87e62a14186466f80620b222e5c47f090e2842292c3f5130e12a2291c79309c104f609e89fa878f0f1c3ac41118222) (ReplayFast.packedGroup 6 0x14fc4ff8d810e0a0e6403e8dfd1052383c1608e2509da109c448839b02aa0a6461787cb0ade102c70f857701521d9a0adc9ff1b020e643b74159911608520abce590e0a01f415d838c82ab0adc65384e482730a9c2b3410f8fa20cf433d8c1b03b630ba05fc34d1409001e5028006809f0f5c1ea8226800f27fc003866d140602441a640078cda001c02780bf0122280a05fc9f70ada27e44ff82fb0ae20f541eb83f2809f001c336850513fe0bec142869b140627dc02783cf07aa0f5c22c8791017e27e42c0873304f22ae4087404f93fe139c2544007851e106c63e8db91b0227fc3368a0307be38245c9833513ee17ac0b5804f02ae056c0ac81550ade15a42b68bbf000e30bc4fc8ba901ee224c2e987d1194e0d4c0e486f502f216d415f837902c636e450183df1c122e4c11281391cb237dc1df8c1b0b1a17720b1c19102c60f541eb8df7016e350c6978e2d0c620a1a0b1c79b140614942b8882305c60c4c1d6846d0b0e18443d6404f8bd61a6c20d8db913fe19b450183df1c122e4c19a89f7009e306c4988e2d02c6280c498816b008e08944da82230afe0a5c1e785590e920eaa0b1c2fb0a0a396414b83cf07aa0f5c6fb84e70ab209e40ef827f13f203dc2868413032202dc2e98c2f194e0d4c449858e809f17ac1478b93066a0d2420d8c7d0a2a36e46c089ff0cda280c1ef8e0913ee0a441a9816102c636541cc82d307aa0f5c6fb85751cb2261c4e686e71046207c3508c2f1c5a1a143e88c8510a60ae41f889f9175203ec0c880b70c6e0adc6538d43057e183c2728379105a34e4413804e8aeb0b4c6fb83d707aa0f3c4ff816305f636545c9833505220d4c0b085eb0692106c63e85151b7219b450183df1c1227dc30989ff07322e4c19a829106a605841a4841b18fa145434d8d81140615d42c0873304f230bc55c86851c5a043c3e88791190a1f5442982b90931184e4fc8ba901f6064405b85b5067a329c15c8e2d0c9515c64ff84e709510efe71685eb18fa36044ff87411a720e841df45058122280a1f8c9871406208c2b88581062615fc1d642d38cda280c04889ff09ce12a20b1c16b0cda280c0238783136a088c2bf8505079e1dac1d581630f8624f41f88613034a1564136892d10ae20f41694505844a27fc27384a8852f0bec2738296844f064405b42238d3616ac376850483c7078c19241af8446089c0d742798b021a6c39982788cdb28144ff82fb0a02135a2a7c3a30d69001e38c872d0dd2001a112c79b0a9e089445c85dc844b1a6c4c389cd044918de5c9829113ee03ec19e8ca70de9189e3e8833d0cf6306c617871d0f41162631385888bcb011c142866d035d16763f48db10bc9163e3e881790c9513a6405823287e7116405f410f9402069408786970b1d09e6500859d0ab218dc1f9414f89d23622099c133029d05fe61b84e08287280c4da814304f104e64088138828718641d5411f828605fc08f46b18d4a281a354c5eb0fa11a862b988488d3f0c4c4c3882281e31a944e680f08d2f14341f946878fd20ef20f1c99103c519fe69b838a8cdf1f4440541cd8cf201f436181cc87170e841c542a993fe360415444a5940e14041e484a4847b281c457823c8c931f2c716840a883f281c11e8435103e15421a6c1e70699053e0a7841e8c6339640488e56870b27e403f80f307091816447887a8a971e642a7427584ea1cdc5c9854b18360a42119c2330ec1180663484fc8bff14a403e45fb913a0e5a2f2c7050861178e4fb80f310c516be2ea89fc885301d433f43bf9a5e10a43c583bf055107762d78a0683af310462181d703ba074a2e6c16118d2227a2e3ca05092610aa1b4cd3706c909e60d086d10f02095208ec127023a161413c436386c629dc1b4425788a21be412b45c59a7210a22ddc09113f916e617e875e816302c4437454f8eb6153a2dacca70fe116ce42682c30769169e4fd840d0382084c30281b48b070a4434f8c1a87c330b41f045099c160ac44ff438b905a0efc161c5091a9502164fc8085008a0b44052838a809f14ac161403d809e00f2282c6e107e21b72248c9f901ea1242148c2910ba6169c395868482a3143c0a841af835e27ea1f9c3f5130e0fca27fc69b03b513f6405876106b213e6119841682a301f40a88dac89c317ac2e944df857618c2268c5eb0f9912de22a8864895727ec0e381b489070bec22344658a020e8c1558758889f0bec28087db09ad0dfe503850106fd112e164844683c7078c42f885b0349111e28181e709ad110e4fe88b11166177212fc3a504bd10de1d3889d053d10b6361807d0719106644e85ba882f31f43e644158e621b6a207c55d111a1eb2200c5d513f9091e245824687f302444fe40df81be174c2d3872b10610f860b28c370b4e1a7c60d8830845f0cf43e88c1b088e08ba0bbc51102ed05e61a483530a2605840bc42c3858627fa085c10b13ed01e60b28078877f359c39f43bd9ace1e321dacd6707f10ebe6b2878c857f192415f43a18c9235421b3c5b3057d0d962d98d50852b327414a4359993a1efa13ec27d18e90d5e13e8c76801709f4005415382a631d21a9c15318ed0d260a9800a80b3016426f433f80b2138219ec05918e50a46148842c866b0a4427e40df81be10b2186c76d0d410bb62c18a0685b31a1c50342af8bfe11a213dc11d0955))))) (q (q (q (ReplayFast.packedGroup 6 0x36544ff83990a56089c4fc80fb1b721a6c7048a031cb228046fb83df0c3a38b429c86331c46384c36186791b62367c33f86f5021e173c5c941e58b9e213a05fc9ff017e281450383c90a02079417d81fe83cb281450380bf03ca27fc17d844684471fb43f585ad0f1107964ff85d5073236546c08ca71a5e306c0b8834918fa106c28a833903ca350c147852706f214ac5038a051b72396411389f9175203ec06f835302c21fc42f6882d1b3e36c433c82c51bee1b0c2e78b93067a088c0b1864f04d201f4716838c83cb175450380bf1bee360417d8399194e34bc60d8171069231f420d851506721a6c5028db907921404245816b0bd639641138d9513f22ea407d804308ca1aec06f808d050215941a9825902c22e4c3f8833d0446058c1b3867f06f2367c2958db10c3a19e43618e2d071a01f413488270e8230bc31684d710b212ec10086e50f3611541a7872307fa1eba0edc3a505dd05664e38158839b11ec0f2404f809e168205fc5d5017d055613a821e817f36e460d81711752037c1a98349140a089c65381cd13fe360405f8e2d183605c45d480df06a627e472c8a070f5234bc0bc81610fe20d9c1bc81550cfe0a0c02784e7095107366dc8c1b1752037c11389f901f6281472c8a07194e1bf44ff85cf17260cf41118df713fe0e646ca8d81194e306c0b88ba901be0d4c0e487f10692144c15c82bf06f214ac30e8a0314020f7c69781cd140628041ef8e091bee27fc1cc8d951b02306c0b88ba901be0d4c0e483490a26329c3f882b91a5e0d9c1bc852b0c3a14e411387a90dea19fc6cf8db10cf21b0c7098e231c5a18ca0e6cd370c9e0e8413481db039908d650089310c7618f405e40bf873238b46978513067239645038d9509321fc405f8160844f173c4fb4223869a1bd20edcd9503b5042e155849702161c9c17a41db8a9a076c6cf42159b2a14bc2958d9f073235fc33f41db875e0b0c1de41b98b861f6a073cd430c1e039a0cccd430bda36046ca80e71a6e367c6a58db1086209a414787e8809327e412e89f70922022c0d180490332028c11a8237074a18920ccc9f713f212440954137887e10ba07bc71910cd03be64986fb1921035e06b816b140903ae5018a07086a15f428680da81cf0a3c41640d781ae001c2ea8a07139a06445018a05008e27e4176830881af175409b8007140e27340c8830b1b721a9472b80470f9e176426a81db015236544ff83991b022e4c19a834918fa106c28a89f701ee21a41a981611a5e146c2f58c2f11261f44642885306ce0de429589f9140a010c7168a03092e0e8c5d4819918361c742c980eb01ce021c06b80ef0b2a06e20edc6670ae61a8a0cccd2f13ee27fc1cc8d810bd6365407d841b18fa2e4c61782b709c634dc33f8d9f1b6210c43828827194e139209bc007140e273418589ff073236046ca8db91a862e4c19a89f701ee21a41a9816113f203ec5d48e570bd6189c65381370dea1fc471682bf02c60de41c58d4b0a56367c147859c8323281c4d5823c82c734bc69b41559bee36541cc880c800f175400381e7000e27dc0aa8a0502d627e4021800f940a003c1ea87da82ab2e4c4fb833501ee13840aa8163103630bc44986a9140603c46c08d4306a6058433a8d2f0bda0a3c41683490a260ae41b3884d13fe064469b8d4b0fd236246dc8e591c5a151a0c8cca70de9058e0aa8225140a0f244ff850105f607fa0abc58d0d3d05566ca81551a862e4c19a89f701ee13841a981610692144c33a82b91c5a36e4147852713fe36041cc83790a5634bc2f6882d1b3e36c433c82c502ae27fc502816b13ee27e400384b5091615ec0c581f50b7a028c04480a90ecd055e5018ca70b7a30bc44986a90dea34dc6a587e90122055a0aacd43000e2ea45c989f7066a03dc270835302c219d4141860f02c60a3c6c0882d13fe0d2428982b9057e21343cd85eb1836106c63e89f901f636e41128e59032206640ed8c2f02aa34e46a587e91b12368414985310cf20b1410a41639a86001c5d48b9313ee0cd407b84e106a6058433a82830c1e0d2428982b9057e058c147884d1b2a306c4fc80fb1c5a36e44ff8d81073220b42958d9f1b6219e416282231a5e34dc6a587e90b76055a111c9ff073236046ca85eb1a86106c63e8e2d0d5e382c6978d371bee352c36187e91c2609a40ab853f00fa273441582c109da22440aa8c2f0cd61984381416382c6350c0038ba9172627dc19a80f709c20d4c0b086750506183c1a4851305720afc147884d0f3617ac60d841b18fa27e407d8db9044a39644ff8d81105a06440cc81db185e055469c8d4b0fd236246d082930a6219e416282159c5a22442948df70859076e19686a0832336044ff85eb0506306c6a1841b18fa38b43578e0b1a5e34dc6fb8d4b0fd236241548da10526386c70e85310cf20acc49282c700fa14a44488155185e19ac333856f0781058e6ca8d43000e2e4c4fb833501ee13841a981610cea0a0c30783490a260ae415f828f109a36e40b189ff1b020e64416852b1b3e36c433c82c50506350c7168d2f1a6e352c3f4809102ad058e6dc8d951a86001c5d48b9313ee0cd407b84e106a6058433a82830c1e0d2428982b9057e0944147884d0bd6306c20d8c7d13f203ec7168e0b1a5e34dc6fb8d4b0fd20ef46cf85310a9a187433c86c31c26) (ReplayFast.packedGroup 6 0x35c07a85ad01520b5c3a9818b0b51035e0218a03092e27fc02282f309ce0b241d182ab05ea01ec38385530596035a029cc1b0d0a1f4437a867f02c6175460d804314060f240b584971c1639646c089ff0f3601142f58db90116209c6c482f300ea139c1648df7056217f413583a30a0201ec1bf8e1d04020b2c14d81f5044611541dc80a30422014c39140d7869e199203ec04f001e2a842e78b93066a17ac6178c370ba60d4c0b08d8113fe08941478d431b72035c0e78ca701aa1fc42938379021e306c34287d10dea039c0b1864f1b12368414985310cf214cc03e85d51751035e06b8a0480fb27fc5c983350bd630bc61b85d306a605843f88d8118361a143e886f501ce31f40b1864f1b12368414986791c5a03ec72c810b0a5201f426f410f8b1a1772085cb930e82224206bc00f1b02350c1478aa101aa149c1bc85cf17260cd42f58c2f186e174c1a98161194e1fc41128e5913fe31f46dc8e2d021638b40078d811a860a3c550830b01ae035429383790b9e2e4c19a85eb185e30dc2e9835302c2329c3f88a030a3a147c07d82251cb227fc3cd869b1b7224c42b18ba9021e1bd407381630c9e36240c7824f09ce37dc2848e1b1c3a0bec1188223042200d405485428217306c34287d10dea039c0b1864f1b1236841498531086214a444885d50115035e00785cf0f36227434d80d70216073c16f83fd0bba102430c871508b9042e5028ca7001e36046a1828f083630bc0058c7d0a2a173c5c983350bd630dc2e9835302c20c2c501816b1a5e146c29383791bee1584716848b079227fc0e68e0b044a39646dc87f1028a042c6a185cf17260cd46178c370ba60d4c0b08d81051e106c0058c7d0a2a146c2938379044a0c2c6dc8187036a04cc2ea88928217306c34287d10266042c0da8d37038206040c1864f0552386c70e87d90872041c28081db0da904ce6fb8e0b140639644ff87d10dea34dc32782a91c36101417d81fe8217329c37a40e3913a1e6c237405d935a0172065ca070d4a0c0a05eca07140a280c1e48289097e04e2045c9f901f62ea4653874080c3165c3308663022d001e2e78006809f17544fc40498c2211b2007c00f139a17545008a05009e022c39c80bd0292142c245800f044e27e412e8049004e0f24231825f0d120ab426a89ff039a01ac118806103561772024c04f001e280405e8a0513fe032c21f881d106e142c4fc862104ba05ac0a4848b0d06078420681b50eae070c07185cf0091032e0078a010d4a1c2c26588b90bb9022e2ea804f044e1ea450280bd091627e412e800f139a05ac50088af130e1a944ff86e7026e022c1a585dc81171e6c045850b0d0603742088047035a074416f813305a902fe3bb87e504d902f600789cd140628040c88a030122003a027c401017e2804304800f130e273435284070e3a013c20f85d903ba154411a816706f5013e00786a5017e1c7411389ff1402261c304810b1262101c0ab8a05009e122c1e480a90bb212442a880bd055e032c1d4834f02960c6c273850f0e0d059e36b8450828b34bc6a1828f105d042e10987030bb208d205fc00f139a0e7c6dc8ca7083631f460d8171069214546978339021602fc7058a0502d617ac02782271b2a27e45d481e501be1f441a981c90dea1fc415f8d3706ca16cc10a8a0113fe36041cc867f1b3e36c433c82c5028a395c7168df70d8606642d883a30086011470d8e1d087a19c416882bd079a1a341d8816705ae07d42d680a3034505164ff83991b2a329c2f58c1b1752037c0f287d10dea05c41a981c90fe234bc6c0867f1b3e36c420d8c7d0692145419c82bf1a6e0d942d982151b7219e41628a0113f2042c05f8e0b140a05ac0278227079215ec71683b11bee1b0c709853f028a193c134807d1bfa383c712842707360a643e581b7049e07e40fa840b0146387c2af87f30fb1051600983068223068c151811082170e7c6538c1b02e22ea406f817906a605843f88d2f06ce089c4fc80fb140a003c0138e5713a217ac63e8d9503ca1f4437a8d37074216cc10a89ff1b020e6433f8d9f1b6238b45008db9086209a43c5835b17261d041768c2e817f003c50088af130e0244116404f940628040078987115e0244116400f801e27fc5028a0705f6111c503804f05f627fa027c04f140a281c00783c90a0207fa027ca07009e0bec4ff404f994e281450380bf0ac62ea40b286fd09fe30bc61b84e106a605843f8822713f203ec06a8db90a3a147c0078e591b2a34bc1b38df713fe36041cc857b06f214ac30e804f140e281437e80bf09fe158c4ff800f13f22804498851d0a3e140435d804507461e6c0a2830707721fb420783a303c202a4085404f9a860a3c2f6882d1b3e36c433c86c309ce013c0b98d370c9e09a403e8e2d071905ce34d8ca70dea043c2e78b92828b122c0b98145095509d65c98892846f224c268400f940e003c502834d13fd071e446834f0b3d013e3cd89ff05f6310422480c10ba2074c0e387070fca01c42eb8320801f175411b8a0502d617ac20d8c7d1a5e02fc72c8a07044e329c6ca89f9175205941a48515067227fc6c0839905f616f46178c370ba638b41a981610fe236e424c8043001e013a11ecd370c9d08de2b186fd017e13fc06a8d2f194e2ea40b285eb185e30dc2e9835302c21fc41b38d8106f2)) (q (ReplayFast.packedGroup 6 0x1d920dfc1e30c5e11e20d2c9470f36056430d869b0e621434261841302ba168c3bb86ef0dd206942c583c5121e06fa157cd9507321f02154c2f9033d0a9e2fb829d8732365434382170cf20b143e3829c8543350c3078278853b366c1af82a105ba123c29e80f9053a0a32150c48f0a7a03e414c829d81e20a5e12e8df70bcd0a5633c828701e10a4e6fb81388247366c0918679058a0d7c09b848f02850a263b0869904650a1e3b98248821f09f40874285828e0d5a140c3d1036d08ce3378233082e0d6213cc28f046109c66a187c904e1053e2e2814e82a31dcc29e80eb051a036c124825d1c3a17cc0a885e682870924071814284e30a3c343426d851e08920e4c399039109a606d85e704b907de32381f684cb27ec61785eb08490166634805884bf0bec252415784c2141c0ab4147866a051c0c7417f87c205940bf425d9c4a1b7a07bce2301ed038e71180e28493388c36f42479bfe383a11ecd39074103ae71680ea81f338b407c42359c5a13ca090c84d024108c6426852a83930ed4296406180c20722117c7d1039108963f48d8a835306a45024059844a01620a4c019029108061128200845b17544fe422789a2148a059c0b313f901fe093807e844b011c1174223857204f2110c177027907de0fb81a0808f011c0c7418b940e27340c54215859a085422642179b2a0e642df421581260d72101c5c9175108062f5860083f322440adcd9502b5005e00b8a0483ef18541aa41e5940e079422b41f593ee173c4fe41e5959e10d20f1c0611909077617e82b483b716ac37686f683a336541cc8202839b13c429b41c587321fea0dfc929073903f60df824901f907060d086470c2a1172039c9ff05f601cc1ba8330837b13942e2419998d2063c6388c2d13f6306c34281988377214c27c829482bf27ec501894702bd003e0078d88836331a4349863f0f9a178427241339bfe04ca0d4c3e90b9611b202cc199035213a43178058835f04c429e83df1c1506a6119819998fa32143b0848109f9063e19a85828317281c40e84ca830f037c3298290830735fc0a241818d0a194c418417393f22ea407d805882cf280c09f843d0635058e00389fc82af0e9424a415584261142003c0071401052600f802109dd051e2f586768287036c14640478bd6011a097cdfd025d04f66a1828f0a4d04e62908e20826f0aec29d413385763852098c6c30a7504be3618e14824736846d941219b3e14ba005c00b0a29047e288851482230d24289410f8016144a085c5110a2503e672b854081ef395c27b40f19cae13d2075ce590a81038e72c84f681b7396427a40d7939a281a06ac1111405023e04789fe819b162450040cb8942068205ec44d140902ce34d80f6815b05544fe408b885227fa042c81305b101fe097827080fb14740e6407b869a281a03cc70313f901c627f89fc80d707a4091405980b20186148833c808f01e42e9404186f214b2007cd2f0479001e5028007001e01041a581cf0bb901062ea8041008e01ac02389f904ba0104022806114060524245800f140e1a944c3881301d6091c03f83a30f4901ae501848b029205ac4fc81bb037a0974022804307921cec15082a7048e02142b3807f016e1e9408f82db0b5101864e689d1017a27fa023c0070e621a6c007815915421764023865f0cc21904331859708ba0f0c0be821d113a1dec3f140478d362a84003800f061601043988451001e1cc434d86bf0c5a1172020ca030916001c007889d0f3627fc2ea80a91542176c2ec89f901960f2403081490a0606a417b825d00d6036c15683430fda088c2d680470f36003c44e8a030792122c17b82ad0686052428180db13f209740d4816b02b219a432c894d05c202cc16a81ad048e068c02080ad028e1ce40cf40478fae011c0384061801e001c2ec879b00c21a6c39887030d7e117433486150bba199c08b4071870a091a029c83f10821052003c0070baa27e2003ca0513fe05ac029825d001e01ec0788a0700d6001c440813d0926010c3fb8265089a02dc1f582c90536068c16880710b9e11ac0c1818101520332003c00f00f61e0c3cd85d9113a03c450381cf02d6014c12e81590d3626d403e85d50152176c2ee8585081218640a1848503ee1c5448a82850c6a04c40718047000e17941c282e5035e088428f851d042e157c0e181bf07220e2407c84d9061d01f600789b50d361e0c0b5825d093e0c240e280470fa60b7c18f87eb0fca0ff44a188eb11f618d439681e280f7014c50181b10f36003c44e8aa102d60c24023825d093e0714245814902420784185850307920bdc34480db112a0ab427781ad0fbe20441fe82d50446181c23e860b0bb9014e02985d513f1014e045800f00a6281434d807d136a05ac249830b079201ec22180030b5a169c16b827f08aa156203dc1e10792124c0b589ff05e60e8c28082ab00f60db4165829d01020222045ce09083630bc0058c7d0a2a003c55085cf17260cd42f58c370ba60d4c0b08053039e34bc28d83df1b0208946dc8ca7021e1fc460d83670d0a0de43e886f50cfe34dc2ea8c1b1c5a39646c089ff0bd6022c4138d89056237da029ca05001e2a842e78b93066a17ac6178c370ba60d4c0b08ca70fe2035403e82251b020c2c63e8e2d1a5e0d9c1bc8053001e173c185807d140607840b5849713fe) (q (ReplayFast.packedGroup 6 0x269c4b089fd156a016c4fd87010e4a18e43988a050c5a280c1e4802710da09bc326834710fe1f9c3d6405b93560534501405782c601c44fd40559356280c4d682ab12c2259c0fa850d001601bc127805709921304258805f00ee01541b180ab076d015e502806f0556016c02b80ab004e0eda055c7a701520eea02ec24704ba0a4c14c4007800e27f2024c82d0f8e034a007cdf71402350c07385bf0cf217dc3e38d9b06be04bc0d780eb05820542005ca0513fe27f455089fd001617544fc400b940227f400382d301f609645c9841b18fa329c00587610baa0ad2005c9fd000e0b4c02e8049001636541cc89fb0b7a306c0b88ca70d3602b40bc8c2d06ae05843f882bf0a920d2c6c088730156003c70483df1b7202cc10b8679058a14e4075815101b609243b98df6816734bc33f40ab915e26ac1898112801f27ec0ac83a30c360bec398869b0a020aac35d8361011a072c20a872f0dd223f447c88ef13620874246827f13f61e6c2b7880f08821a441e2400b9402329c16989fd000e30b44fd85bd0d3602b41ab81610fe2350c20d804908b603ec12c8b9318fa16bc15a87610c1e01741cc800b044636541508ba9128e1e6c147861b05f6306c0ac83df0322069406089fd000e0b4c02489fb03220f7c6538c2d0b7a1a6c056835702c21fc46a1841b08b603ec12c8b9318fa16bc15a87610c1e01741cc800b044636541508ba9051e01f460d809d1b721d040558d8104e2003c0ad81cd042e074405940c19c1236e40918c411886112406086950d1e0bd425e849b133e26c436640b382660b1409b40ab97261d040e4409d889202ca024ca030a020f2417d89fd00920b744e681fe8093280406689fd000e27ec16985bd00ba0bec0be8645009202746538c7d0836280c280869b015a04a46978c2d06ae05843f8836900160ce415f8259172636e4155862d1c160e646ca8c1b0e6203ec2bd83a30eca074c1b0828f011a08c437286ed0e2602ac10b8679058a14e4075815101b609243b98df6819b27f42ea89f881570da434385c50baa200204ec26b0bfa027450182ab091218b428083c90e621a6c01383d90a9e2804308805b01aa0d8419389870006023437680cd12ca1052024c9fd140614041e482fb00920b744e681fe8093280c02e8d43194e0b4c4fe8007185a27ec2de869b015a0d5c0b087f105f61404094828f183605c40bc8527009237dc6dc83991b2a0a8430e8db91c1602ac6c041239726350c3a081c904e21f2409141298506135a024ca0113fa063c6a18ca705a627f40038c2d13f616f434d80ad06ae05843f8841b01f609645c98c7d02fa190c25382b50ec2183c02e8399051e306c0b881790a4e36541508ba91b7219040138645140614041e482fb00fa37dc30e81d70626280c4fe800713f61cc412685d90bba15443ad84d508be0ab41b9836f06ea06a42e583a50092108419384670dda04a20ebc13901521d9a0c7c5d513f104e65c9828f1a86280c70580b30e82072413887c9044a085c0e882af0ee6179c29e825d046a0544324813902b505f602e8a030a020bec4fe800713f61a6c37583e702fa17f4135809d031d05f60be8a00831f16bc05482b682fb0a3c4fe8007185a0b4c20d8c7d001627ec3758b93050a058465387f10446350c34d85bd07ce382c501805d073201f46ca8c1b0b5e27e45d480a901f6063c3b387610c1e09e46dc80b30e82072413887c9044a085c0e882af058a123c29e817d13fa001c4fd86eb0b5e27e434d83e70152280c02e85d90a9214041e482fb00fa134c2a8882501b2000412a82ad097a0dcc1b78807048611fc24383f7089d05f60758df704d102ce3cd80c103ae0e9414f40ab81ce085c33c87730a7a03ac0a880db04ba0b0c2f3405d93fa001c02e8a0113f60d2c0e785dc80bb28144ff8a010166280c24483c900ba0b7421582cd0596113a02ecd811bee27f400389fb02fa17545d48ca705a630b42de869b015a0d5c0b087f10166280c24483c91a5e106c12c8b9313f203ec63e818f0ec2306c02e800b06720d9c7058db90bbe1cc4316875508ba02ac37686f101461c4c3f78741022d01764fe86430c821b4434d85d900b9072669784ea82fb0b4c4fe869b000e27ec39880b302fa01e2091c225024505f64fd86bf0c5a117208bc23d105a17140a780d38392071416340b393fa001c4fd82d30165014e0298342816722743cd89fd0e621a6c55085d90bb6045c05980790e4205f44a6894103b621fc3f3887b06861b44420883f01a5076e2ef87310d36170450981c113421dec0ed8578822f22743cd87310d36165c3bd834307fa117432e865b022d05f62ed85d9154222743cd85df0d3610640be81db0b561bb44d0874b064a19f2169ca0505a502b61f080ad17510b4e4fe82d313fe024403d42d393fe120c501428d8a9617720c6ca55031909a61348150826f04dc14642c78c3a19e429c8773051b03ac1464299846a19240a8428d8492036c0a8c29905ba0a320a1c1510ee6386c0d78142832327342dd81908587003c157418b83162092113c5d513f106f611381bc8583036c15ec24904ba0f7c70585e6857720c4119418f831e30b44fd867b037d075e2bd850105f611240eb82ff086e13143f284dc856f27e440386ba856b2ea41f08c2d13f6224c0df42b1900e0c320f1c081078e) (ReplayFast.packedGroup 6 0x792026c1f5009a27ec0448075139a004c35682770a92021c320824f025a00a439480b1010608141208413062601ac22b40878d5a273402689fb0a92022403a801304ee1cc403c8251014202c4041808707ca0c4c30a879d026a081411580b4811327343568013001607f42a48461103a207c18986d30b2e1a72043c3f900d5020e04d809704090136003804d140901ae26384b90bd1001e00381f4809b07d4026806b004e139c127812d005205ac26d84c70d19013603a840113f2124c4e680450d5a004c0268083074603a400d404d80261ab44e685d90bb601d420089f90926280c026881306260f4c500855104ee02241e580868113280c09f831b049e02c2026c0130d5a27340f28a008037008c00f801b049e04b40b582050482104c0264087874606ac09f80750036093c0b581e1016e098c30a81dd04e61b8a041c22904ed020617482eb03b101c62f581ba80df386c70e8693124a19dc42586f280d3054c44f8651036619da02fc6d90c0a031202dc03300620bd41544059939a27f202acba713f231a411987610cf600be0778108802728044d689ff0732360465389ab03ea00bc4fd800718d230bc13e89fd139a016444f87f1156a08b44fc80fb02ee2ea46dc80131b2a382c14786ab1726224c10082bf10e602a402d81f500ea280c15583a303c634bc12786730cfe085c02a405b9a86183c14e8d2f0bed01660a3817f04062e4a02bc035049e0634391404b93fa27143928700805f27fc4fe85cf03ea01d44fe824f005e00cc35e402f93fa17546c08a01135a0e646ca89fd005e18e460d817117260a441a98111194e27e46978339175226ac0fa80fb00c21fc41b38873051e14345018e0b002627342a486410626086c3cd804b00ae26ac0fa807513fa00bc12789cd0a9219041898a05002626b4501850d1a860aac24483a300861d645008087079a0d7431580d50b720494049874f0a6a17642a840578bda20b410b805702e20a441a98ba913f203ec03087f10bda20b410b8db90cf1015e16287d90a7203e40a880f104921dcc6fb40559c1628046fb87d9056614e407c81511b720a52025cd2f01f62e4c1c180f30102020c0a48db918fa0e9c0df87590ec20aac1b48d43054d00be4fe8731156a273422885d90a9200bc32b87250e361954500879b06fa146436487ae805f28044d581f513fa1cc455a839f13f203ec4e686f917262ea40b2804706a6306c0308111194e1fc415c821b002626b46ca8e0b13fe36041cc8d2f051e0d9c439802f18d201641b4804b070603cc0418db918fa06f414e404b935a004c55a89fd139a1cc44ff8ca7135607d41cf89f901f61be45c98ba902ca011c1a98c1b00c21fc46978d81043600bc02c867f042e0e646ca811105720d9c439845104a202a43b38e0b0fb237dc159853901f2054407882490ee636e433c402f80262ad40c540138f36004a015c74713f9004e05489fd12c225944b389ad135607d45018ab50a1a093c4ff82fb07de01d40098a05079201f426b816f0fb6002c26789f905f20dcc1b7802b0b9e00ba009c9ab03ea27fc4b389ad049e27f450180130096173c4fe404b80aa15ec3b38057072e0e9c025829e80af012c09540558baa27e2025c1e1140900963538088802726ac0fa89ff00ea258455a896712ca0fbc12789fd140628141e4807d0016004c1b9836f0056173c0174013804a306c0b889ab03ea258450289ff0a1a280c4d682fb09ae002c63481530506120c63e807d0792004c4fe807512ce0e641278ca7051e350c6ca85d513f22ea407d857b05f2037c227889f044200c46fb87f10c1e0a8469785f70d0e085c15985cf0ece150c14585e31b720b442fc8139025a30b41048196805f0bd440389f90966012a015c1f5049e280c09680b1040a026c11c80ce804b27fc4fe8a0112c224c455a80250e021464128871b0e4a17741be875b0aa900964d68d9500260a3c4d581f512c2015c6348ab513fa25945008a0514060f24013822d175205940a98c2f02fe227c65382210732350c3f889f913f634bc2f68231090631f42d28967004a173c5c98893051217dc34382171b7219e41628237072a17e444781570af60fbc17d8e0b0a1a36043e382af091e14f401587e5109613940fc805c805716641a7875b027617741d4814b0ea210741a280ec804b26ac50181f5135a25945008961140a0f2401381b7156a08b44fc81570c4615ec4b383ef05f6256c286808b038e27e40fa807505f6280c1e4808b062a0ccc1a7836f0232059c168808f066e031c129824b005e10cc0dc40139356280c00984891409004e00983a313f217544fe40138a1a26ac50182ab03ea002c009805f004a01540fa86b303ea00cc127802a80ab26ac02a8a03135a256c4b2850d00b60f24502405b834607d4005824f14060aac21080d508761324258806880571af44fe402583ea093c5018243025a016c25784c7041a0f4401580af004a065a034c4690d66205202fc9ab1406281401383b680b707ac0fa8069048612bc0504013940a27f44d581f5156a08b44fc806300be004c05e83a300b6280c155804505ce0154286802704d60f2431583b3020a27fc0d18075007a01bc10980a9092101be4fe807904a21af202fc79b1356143411689f9140a009c0fa80631406017c10a82cd050227fa02fc9ab133a)))) (q (q (ReplayFast.packedGroup 6 0x27fc6c0807500f60e6463e80a90baa27e4023824f1a5e15ec44f82210b4a0a3c3f888730c3a003c3b086730ee900a65028a011406186c01486390b1a00bc4a385d90ee2176c2ee85850efa27fc0ea84c306a2139c17d89b1133e243c04e86af100a00ac39286cc805f17540148a0513fe2804501858d13f21774000802e805337dc6dc80290c3a01846fb8db90052187460d8171001631a40a981111b2a350c4ff8d81073221cc697828f0a4e329c19c40619b2a27fc6c0839910e607d400589ff013e306c0b88c6902a604445028d2f00c2329c19c83670fe2039c44f8c2d052217d407c40618016306c0b88c6902a604445d380df113e146c07b8366806f157c01b40299b7200a433c80cc805f07d4005807509ce018c04c4029805227fc10b85cf01fa28144ff800b00f631f46348c1b17260a442d280611b020404502849303ea27fc0058b9300c201f404f807509ce329c0178063008a02641d1844d07aa0a9421582e70a3e0202017ca05001627fc03d8c7d18d2306c14885a503ea36044fc8ba7005e34bc33f41019a5e19fc653876081fb34bc5c98a0513fe002c03d80611b0219fc653819881f305ac24981f500c601141d18043089a02dc16783eb054a0d3c25b40f7801631a460d817102a62e9c06f889f194e1fc2073c00b13fe01ec63e81f5013e0bec2738c1b02e231a403180b7002a01a40bd4061801631a460d817102a62e4c148889f194e1fc2014c1f5140628144ff8d8109ce01ec17d8217005231f45018947001631a460d817102a6186c50087a30efa22c40ea84c306a20c8c4d8809d0506329c07387f1113e194414883db0d9e2e4c2cd836a8053176c32385dd001631a460d817102a6186c50081270c8222cc23a813500520a0c65384cf088a039c4fc8ba917261fc407d806081eb04bc0d782bd016103ce697814f1b0103c60e289fe818330bc0bf8c1b13f630bc2f582ba80df37dc6a180bd1a5e0ce4147852710e6187450089fb000e31a405a8c2f18fa306c10f81710b9a1fc40a2800f0b7e01bc33c81310ee631f40608c6900d21fc46a1828f021e34bc19c852710e637dc30e800f016201bc1244099813202da076c0350aba178a075c20514be083a04dc1e7013503a66ca83810b7d010633f80408053139c01440e381ea17ba004cdf7025e092400440e19bee19e415980cc810b079c042862913fd03367048a03140237dc1ef80cc8183002c060804b140103062ed89fc809727f406b86b10096004c03580c081b717dc06740d99b0227fc1cc804081ab19440a386031725034e39881c0818f0e8c35a406d93fe027c164806d033d02ee447888d018d022e653876080ef27fc03a820702360e54199406785aa0842032c00703e6027408a8125148a05ac1a7802101fa01dc03380650c3e0f5405d808b08aa147c1f487110aa606543d584ac814b1874007409580c607d2036c1eb00ca029403684e7004e0252067c9ff1b020122066c539050e02c2057c249016100ae0ce819b0055002600480af01ed02c600480b101f1032631c81f6811f023c4fb40938026024c50340c78b2227da062c8b307fd0306009832a80e3001c03840098012054205ecc2f13f6001c07040b5985e27ec0038c6904f90026078800901b501360268a0680d701ac50340138026281a007c009001d012600480488167002408b40b1801203aa057c00901c502b600481428157002412f407b801201ea050c00906fd027600481de80ff01fc503409780121c5a048c519140d022e0048708810f03645034079801215aa02ec3a9140d016e40e8a0680b3207c503404b930e281a004ca05001227e42ea89fc804f022c199400d80861b1c05b87db0019006e0588422801307d44ff84e705f6006c00a802700b201741e48501036e1e6c127800905a207a4025807500c602a406485430632016a00dc1f50036093c004401b809607d402e89ff004e0f240db80590f3601e42ab831903d21b1c2bd844f05a2093c018854280130174004813f09160f244ff81f5000e01d427380a113fa1ab400980b10036107203cc05d13fe113c01383c9036e07a40fa86c70096164202ec9fd0122280a025c5cf13f9005e49880aa801328044ff8ca7014230b40058c6904fa002460d81870b9a1fc44fe84a700f2382c02583c903ea009c03e808700ba005c0db405d9a5e350c2f68c2d001631a413e818702ee0d9c4fc818113f636e414685cf013a025c43c823304e222442e2821704da19e415782c5091e01740ad40878016139c4fe86ad13f61cc44e684a713f21acc12780130c82185413d86e30052081405484c904ae091438f808680f302444fe404b93fa02445014009815a27ec28c801313fa1ab439886390096273403c824f0e3602a42ee80d9116e25e44bd887d126213543ad85550f721edc0048324815b27dc2e789fc8157156c19d40a18142280c04889fc8017002c0fa40a18792009c0f381b713fd017629e805c806f093c0b583ed006d026e00c801f00420f8a023c9f9175203ec02340898e22022204bc28f1a8634bc6ca85ed046204841cc818281271544195408b8202022a02ac00718d22e9c0bf85a50bd60152047c393020e0434061408987d2064a017c3590ec200bc19f4087939a1ab4194857b02bd01c66348070809b01342a485d90aa22802035c551103e) (q (ReplayFast.packedGroup 6 0x8ec502851f0012001400c823f0c4a139c0398393072a0bec00089fb02d6070c1f48089095a00c4032400d8022281428f81f5000227ec65389ff001234bc1c98395111e002c03d8c7d073236540028d811bee02d46348db9004200440fa806313fe002403a82fb09ce281400089fb140224c400e85010f36003402283a3089a1aec15583b9062e07bc3f68175005a00d4108400d93fe28140008ca7000a074c5008931001608b403d8c7d18d230bc5d4817f0b4a00346fb8db9073236546c080bd1a5e0ce40b280690fe20d9c439861d051e003a010c21f006e03e444f85a508e608843f8877f051e21cc3b080a4801b00046178ba902fe28040058c690ec208cc301800c803b27fc0048a011262004400080bd1a5e28144fd8ca70672223c005807b18fa0e646ca8d811bee02d46178c691b720a3c07c8d43002b149c439861d019a19e410b81450fe2035444f401193fe07d4005809e801300044ff8a05000a004400481f500ea1a041a784e705f60c744fd8015003a280449881f5002a27fc008800900ea1a041a7833b006a093c145401d806e093c308828b0f361eaa00ac9fd0baa27e2008c5cf13f900264468a051bee36e44ff83991b2a3604653800b00f631f400080b50012145c32887f1017a0ae46348c2f1726051c2d28761057e21cc30e8d2f0cfe085c33c80cd140a00040f0856313f1002600289ff09ce0bec18e81f5034600cc00289ff09ce0bec18e81a303ea01d40048d2f111a22ac6538001185e27fc502800b00f631f4634800517260cd403487f11bee36e41cc8d951b02350c14780bd0672149c439861d03ea27ec02a800e801300244ff81f500ea139c17d833306de281400089fb092600fc42c801500220a94446816d003a00044fd803f140a124c4ff81f500ea139c17d83330a3a147c06882f105ce0e8c2b189f8803b01e41a082e705e201441298476802b28140048859000227ec0f587db10aa02a401c40099402281400589ff09ce0bec04e8501140607d403a833306ee01ec63e8399000a36046fb8001017a02d46178c691b72329c697888d017e0ce45c9884b028e19442d287f10ec20d9c33f8041042e187433c80cc800b329c4ff8a05001601ec63e8c690002001410f85a503ea0bec2738075004e223c00e8a010f3600243b083590d1621441b58b92801336e400e8015004636044ff82fb001634bc6348001016a001410f889f0fe219fc07486791bee0e646ca80bd06720d9c439861d06e20a3c4fe80cd001e031c2514005800202f44ff801503ea0bec00584e70c2e34bc19c8075004e223c1a78a0500f631f41cc8d951402008400e87d9000a008c6c08df7016a30bc4fd8c691b7224c400b84030d9e2e4c32881470fe216941b3876110e619fc30e80e90cf204c400482af01e6139411b85d513f9005600a85d513f900ae17d89fe802b07d40058c69000202d46178ba902fe227c3f8817713f2007450080210fb20a3c4ff84e71b0227f46fb8db9008e31f42d2802b113a014c6a1813d013e34bc3cd85ed002a029c05d83dd087e185c1a780490bee1d8406085b70d15005600a89f880a727e40058a0513fe010c04f801593fe0b242738063002a067a015ce0b136a2804704844313fa281400089fb09160f244ff807513f2139c02981a702ea1e6c0e786470a020bec05586170546009c1a781030bf617640658423108a00ac266871502d200c402f873c80a7014c704405f88a607ea029c9ff09ce281422782fb0029011e4ff807b140900c601881f4803702a42e785e2801b09d44fb400193fa27fc00d8a011036139c00082dd01562812000c01b00c227fc01e8c7d194e07d4005809f00ea093c6978a05140231a46dc800d1922082c075811f0d5e07ac09a83390a9237dc02f800b03ea27fc03a824f001a03ac6fb820b0d5e15246978ca7003600f463e8c691922047c19c813500c228046dc8001008e27fc1808a0507aa000400581f500ea093c00680eb025a04d410586af00c2280442c829b05a2014c093811d088a02a45018543017212240c485a880a700042ee40479a860a3c2e785270bb22e4c26781a1066a011c054811d02a6227c2d286750ece382c3b085ed0bee014c067405f816e1b1c0cf8d4300620a3c3cd889d0b9e149c02f85e317261d9c36887d90baa0cd4023811d02a6227c2d286751c161d842f680da80a7028c3ec400d8bb227fc0fa800b013e2814029801b00c2010c164803d049e02a42e785db0ece00344ff81f50016027c502800100c602da006c0d30342191c1228615001a0f54165829a801b002c04f8a0500860b24273800d0fb6023404e850d082901862ea89f880a7006c4ff803d03ea173c2ec80610f36176444e81f50bf620442ed85dd0c8e034c30a86ff0df60b540294061844e002c4ff809f00ea139c127801b051622ac01882c900da009c00082450a92034a01ec1f50016027c03a84e7049e28140f380850416175410c89f9013a0c0416486c700621e6c44e805e805f382c09783df035e02ba015ca010b1a11c2014c48f0a7a0a5c058401b80362a844fe401b93fa27fc054802b0baa27e41d185cf0052281424482ab0a020f240fa800b09ce01d417d80a10af62164127801b05a21d5c01e85428037020c00d402b940a00a46fb81f51b2a002c6348db9194e1aac5c9833502a6) (ReplayFast.packedGroup 5 0x640018a01126227fc0fa8075140a280c1e484e701520bec38382f5014602841a785d703e203b419d4005800a158c4fc40059406281400081e1000207d44fd80050006068c00685ad140224c43cd87ed081d00362b18001017a34bc0fa8a0513f6329c19c800d001631a405a8c2f1726051c44f885306ce280c00281a30076003c63e828f0ec227fc03a848b1c1636046fb8db9046e13940b5807d049e00cc206808f04c2096c1fd80b2801f281400089fb091627fc0f685f10895000e4fe804f03ea005400180111c1228041ef89ff0016000405e8c69016a087c44f800d10a60ae46978367051e36045028df71b72025465387610cfe0da406c80490c3a17dc0668d430cf2010c1f5800e8023001400089fb0abe002c12789ff00ea27f4502816b09ce122c0088083034600cc35e401193fa00040da804e8007000405e800b18d202d410f889f001a214c15c8d2f06ce36045028df71b72280c1e48ca70ec2003c33f867901b21874502800113f6280c2458e0b03ea001400a803708e6093c4ff807502d617ac60d800d1bee28043b98029035e02c41248e1b1c3a1f64389843900060504015844718fa329c008801b17522e9c206826104b603943128024803734bc0058d8113fa00046178a0118d236e441881b1029e17fc13385cf1725003e0fa89fd140a001400089fb002a00dc4ff800b013e0a3c697800d18d202d410f889f10a600246c087610cfe03c43e3814f0bee13946a1800f0b8e0b742e7803d172631f442840158016000405e8c69016a087c44f800d10a60ae46978367183636046fb8db9070e0044020861d002a27f42ea8ba8802b329c6dc8d811a5e19fc00589ff09ce07d4127809b18fa31a400089fb0bd630bc41887cd09ca053c078867901fe00244fe8df71402005406689ff09ce281416e80aa802b173c5c9826709e217fc01780ac80230034045400f93fe281442c82cd08a6025a006c0050eea00340fa824f006627f4002877503ea038c4ff8075000617840778a010c061e6c061888f0c1900360fa8a050c220004002838313f628044988036801327f400485d513f1002600689ff03ea00244478a05000227ec005809f01f100364ff8a01001e24c4502800b09ce00340558001017a34bc653833900f631f41cc8d951b0237dc05a8c2f18d236e46a1828f0029003e0028a0513fe002c273800d015638240fa800113f6329c004888f00f60e646ca8d811b72027c07c806e801b27fc0fa80091402003c49884e7001a01cc1a780050032028c11f823b072627f4502800113f60e5430f851f150a223c0b5824f07d206543d5801a801f00340fa89ff0146))) (q (ReplayFast.packedGroup 4 0x1e6c033400f80020014500800713f6000c009801f13fe002400585970a92008c007800c80030004500400f83ea004c3cb8277065d00062a48000800f2804003822d13f1001e00380050026000c00f80090016164c0078a03018a0052007c6ab03ea28140b5824f0916001c00280130006007c004800b0b2600744ff843f12621acc3cd80190bb600440068277001e006c0a581b5030a159414580770276175c1c9834f002e0cec3068655035a055406e850709f61b5200cc0050026000c00f80190bb60032003c1f5000a004c697800718d2000c60d8db9049e17ac0b88153021602a42e785d51726213c4fc8ba9194e0a440b9822f00e203ec19c823306ce27fc6c0867f01b2280400f801d087e005410b8679058a37dc013828f01ea0abc0a787c704ca17dc39886151a8600941d182ab0561009e6dc80e080030004025402580020132011c00100d50086000809280270004009401f8002079200ec0010615006e000807e8033000404840158002021a008c0010609003e000805c801b000424e400b8002016a004c00100b1001600083108007035c000c00313fe27f45028001185e002c634807b18fa16940a385cf1725000e4fe800300122804002858d001a176c368400d940227f400180050b1a00243c18842800b158c4fc8005003e) (q (ReplayFast.packedGroup 1 0xc0078013003e002400389fb0016165c00089ff00ea10fc1278731140a0084011800d07ea032400d87970c2a04d446886e302ba09bc2a2838f00ae) (ReplayFast.packedGroup 0 0x13fa15240fa8a01000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000810a000008000000800000000000010048010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000810a000008000000800000000000010048010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000810a000008000000800000000000010048010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 90, 100, 155, 183, 205, 207, 212, 219, 234] 0x4000810a000008000000800000000000010048010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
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
