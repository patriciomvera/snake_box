import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x157ea8290)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61742d853) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1857032aa)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac31823) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe1842f81f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1101e9)) (.fork (leaf 0x13222443885) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12b64f278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225c43817) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3846f89f)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c8e8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e84d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c718a7)) (.fork (leaf 0x18a29444885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc36869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c23045089f) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2bb)) (leaf 0x19a32462885)) (.fork (leaf 0xee19c31827) (leaf 0x11c808))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x17a6ed2a4)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d42a835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b43584d) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1422644b819) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c23746c8d1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea394718a5)) (.fork (leaf 0x11621441803) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1c43782f) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x18c711620)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1131ef)) (.fork (leaf 0x13225449885) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21d434859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x173ee05be)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c2e859) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1b232462849)) (.fork (leaf 0xf61bc35863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0xfa1d43685d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x9211404805)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 62 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 55 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1696cb29a)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3105209411822042882) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e234464851)) (.fork (leaf 0xe21b434851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1121a1) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746685d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x64048)) (.fork (leaf 0x17e2bc5588f) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1548f8)) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e23c4580f) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4584b)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xc958b240))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1b22844c819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xc216424819) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc59897) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x15b6af55c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2981b) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12621c42883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1c43784f) (leaf 0xced96242))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x188f0a612)) (leaf 0x1822c450841)) (.fork (leaf 0xda19431845) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f236464899)) (.fork (leaf 0xf21dc3a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1508f0)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1b435863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e25c49887) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1201c02803)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(prev h 61 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x14d86a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3105209411021441004) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2384688cd)) (.fork (leaf 0x1e21c437869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1121fb)) (.fork (leaf 0x1c230450891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19231442845)) (.fork (leaf 0xe21a433829) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x10f195) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x17d6f32a6)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1c21842c821) (leaf 0x119882))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b446885) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b899)) (.fork (leaf 0x108175) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16e29c51827) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1c43684d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b22844c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2944a835) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 58 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1616bb296)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1d239c718c7)) (.fork (leaf 0x3043085109211421841802) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x2b3)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1da2b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1776e72a2)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c21842f859) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29442825) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf61ac3182b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10d1f7)) (.fork (leaf 0x1b22644b895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6e861)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(start h 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16c6d129c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a464869)) (.fork (leaf 0x14e23c43883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c436831) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1131c5)) (.fork (leaf 0xf21c434829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7c078)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x181efc5f6)) (leaf 0x1822fc50841)) (.fork (leaf 0x1c61ac32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1622844888f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1762bc568ab) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xf216424819) (leaf 0x14226410819)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 53 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 59 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15a6ad558)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18210418821) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x17626c4581b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1887092ac)) (leaf 0x2023045c841)) (.fork (leaf 0xd219431825) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a626c4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23846c859)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1706d929e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1161e9)) (.fork (leaf 0x19226444887) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be5049e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434829) (leaf 0xc057923a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b817) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2d459893) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 48 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1656c3298)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ba1842e84d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3105209411822042804) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc36831) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422805) (leaf 0x10ea1b)) (.fork (leaf 0x1c230450899) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bf)) (leaf 0x1aa32462885)) (.fork (leaf 0xf21c434867) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x153876)) (leaf 0x1171bf)) (.fork (leaf 0xc216428821) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x10f1a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12c828))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14b866)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1842e85b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12621441803) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1fc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1be27c4d88f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x158900)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xde1a433863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16a25449885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4708c1)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1766e52a2)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xc217c2c851) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c4688b) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2b452825) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x14e8ec)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3bc3f86f))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23a472869)) (.fork (leaf 0x18e23c44887) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1151d1)) (.fork (leaf 0xe21b428831) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xd219424829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d45a875)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x73)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1816fb5f4)) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422444788d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x34c3985b0ae15029c51026) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1ba3346588d)) (.fork (leaf 0x10716d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2cc53897) (leaf 0x1546a1540)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 59 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xb614c2581b) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c42883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x122814))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x11419b) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1578fe)) (leaf 0x20230450841)) (.fork (leaf 0xea19431845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b23244c859)) (.fork (leaf 0xf21dc34859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1d62b45582b) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1736df2a0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19222442809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a29451825) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1d2324638c5)) (.fork (leaf 0xda1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10a20c02803)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1686c929a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xba1542681d) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c437851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa33462885)) (.fork (leaf 0xd219c24829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x114195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x43)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e6f52a6)) (leaf 0x2023045f8b9)) (.fork (leaf 0x380400610b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b47286d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1e43b857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ce2dc53887) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1c43684d) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x3a06c0a813)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1626bd296)) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x12a23442883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x42004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1528f4)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19626c4788b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2d452825) (leaf 0x12f6574ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1141f7)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c68861)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1322240c809)) (.fork (leaf 0x16a2cc52835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14f86e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f857) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c434851) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a424829) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e2644b887) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822c456831) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1558fa)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a625c4a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23645c879)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x820f41081d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x157ea854e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2981b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17626c4981b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x15687c)) (leaf 0x1822e450841)) (.fork (leaf 0xea1a432863) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23846c899)) (.fork (leaf 0x105177) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762b45588b) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x16fed829e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131e9)) (.fork (leaf 0x19222443885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19216424809) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a424829) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x10317b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e2d4598a3) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x164ec2298)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xc21742681d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x18a2944a885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc36851) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844c891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2bd)) (leaf 0x19a32462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c888))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x54028)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x17aeee2a4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c21842e859) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a23445885) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x10e1a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xfa1b43584d) (leaf 0xc6585308))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b22e44c897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d459835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(inc h 57 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x15eeb6294)) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c42883) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x158880)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f21e43a869) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f4788c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422644b895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11221404805)) (.fork (leaf 0x1762dc59833) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14e86c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xc217c2d84f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e21c436869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19a31442845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x6604c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1816fb2a8)) (leaf 0x2023045f8b1)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b46686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba334658c5)) (.fork (leaf 0x10616d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f23d45c879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1322540c815)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x14a864)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d2394718c5)) (.fork (leaf 0x14621c42883) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1c43782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x10d19b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x15787e)) (leaf 0x20230458841)) (.fork (leaf 0xda19431825) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f236464859)) (.fork (leaf 0x1f21e43b875) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2ac4582b) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x172ede2a0)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x202384608a1))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13222442809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29451885) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xf61b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c49817) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2a04c02803)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x14d8ea)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc28831) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1181fb)) (.fork (leaf 0x1c230450821) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433829) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x111195) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1f43d83b) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x60040)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17def42a6)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1c218428821) (leaf 0xb0559232))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2344280d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1e43b867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d636c668cb)) (.fork (leaf 0x1da1f43886d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1422644a819) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215424819) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d452835) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x161ebc296)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d183) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0xd259d244))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2b5)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xee1bc33863) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23bc68871)) (.fork (leaf 0x13225442815) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622b45288d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x152874)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c28821) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2d452885) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xd618c2582b) (leaf 0xc458123c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x112a23)) (.fork (leaf 0x13225c4a819) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb21240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 0 1 0 (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(start h 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x16ced229c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f857) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x18e23c43883) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21a428831) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e438869) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1161f5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7f07e)) (.fork (leaf 0x1e2304588ad) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15587a)) (leaf 0x1822e4588a1)) (.fork (leaf 0x1c619431823) (leaf 0x11a884))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc7586f)) (.fork (leaf 0x340580a012223044010) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235464899)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a45c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 53 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xce595242))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x188f0a2ac)) (leaf 0x202304588a1)) (.fork (leaf 0xea1b432863) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23644c859)) (.fork (leaf 0x108177) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762b45582b) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d95b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13224444885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023f46e87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0x1d21a424829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2d459833) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x165ec4298)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411821441004) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc34851) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x110a1f)) (.fork (leaf 0x1822844c821) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x63e)) (leaf 0x1ca32462885)) (.fork (leaf 0xe21a433849) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x10e195) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214424811) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1538f6)) (leaf 0x118a2f)) (.fork (leaf 0x1c21842c851) (leaf 0x119802))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a24446885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51887) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1722844c895) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(finish h)⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b8e6)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621441803) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1a233c668c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18ff182b0)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee1a433863) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16a2644a885) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1f21e434859) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023e4788e1)) (.fork (leaf 0x1da2b4558a5) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x176ee62a2)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d432835) (leaf 0x12581a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf61ac3184b) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1722644b895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x9a11406805)) (.fork (leaf 0x1762cc51893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x16bed029c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x13225444885))) (.fork (.fork (leaf 0x101133) (leaf 0x1f23c4748c9)) (.fork (leaf 0x12e23c43883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c436851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x10e1c5)) (.fork (leaf 0xf21c434849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13225c49817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1181dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf3)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1e43b837) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x10d1a7) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13225c0c817)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 53 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15deb4294)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf616c2981b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14622c42883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1c43784f) (leaf 0x122894))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x11519b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x18c7112ae)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0x11b886))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23644c859)) (.fork (leaf 0x1f21e43b859) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1622b4558a5) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x173ee02a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10aa13) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226448889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2364648c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e25c43817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1151df)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b826))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x5209404805)) (.fork (leaf 0x1762dc598a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 62 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x168eca29a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234464851)) (.fork (leaf 0x1e21c437831) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1101a1) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ca33462885)) (.fork (leaf 0xf21c434865) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x117195) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x154878)) (leaf 0x1822fc5c841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x11318d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1e43b837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e29c43827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d474879)) (.fork (leaf 0x14226444819) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c236468861)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1a624c29813)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x14c868)) (leaf 0x1f23045c899)) (.fork (leaf 0xc21742a81d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de39c718c7)) (.fork (leaf 0x14a25442883) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2384688cf)) (.fork (leaf 0x10c16f) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1822844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x4c018)) (.fork (leaf 0x1da2c45688d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1962ac4788b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432835) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1b22844c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd212414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14f8ee)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f84f) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10e1e9)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0x124898))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x1d21c434849) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ae2644b887) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e22c456831) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x184f022aa)) (leaf 0x1822e458841)) (.fork (leaf 0x1c619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c43786b) (leaf 0x121892))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ca38c51863)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc21741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1576a754c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33621b9c373070b0e0c661437386da0dce1b98cb086db0dac1b6c36d19290dae646836b85f2323a0c8cd3f0323064469e401d803a0dae1ba836b86e20dae013836b86fa0dae1c1836b86e60dae6a9836b9aaa0dae69e836b9a7e0dae010836b9a6a0dae07b836b9a360dae684836b99f20dae674836b99b20dae661836b995e0646650819197ba328a07bcd3f01ef34f407bcd0d01ef2fcc68740219a7e008669e80219a4600865fb8d24803b008400ec37d003b009c00ec375003b0dc400ec383003b0db400ecd39003b34ec00ecd23003b349400ec191003b330c00eccd9003b33a400eccf9003b342400ecd1b003b347400ecd0d003b343c00ecd07003b33dc00ecce7003b335400eccc1003b007407bcc9501ef32ac07bcca101ef328c07bc0f706d71b545cf401d991a007600e8c8e83230dcc0c8c36d032332bc0c8ccb10323328c0c8cc9503230644647402186d600861ba802186e20086013802186fa00861c1802186e600861b6802186ce008668f80219a42008668680219a12008667c802199d2008666b802199b200866658021998600866578021996200866508021992e0086010838598f231fa1bec38306fb0df4662438399720e0e17e8cba86d70dd41b5c36b1a150dd667e8375800633fa1b5c37106d70dac67d437199da0dc617f8cee86d7009c1b5c36b19d5009e1c2802786fa009e66d802799ba009e6658027998a009e65c8027804e32ea1b5c36b06e30e1466f436b86e20dae1b58cc886e30dd41b8c371196d0dd61c1837586ea327a1c1c38707070e0c6454387a14a0e1e8518c76870b0dac1c2c37d198d0dae1b8836b86d632d21b8c37506e30dc464e437587060dd61ba8c888707428c1c1d0a118e90df61b5837d86e632ca1b5c37106d70dac64d437186ea0dc61b88c8686eb42841bad09f18e50dce1b5837386da32621b5c37106d70dac6424371a13e0dc684e8c7086db0dac1b6c36719050dae84e836ba13631ba1b3d09b06cf4264636436186c241621b2c36120ad0d8e82a8361976a414a005c00b1e0d0d7e0058f0486b3002c781435380163c021a7c00b1dfd0d2677e800b975a3bea004c009001730cc005434780120d1e618800a800f0024003cc2f0015001600280079856001a19fc005067f30a40034337800a0cde613800686630024198cc030015000e002800397de001a000c00100072fac001432b80020cae5f4800286170004185cbe700050bfe00082ff97ca000a17ec00105fb2f8400142f980020be65ec800285ef2edc17bcbaf178d0bd65da82f5975a2f12179cbaf05e72edc5e142eb975a0bae5da8bc085d3295400542e794a6002a172ca5100150b8e524800a85c3289c00542d9944a002a16aca2300150b4e50f800a85a3286c00542cf9432002a166ca1100150b0e506800a8583282c00542bf9412002a15ec00b057b281400442bb80160aee50180088573002c15cca0100110ade00582b793fa002215ac99f000d0ace4cd80068563266400342af932e001a156c995000d0aae4c980068553264400342a792c2001a152c95f000d0a8e4ae800685432564003429f92ae001a14ec955000d0a6e4a980068533254400342979296001a144c943000d0a1649f80068507001c141c939000909c60038271926e001212fc9130005093e4878002848f243400142439216000a11ec7b3000508e63d7800284631d0c005422f8e7a002a115c73b001508a639b800a844f1cd4005421f8e66002a10bc717000508463888002841f1a3c003420d8d1a001a105c68b000d08263448006840f1a1c00342058d0a001a101c683000d0806340800683ff19fc00341fd8cfa001a0fdc679000507e633b800283ef000c0fbc673000107d600181f58ce200020f9c65f000507c632e800283df196c00141d18cb2000a0e7c657000507363298002836318fc00141ad8c7a000a0ccc63b0005065e31c8002832b18dc00141938c6a000a0c8c6330005063e26c8008831b135c004418b89a600220c4c4d10011061e266800882f7132c0044171899200220b6c4a10011059e24f800882cb12740044163893600220b0c4950011057e247800882bb1234004415b891600220acc4890011055e243800882831214004413f8906002209dc009027712040054135801204d623f800a82670024099c47b001504be004812f88f2002a096c40f0009049e205800482471024002411b880e0012089c40500090406200800481fb0ffc00240f987ae0012079c3d1000903c61e7800481df0f2c00240df87920012068c3c7000902ee1e18004815b0efc00240ab877a0012054c3bb0009029e00280a7876e001a052c005014b0ed400340a3800a028e1d8800681430014050c3af000d027e002809f875a001a04ec38d000102661c48000812f0e1c000409587060002049c20d000102461058000811f0804000408d832a0022045c193001102160c7800880e3062c004406f82ca0002036c163000101ae0b0800080d3057c000406782b60002032c1570001018e056800480c302ac002405981520012025c0a70009010e05280048083028c002403f8142001201ec09f000900ee04b8000807302540004037811a0002015c071000100a60358000804f01a4000402580ca000200ec0430001006e0208000803300fc000401180760002006c0390001) (ReplayFast.packedGroup 6 0xe540f2cc0503c9161e16b8587974e161e16b858785be160e5d485838f82201a276c4ed1fa916062768fd28aff13b47eb457b89da3f622bbcfe70aef110c7f44569a07a15a6286903e827f150409fc545027f04fc2aa4567954e159e554825c8ac71554249c0070925157609682ea8aab14042aac4f905e914f642488968a7720ec5d4429385262e9a171cba505c71e84171c7a905c70b8c26645378aa60972299cba30a6712e40f245318bfa14c626c85318a020bd2294c1e51745147e3de83948a3b152c28ecc050a89146e1ce84708a331c1c17943df87d60f7e1ef82ea8a2f210c44b451187ce14461ee82ea8a1f0344287c0df0c01141e3d28ba489ff2e9427fc7870f4908d65d48235974e08d63e9823489eb0bf427ac01500e513be4d284ef93560bca276cfcf09db00147e844db85ae0c420c2cbab030b061418344d98bfa13660c4860089af26b426aca71169d134e5d184d3833e134e0da839489a32a94268c9af1299133e36184cf974e0b5a266c77d05ed132e4c184c9931213264c784c9976213261d2846c898f01e4263c075177913165d184c583c213160f184c580e213060b382f4897f25e425fc96b05e512b623784ad88da12b607984ad81fa0baa250cba30943130c250c05b03c1125e25b8496893f29cc24fc4ed176512760c08ba08937152424dcc250a8512660fe82f2892f0e942a1449585e612563e284958d6a201a248c0bf1741123e3bf848f8f120bda246c62d1739122e05f825c891312e45d14487884e2e82242c753090b1d2417b4483954e2d5a240cb9f09030144240c0c5021511fe2a9847f8ab62d5a23ec42308e111ee3aa8ba488f32ea423ccb1908f31c1c41d444b930a112e4c1844b92fe112e085844b80b62ec221bc34705e910ce1f2843387b60baa02fcb9f00bf014c02fc05f08672e74219c6970de510965d58425875e223a0c1c17f0307060c20ec88f175510560bf8baa86970d2c5d84411a12e429a195c32b1f21103e1958f8e881b0cac7c6440b86563e2a204c32b1f1103de07b8e3e880f03dc71e440581ee38ea201c0f71c71100607b8e3687ff03dc71a401d803a373207ac0f51b6d0ff607a8db487d303d46d943d781ea36c21eac0f51b5d0df61be8d8e87a70df46c643d186fa362a1e7c37d1b110f361be8d86804f009c6bf436d86da359a1e5c36d1ac904f609e8d2e879304f469640cd819a344a1e3c0cd1a210dd61ba8d0287870dd4680437186e233ca1e0c37119e104e609c8ce2826f04dc66843bf826e333a1c1c383197d0ef61c18cbc86d70dac64943bb86d632421b3c36719010ee61b38c7e876f426463543b5975e1862199cbad06650cbe5d6832e846b2ed411a43b3973a0ece01683b3979200ba1d8c523076317ac23a43af8e4e0ebe0bc8b9e875b225c5d54035806a2e72148c291174d0e560f58ba28727030c1c9c0c907271bcc1c9c64917390e3e5d5838f858a0c321c6c46d071b0344238438b973e0e2e070838b817e0e2e1f0811087132a9c1c4caa904c50e1e5888b5286573e14195c0011f0d03de71880f7865638ca013c36d004f35ac013c02701ed0dce071837381ca0dce5d3837385d60dce3688373866e0bca1b6c13d06db0dcc1b6402786e6009e0138d36827b033409ec13d1a290dce09e837386e63462066cd0d019b343c061cba101870334061c0c3070f2e741c3c69b173d0db6699836d9a960db66a6836d804234b209ec13d06db0dd4682413d827a0db61b88cf4827b04e409ec36d19c904e609b8139827a334a09bcccb026f333403fcba100ff01fc09bcb9d026f19ac5d2401d81ea007600e8db881eb36ac07ac3311b59007600e80f5804e03d61b980f59b4e03d66c980f59b2a03d61c280f5826e03d66a780f59a6a03d669b80f59a4603d669280f59a2e03d668680f59a1e03d607a81398da62e7a09bc37d026f007409bc13d026f0db409bc371026f0dcc09bc375026f369c09bc385026f36a409bcd8f026f35c409bcd7f026f35a409bc139026f334c09bcce5026f04dc1c3ccf5070f341468c43859b2a0e166c983859a7a0e165fc8d3e826f04f409bc36d026f0dc409bc375026f364c09bcd69026f35ac09bcd57026f352c09bcd33026f04e409bccd3026f339409bccf5026f341409bcd15026f343409bc137174104e66ab81399b2604e6665813982722e8200ec37d003b00746c8437d9b060df61858d84803b00741becd711b0103de07b8d4e804f0dcc013c0271a390dce1b9837d86ea341a1b9c37306fb0dc467b437386da0dce1be8ce6803b04f400e436d827a0db61b98cd4827b04f41b6c383198104f61b6813d86d604f61b3813d995604f6656813d994204f6651813d992604f663f813d98f204f65e98c7a803b007409ec373027b0df409ec027027b0dd409ec371027b35bc09ec0f7027b353c09ecd6d027b355c09eccd5027b339c09eccf7027b341c09ecd1d027b34dc09ecd17027b346409ecd0d027b341409eccf5027b339409eccd3027b332c09ec13d174103de01380f786da03de1c180f786e603de1be80f786e203de1ba80f7804203de07b838583220e1668d838599560e1669a838599820e166a8838599aa0e16698838599ce0e1668b838599ee341a013c027070b0dd46844027804e0e161b88cf8804f0df4013c02719d10df61b9837d86fa)) (q (ReplayFast.packedGroup 6 0x82429d47b182ea042e05f810a8f5f14dc3d7c08504c51e8603f83848def02e417546298c522e7237ac4c30b3110564d6841596fe2d4a1aacbb306ab10641aac687069b0d341aac355177904060808415825a05421dcc0fd0773048c0a84033973a00ce0168033979600ca1c2c7a117490e0e5cf83838dee0e0e37a838381860e0e24e862c86fb2e4c20a436b974a0dae3be87a683232e840c8c68b0323053c09bc13105d503d60c88d46803b0074013c0f5004f0dac013c13d004f0334013c375004f0dc4013c139004f04dc013c383004f0d9c013cca7004f328c013cba3004f009c1becb9d06fb0154650402786d6009e09e8027819a009e1ba802786e2009e09c8027826e009e1c1802786ce009e65380279946009e013837d973e0df63258ca0804f0dac013c13d004f0334013c375004f0dc4013c139004f04dc013c383004f0d9c013cca7004f3284013c02706fb368c1becd9306fb0f241bec0fb1a450dae1b5837d86da0df6013837d9b460df61c28d4686d7009c1b5cda506d70f4c1b5cd711af906460c8836b80420dae1e48d48832306441b5c36706d7329c1b5c38306d704dc1b5c13906d70dc41b5c37506d703341b5c0211a510d9e1b5836786ce0df61db837d98d20df6633837d87720df663c837d979a31ea013c37d004f35c401347ad97461eb672087ad8436390a3cfced70f3f0b7c76a47999f561e6619b8fac8f2b2e843cacfdd0f2b10a47ed478ba0161e2e003900c8f1340843c4c4bb203d1dfe814877f801240aa3bdd07b0ef741f43bbcb1b17511dd682d87758ab641723b9c4270ee710a45a9476785ea1d9e2aa87678952150a3b2c69105e5065e2aa86028293073c0a4c197177d02b65d080ad829a02b60a480ad97da02b623680ad88e202b61c680ad815a1d9609182ea806300cc018cbd500611d8e3b78bbe8ec3011c5de475f83462e8a3aec1c70ebb06f45de474f9e121d3e4518f0a8e8f3c8c3a3cf250e8f232c3a3c8bf177d1d1625886768e8701440f0474181b21d0606e8bbc8e7f19dc2ea473d900e2e9a39dcbb30e77228439dc66912091ce6175873981e2169239bcba10e6f01fc39bc6690e6f18b439bc0bd17391c3e5d4870f90861c3a39acbab0e6708540db4731800a0bca395c2a505e51c6e832871b8ae2419a38cd08d211d1c5e2b785a08e2b230c38ac8bb0c151c4e0928713826210ca388cba90e231e145d2470f8f8214ea386c7c10cf11c2e1fa859a8e13018417546e98dee2e7a31dcb9f0c7702fc37441b7860e2eaa0d9c1b7036706cc5de433d867a2ef20e5c1b90397072c17a439f873e18ea37fc5530b311b1669186c58d8a349237ecbd502991bc65d986f192061bc662c89008ddb105c376c41f05d51ba602d86208c4b18945ce46e781861b9e05f86e781921b9e5cf86e7973a1b9e35e86e78c821bda36dc383026d1b661f7846c8dab3c2436ac8b31e151b264508b9c87b30f6423746c188e21b0623686c187c61a0a350c6a10d1d1abe077828e8d5b02e4356c0cf0d051aae35a86ab8d860bca351c07d0d470324316469b8d362e92350cbb30d4330f4484469b8f0a2ea2347c90317651a36316868d81922e72345cba10d1702e4345c125029d1a2637a8b9e82c315140b0c54102c306240b0c16105e91a1e5d9868786f61a1e5eb83808d0b21245d44683886a1a0e21d82ea8d032e9c340c8090d03310c4004181912e060644d818183020c4233fc0b504c50ebe1d7867f884e053a33ec9230cfb28ac5504679974e19e64218679901e202233bc1c30cef06d417a437797660dde29283778aaa0dde0ae83768ceb203c33ac6530ceb2e9c339c56f0b3519c65d58671875e19c60bb8671912a19c640c8b9e8cdf239c337c8ef177d19b64258ba880bf1bcc02fc05f0cdb19445d842f1884e18b216fc2df05e30bc4336cbab0cdb214c5d340b3973e02ce06a80b381660452335cb110cd72dec241466192da19864bd82f28cbf263432fc9890b3519765d5865d82fe197616283068cb706ec32dc1c117790dfe1bf865b98320dea32cc8491129195e5d086578296195e5f8814c8c4f2e74313c62f0c4f30e4313465586ee2eca329c8190ca72e7c1fa464d87da0baa323c44117790de61bc8bb28c7f00f431fcbd1006900f65ce803d807a18fe02c802e82a7054c5d0463d8dfa2e7a303c6190c0f181c301463b92562eca147c28f174d18e610a8ba28c6f08545d146358f762e92191cbb306470c8c1bb463380fe18ce03e86338b962eca316c1491741188e5d386238f82188e42e88088c43042c5cf4345868a2ec230cca7d0c3329e417b428d851a2e9a309ca710f4118465d586119736183e3dd888e8a671d54299460d8f7a078e5d181e38972078a305c7b70c171ee45df460991421892303ca810c0f29ec17b45fb873615022fccba70bf30bc414545d583c62e8a2e8c5550a91172e5d285cb94ce172e3dd87a08b8f067c2e3c1a90aa917165d285c594ba17163c287a282832e8c0a0c1e3028305042e2c4a905e90a2e1458ba68b872e742e1cbd70b7f00c45ce45b18b623ef22dec5b11f7516ae2d590188b7716ac80d45b98b623efa2dbc5b11f8116ce2d5901c8b633edc2d8c33f1f7116ae80a85ab868e405a0f2c1e5174516765d2859d89ca1676275859d85ea16763d1859d868e13363c284cc83cb) (q (ReplayFast.packedGroup 6 0x4e4788483582723c32005cef9001520c677b800a86bf3bcc1af43599dde0d621a9ceed06a50d3e418834e86933ba41a7413982720d22418c1391dd51016762840490573b0c20244039d82100a414cebf0805100675e8400904b3aec20043ff9d6e0ffa1eac82507a90f3675983d4827304e41e6482582723ad240ece9b109d204674c884e901f3a5c429480d9d2a214a403ce9310a91fee74888548ff33a3c44747ad9d1a223a3cfc79f11210f1e7448890827304e41e3479f9d1604e609c8e6c8f3339c409cc1391ca91e5609c8e5881ef38b407b43c39c560f0a3c5ce2907850f0671383c08f1338941e043bf9c420efa1dec78907790eee70e83bc827304e41dd47899c3e04e609c8e028eff381c09cc1391bd11dd66f681398272374a38dcdd7027304e46df46db8272370a1fecda107f90fa66ce83e887af1b6c1eb43759b320f5a09cc13906e91b6e09c8d9a87a735f41e943d19af60f422decd7907a10f3e2de83ce86e335d41e7413986e204e22decd7706e30dc46ad413d86e2357a07ac13d01e90f261e480f486e30dc46a045bb9a8a0dc61b88d268b730dc4695436786ce1b6a2dbc8b70db510468498410876f319c1db45b398d20eda1b0c3610ff10d961b2885a86c70d8c38d436186c21fea1b2c36510b90d8e1b187748b6316c440745ab8b56217a2c0c5810efd16c62d888108b5716ac43045818b021e222d8c5b70b6516ae2d885ba8b0316042d545b7a01220722d8d00710c51606802878a8af715ec412457f8afe20a2276c4ed0f29101e20388648af716dc2bd457f8b7215fa276c5b109d9101e20385808b6f16dc7e645b98b723f2a2d8c5b11f91101e2038fc68b6f1eb42db45b98f3e16e22d8c7990b61101e20385bc8f5b3ea4415479f9f4e20c23cccfa50f31101e7d1886686933b9c1a444059082201a201c84b10691006426883a87ff21e443543d590fe1e7a1e6c869079b3ac443743c79d0e220a07bc0f710190f0e20388568783101442c43bf8806225a1dec40111690eee3d683bb9c360ffa1bacd9707a904e66b983cc819b04e4066437186e20f1a09cc13906e90dc61dd83c2827304e41b843bb87820eee67083bb877e0eee65283bc876f0eec1dbc3b718f90fce1f9889987ee2ec2187d091061f424c208418183020c3a2cec4df0b390dde29583768fef1d5c3fb42f18e4e0bc21d7c3af174119d640d867480bf017c5cf414182820e521c9c0bf0725108627484208d4b29945d2467182fe19c228bc5171755134619b84d08b87030c352408180fe0202018c0311739052611c814887730ee45d0410182022e821bfc37f17650be62e18034815f000c057404585f20112039c2fd00e5137600484dc83370cc40cd483f907e2ea244ac89517551e9e3d38ba48f471e8c5d247a58f4a2e92449c89917551c764498baa86170c2c38e4837906e2ea241cc839175100be0178b9c83d307a45d141e783ce2e8a0f0c1e11745200e4018ba6907b20f45d4480190022e9a405c80b174d20264048ba6900b20145d34907920e2eca484c00914ad0dce06b8372920b0cfc4b148db91b62ec20b4c30b02d1240e4828bb2920324245d948e191c22ec217fc007142504460888b9e81370bfc04d430986122eaa187c30f17550c1e1838baa861b0c345d547a98f522e92317c62f173918ae3158b9c829b05345d0410d821a2e7a087c10f173d045608a8b9e8de71bcc5cf46fb8df62e7a0a7c14f174105460a88ba086f70dec5d943c5866e0f121c0c3811765052e0a58ba08df31be45cf402d805a2e7233dc2ff0cf5237e46f8bb091b323645d848dd91ba2ec246bc8d717611f4e11287d38fa62e9a210c4210bb9195e5d086578862195a47fc39d0a81017602e88ff8c962e7a47ecb9f11fb035c47ec0b5022108f611e88fd94fe2efa47cc8ff176523ae4968aa091cf0354473c0e105d5239619b894c822703f4089c1130d0d23465d188d189720782251c347094712a4251c5790945230e1ce846c917314745d1436786ce32a245bc367194d1eb63d68e44916b1eb472348978f5a3922448ce9d1d45223e74e8ea491073a74750487f9d8e3b2a43ccec71d9921be7638ec88f3f1e7c76d486b8f3e3b72434c79f1db11e663cc8fb090cf1e647d747958f2a3f82432c7951fbd1e2e3c5900e90c71e2c80847898f12408a430c78920491dfe3bf902c90bf1dfc81747758eea417a42ec77520c11c6e38d906890b71c6c835477b8ef641fa42cc7ad1c95215e3d68e4c90ab3a7475348539d3a3aa2427ce9d1d5521367638ece90973b1c76848419d8e3b4a41dc79f1dbd20d63cf8ee090631e647d9482b8f323ed2414c7951fc520963ca8fe4903b1e2c80948118f12409a407c77f206120363d68e4e900f1e7c77147ff8ef64202013c0271b911fee3ba90628ff31c6c836401d803a378a3c6c7bb0f1b1ef42a047818f1a1e063c082f68a2b067428ac1a505e911de1ce847681f32e7c07cc0f90a2b037c08845138a26145628a82f48fef229c3fbca6114251fd602d87f580ba235a0f5cba303d72e7c0f5c11503d709cc0f547f380a22e723f8c0cf04c502f605e862087ef26341fbc3f7173d1a365d0868d80fe1a36334868c8fb7068c5ce47cd97461f360f087cd834a13123e3c34705ed1f165318bb28f8725a427747b5840614ea3d9c2050f67) (ReplayFast.packedGroup 6 0x178623985e18bc2168a23dc00f08f711ec2f3c7270bcf1c942f3cba50bcf1d442f3cb9d0bcf13fc2f3cba10bcf109c2f3c12d0bcf01ac2f3cb9d0bcf2e8c2f3c4b30bcf153c2f3c5ad0bcf179c37ec4e50dfb0e5c37ec3a90dfb124c37ec3290dfb1bf442f45e7825a179e21385e78b5a179e23685e788e2179e2c785e78e26179e21985e78e1e179e02085e780c2179e14785e68ebb11cc3aec0f10b451bf65d186fd97421bf605b86fd82421bf609286fd8c5a1bf638786fd80461bf65d386fd8cb614a22f2c4730bcb307423844ff974213fe21384ff8e4e13fe37e83ae886f177c21bc5e5051d003e5d1800f88f6003e392800f9742003e213800f8e4e003e487800f829e003e316800f80fe003e0078437974a10de3a88437973a10de03e8437976610de25c8437886e13fe27f875d872e1d763ae81e889ff2e8c27fc4b909ff109c27fc5ad09ff11b427fc71309ff1c3c27fcba709ff0aac27fc4df09ff06242a6443794ce10de3dd8437825a10de23d8437884e10de2d684378a7e10de23684378b4e10de21984378e2610de030843780b210de3878437975210de5d38437922610de27f84378cee10de2428437833610da007c725001f1c9c007cba1001f109c007c90f001f053c007c62d001f2e8c007c47b001f12e4007c00f10830e5c420cba510831d44420cb9d1083210448ac1e90eb921063a88841973a210639288418e4e21065d08841884e21061d48841872e21060a78841825a210603588418c5a21060128841842621065de8841808e2106299875d8b5a1d763ae85a680d701ac420c11910811d76012875d837a1d7633b875d823e1d763878ba6801f2e8c007c4b9001f11ec007c427001f16b4007c46d001f2e94007c713001f1d44007c70f001f2e74007cba9001f2e9c007c75d001f0aac007c21b001f084c007475d89be1d760c4854a836706cc3aec75d05e9071e29e8ba8837b01e40dec1b3037b0bd40dec1c7037b06f4263491394ba244e3c28506801f01e4007c025001f11c4007c00f122710fc489c441122706cc489cbbd1227071c17a40318f0a0bda007cba5001f1d44007c07d001f2ecc007c079001f01fc007c47b001f11b4007c471001f10fc007c5e3001f1104007c4c7001f1474007c047001f29dc007c507001f13fc007c785001f1214007c347001f0bd4007c00f006300c4489c19b122702a4489c0610d0524464e182f2921f2e94487c751121f2e74487c0c91741003e014800f801e2ef2486c11b05d51ace35982f292173d64485c8ed1ead224679b88919e6622464358890916f0e9445bc4bd0a8122d61558ba6912f01fc0a648919e9e22467a588919ece22467b1888f909e223e426888f9f3a223e7cd888f90de223e42e888f9ffa16c2155c2ab1745220e1ce80ac908b21145d4487f874a1b62155c67703d10a1647c828592060a1614282ab85560bca43cc0550dd101762d4885e80ab015402ec05d1739032e05b80cb81960baa42fc683108310cc23941d19746074602d81d1897a07820ccc19903a30744305440988123e5a41dcf431ec11fe67a18f5a8fef3c3c794413982723cba1eacf0f1e5d0d261ea8348879b0f341a4461b8c361fe23ccce6f0ff10f1e73783c687770eec72b43bd877a39723cacdeb1c091dfe6f58e0a8eeb37046ea43cf9b82376a1bac3cf06e90dc61b883748e371e6438dc7950db71dfc09cc139069f0d3c1eac3d50d531dd430dc71b0b831b6c1dec3bd0b831aa42e0c61b0b7717042ddc5bb07af0f3c1eb45b794621fda264c98309910f3e09e83ce86cf0d9c43f40cd8b6e033241ac5b710bd03d62db80f48f3f16dc43f47998b6e21023cac5b710751dfe2db8834827316dc09c434f8b6e0d3a1eac5b707a91dd62db879e8e3716dc3cc46db8b6e1e521dec5b707791aa62db877e8c3716dc3ba45c18b6e1c6a2ddc5b70db50f5e2db83d6879f16dc1e745b98b6e16e22c2c5b70b7504f62db813c889f16dc43c43c98b6e0f2219ccb270d510bee17d8338810f113c04343358b0a0cd21b6cb250c3508de2e0823681eb03d41b6487f81ea358243cc0f510fd0f261e4887890bf0f2442f45b98b7235722ddc5bb1ab903360668d5c90ff16e46b148798b76358a42fc0cd1ac504f6066813c8fff1ffc843485990b2421a1b0d04706c1215e82288568b6316c481d457b8af6217a437c57b1fe5215642a8ff286573db419548539eda214a435cf6b10a521a679d8f5290cf3ce47a948319e763d52005c00b1e3d20764188f1e880b2074202482b903a20aa408c811105521967348e7e90c7399c73f43d39cce3a0207bce1701ed007600e8dfa86db0db41e943cb87960f4a2dcc5b91a8503360668d428b7703342dd43b798f20eda430cc7b076d16ce63c85b290b731ec2d945ab8b5640e22c0c581206d15fe2bf885a90bf15fc7fa485d8afe3fba276c4ed1fd9216e2768ff0880f101c7f540cd819a34a207ac0cd01e916e606685b88fff41e43ff4859a0ee1ffa3bdd0750ef50d86828836090af413c1b04365a09a0d921b1d04b06c516c680085b08af73e842bd48559f3e15ea195cf830655214e7c0832a881f3dfc207484f9efa103a206cf7b081921367bc840c88173ddc205484b9eea102a204cf73081121064208f5c907720ec7a2484190763d0241ac8351e5520ee41a8f268273)))) (q (q (ReplayFast.packedGroup 6 0x246e3e8880a8207030c081c1030de5245618a849292230c4c1e2478185be17f23a2ce010e8b1e046ff448f8cca123e24787a2868b2ec41a2c39b06891cfe5e7873f83521cfa28fc7bd0a3f147c3a2c74503c1243e02a85d491e30c1420e48ed994223b602a8ca28d633d64358cf570d630cf4358c8ed0d631ac4478c6bb05e50cf67ac833d9eae0cf602e833d91d22efa0e2cdd1038b07146e7433b86760cf2076c69701db192437940e981da03a607482ea9173058c17a41b1874a13aa018c7a700630dac018405d9eb201764788f56801f1c94007c727001f2e84007c427001f003c02ec55300bb1d9402ec1b100bb097402ec0cf00b906c65d181b1974a06c60d381b0908b02e4422c0cf10bd16b611485ad843e20220d8c1b10b5b1c9c2d6c7250b5b2e842d6c4270b5b13fc2d6cbb30b5b1eec2d6ca650b5b0e142d6c07f0b5b0e7405644ff8d1a172a265c73d099708bc40142278cee0a2a0f9cb9d03e718a40f9cc3d0c5d06c600781b1974206c621381b18e4e06c60d881f38aa607ce5d181f3897207ce3b281f38dfe07ce21985a8836307cc0d8c7250363003c0d8cba10363109c0d8c723036331140d8c72703631c7c0d8c5ad0363132c0d8c553036321fc0d8cbb103632e8c0d8c1a7036309740d8c265036313fc0d8cba90363030c0d8c0c9036302fc0d8c3ab03630e740d8c7d303632e740d8cbb3036319240d8c8a10363086c0d8c6e90363237c0d8c1b1044f2e94113c74b044f089c422c83d108b2104422c8451173297445cc66f0e7513ae1d584eb873a13aa27fc86709ff02e412e44eb84362eca260cba509832974260c7850f49089e11384c18f0a21021d7c267075f07a41d7c08b098107ce0f983af97460ebe39283af8e4e0ebe5d083af884e0ebe43f83af97620ebe00783af8aa60ebe25c83af8eca0ebe30683af8dfe0ebe43383af89d60ebe21983af873a0ebe03f83af825a0ebe5d983af875e13fe27f88b9973a22e6324855d914218c2275cba109d7109c275c72709d70bc4275c14d09d702e4275c0cf0ab907ce39281f3801e07ce5d081f3884e07ce39381f3899607ce2a981f390fe07ce5d881f383e613ae27484eb89d622e65d288b9976622e634688b98eca22e643388b9875622e65d488b98b8a22e63d188b98efa22e642088b9921e086e5d8821b8c92086e45088d683e71c940f9c72703e72e840f9c42703e721fc0f9c00f03e7154c0f9c4cb03e72e8c0f9c4b903e71d940f9c86703e70eac0f9c39d03e72ecc0f9c8b903e7086c0f9c54903e706240f9c7cd03e701540f9c1f3121f2e74487c0c9121f1d7c12e41f3976607ce5d881f3914207ce0f988de91732e8445cc42711732e9445cca71111f1a341c2486788da219e2388867823610ca420ca2d108121961108266908328cc17b476597421d9605c8765829e1d9603082628c63030c318c0c90c4907ce32481f3976607ce45081f38e3e07ce5d281f394e207ce39d81f38cd207ce47c81f38f4607ce12381f3934e07ce0f98631833218c638a86318e7218c23aec23105ed1ce634c87648dfb033c39c460d87b61d72007c5cd001d179e55585e19466178644f82fe8133245c5df400f8dfa003e31a800f8aa6003e622800f9742003e392800f884e003e00780998dfa0266393809990fe02665d88099974a02665d180998f7a026625c809991fe02662a08099875602664208099973a026627f8099875202662a48099813217862d685e18bc2179e3bf85e7954e179a2f0cba10bc304b42f0c06b0bc32e8c2f0c4b90bc31ef42f0c0c30bc318b42f0c0250bc321942f0c5e10c1b1c4c306c70f0c1b2e9c306c65b0c1b1834433cbcf03d12196096886580d621962f1886588e621962c788658e26219621988658e1e21960308865808221965d388658cb60a32420cbb310831a5c420c64910832284420c6691083154c420c625108329c4420c8f910832d343bfc7ef0eff03243bfc1a30eff302413446fd801e1bf65d086fd8dfa1dfe3bf8841973a2106319884181920bc23bfcba50eff1bf43bfc7250eff003c3bfcba10eff109c3bfc7270eff0f2c3bfcbb30eff29943bfc3850eff01fc3bfc39d01591bf639286fd8e4e1bf65d086fd884e1bf600786fd8dfa1dfe5ce877f974a1dfe064877f8c5a1dfe03f877f80fa1dfe1c2877f94e22eca37ecba50dfb2e8437ec6130dfb2ecc37e46138cd2184a1ebc3d717391bf61ce86fd88fa1bf62f188b88db3269c304ca7116b517065d883d78c9218221e5c6690b950ef64e4891086cf16ec1b3c367077b16f41dec3e9077b37141dec3d7077b0f3c1decdef077b1dfc1dec3bf077b0f2c1dec3fd077b371c1decddd077b37d41dec027077b00741decde1077b37dc1dec0f7077b38441dec78b077b21941dec5c1077b38341dec789077b39941dece61077b0ef436cce7b0db339dc36cce730db320ac36cc80f0db3201c36cc7990db3207436cc8290db3209436cc3ff0db3219c36cc35f0db30d6436cc3530db33c6c36ccf170db33c4c36ccf350db33cc436ccf2d0db33d3c36ccf4b0db33d1c36cc8530db33da436ccf65111d11ee36c8bb0801f1c94007cba1001f109c007c727001f16b4007cba3001f003c23dc54f08f712cc23dc47b0dfb2e9437ec7510dfb2e7437ec4ff0bcf17842f3c7130bcf1c3c2f3c717174d) (ReplayFast.packedGroup 6 0x13a447f489d913a0bca476c2df11db0b5c44a489189722e8a30cca650c332e3430cc61911232a8c4a44835886a11ca076c0ed173d1d164ee874593be224238dc9df0e3727743a2436793160d9e4ef836791da0d9e4ee83668aff277c2bf440793be101a36dc8ed0db7262c38d46a993161aa647686da869f262c1a7c8ed069d16ee4c585bb91da1aa207bc98b01ef23b42dd401d803a03da066c8ed019916e647688348b0b23b42dc43fd91da161209ec8ed02790f2647683c8879f262c1e7437591da0dd207ac0f507f91e7e476879e8273262c09cc8ed0271186e4c5861b91da186a2bdc9df0af51dd64c587748b6327742d845ab93ba16aa2c0c9dd0b0121564ef885490bb277c42e44ed93be13b21a4c8ed0693262c1a44a0b93163712504c98b1b8d009e0138de08f8b108c3e2c7c50851281e25c8ba2885310a4503c427169d28161028a05855e0bca501c3fb113128060d18ba293ff1aac39e41ab8eb206ae0d58b9c93fb01545d148b9831222e24fdc013177927de5d389f78ae627de0b3829093eb0b144fac0bf029d249e4918927924e15024f9c39d13c927c63c189f18ef22efa4f7c07d13df10c4316499d80fe2676334899d933a18b24f6c95d17390e9e28083a78952152204dc5a705e9013e1d3804f809e026a3fcc89d11c9102e425840b88161fe630a87f893cb12e42a049e196322d4a3e9c7d317510076013801d9bce007207ac8ed01eb35c407a46159ede185630a8f7093bf3f0c4efc3f31f89277681a89dd893e40ca013c0271317262c4eecb9d13bb2e8c4eecdbd13bb06ac6dd498b974a262e6de898b8eb236ea476c8ed17451f5e6e887d78ed2373a18cc3190faf262c5d8470397521c0e38187d693b701fc31649d987ea230a4ebc1e913af2f7c1ca409581ba025606c809591ce025605d80949397088c4e549d5986e1be24e9c05b13a70fc408b49d19a4627460748d248d4b1a944e8c21517450c7e784831f863e3c2a4e6c245139903ae07380eb81d60baa012c62d004b00940a749cf8d4a273e10a8ba2939b155c4e6c249139b09044e6c777139b099c4e6cba9139b2c444ca49cb81aa0a3a4e4c843113524563108915822a2456077891580960baa25ac1a5096b12d448a444f819209721e4c3c9089f008422749c780820a3a100c62b0403080431246a58d4a271a1ccc3991393108c23649c7974a271e53a89c794e2271e5d989c79746271e25c89c7873a15024e1c3f31185270621384c8937f00445de48c38846230a4dec4b713770e942a049b98a8a26e660f8548930f261c4dcc981137316644dbc4b7176126d66ac89b58e06355a106c839041b083441e420b841626d6107853a93671aac37449a193422ea24d8cb9f136303e44d8c3e10b352686266883c933f24dc4044865833a2192171ca6b05c70b8c4cfc74b127926762188bb2885f106c217c42f11cd266e13e85d4834306844ccc22104c112ce1fc86f4895712cc2554997841612324cac56f132b08840cb486f8ad6166a2fdc4b70bf51d1679b87459e9e1d167b38745909e1d1642987459f3a1d16437874591221d162d887459e261d167fe874586a61d1642e874587fe1d167cd87458f5a1d1642687459ce61d167b187459cb61d167a58745877e1d1679887459c121d1679287459e461d16464874493273e544c9c3ab1f252646792899198363c8a4c7cf09131f0c9c785492b973e24ae05a892b84ce24ae0258110889b0ffc226ce09089b1eb4226c92b1ce511267f384499fd21126226844988920baa071cd2301c7038c69246159eb218566108f568b6716cc30ac615076d26360d1825c92bb2ecc4aec66912b9262e784898b91523c2a459ca3106bb229c17f432f97660cbe5ce832f91660cba1a8cf5906a33d5c1a8c35d06a30d445de44ab89560bd24b6cb9f12db016c4b6498580fe26164ad862c8d971fac5a743738d960dca30bc5b30c2f185c1db4977928a18b24bac15312eb18b44bac06112cd25ce0a9897397c6053a3d0c7a10c5925b61fc862092cf10644b3c42d05d5259658b8ba892c7248c4ac435b9eb20d6e1ad8f5692c3239c088495f9a46257e3658d2492bb2ecc4aec9211269256e4d8895b974225662118bb28cff088c33f4957928a255e03e89578ea22e724aac33f05e50e8e53883a394ea0e8e5d983a3874614722dbc0070b6d254e5d58953973e254e5d18953842a06124a8c4bd0bf5253e0d18742929b2e7c4a6c05b129b0f7c31040578742015e02b809a929701dc4a5c07b177925265888b56928f2e7c4a3c3df0c75251603f8384928703941754941899a25063e7883c927f0e745d9493d94b624f653582f692772b1c40446d18da224ee39882ea926f1dc449b4939888e05a21abcf5906af0d5c7ab431397660c4e4988313862624e660b83788faf1f5c41f443d9ba210f60e58dce88733f9c21ccfe9087310e421ec43d05d524de3b482f6926b228447c4933973e24ce1f8863a86272ecc189c37b06271954189c313126102561bc80958caa02560158095812a2ef2112c2250a7524c606e893181b224c61a688e68a0740fc281c513207913ee28184fb89f60bd2497cb9f125f0444497cbdb022924ae1df8e5a86333c2418cc3191e15247e58b891f94b22d5a3e4c7c910811ef63de8ba4923b0eac10d491b974e246e355891b85e6)) (q (ReplayFast.packedGroup 6 0xc74009c01303650aee1d282bb85761d3615e874d97461d36280874d89f2145215dcba3034f068c0d3c1a70577184c5ce421f8e4a087e5d0821f8e4e087e1d2821f88da087e20f821f88de087e21a821f8876087e175821f9722087e538821f8ee6087e622821f8d5a087e540821f954e087e551821f954a087e2ad821f8576087e16c821f8e9a087e5d4821f843e208e58b82f68e9b10d43a6c43b0e9b0bac3a6c0030e9b1ab43a6c3a50e9b0af43a6cba30e9b14043a6c4f90e9b14543a6c31b0e9b2e9c3a6cac90e9b0bcc3a6cb1917510aee00182bb94e20aee5c882bb85761d3615e874d97461d36280874d89f21d3628a874d97521d36541874d85e61d36564874d974e0c6e1118260857729c415dcb9105770aec18dc25d06370b1418dc3ad06372ea418dca830637208c18dca850637088c13042bd8f7a0af62a182bd897a2e8a15dc2bb057b2e7415ec7590c250aee0d18ba284531c94114c72704532ec4114c22905770e942364229976208a61d28229974208a63928229873208a65d982298e4e08a66228229976208a654082298ab608a6553822984520aee15d82bd857a0c6e5ce831b97420c6e20f831b97220c6e538831b8ee60c6e5d8831b81920c6e540831b954e0c6e551831b954a0c6e2ad831b86361d3617b874d962e2ea218dca7106372e4418dc46f06371a0c18dc31b0e9b2e9c3a6cac70e9b098c3a6c7d30e9b2ea43a6ca830e9b210c4ff431b8446098a15ecb9d057b032415ec7bb057b29c415ecb91057b0b1415ec3ad057b2ea415ec517057b2e9c15ec3a5057b11b415ec773057b107c15ec827057b1e9c15ec1af057b11bc15ec683057b088c13042bb87320aee5d982bb8cd20aee39282bb8e4e0aee5d882bb95020aee53882bb85760af63ac82bd8e4a0af639382bd988a0af63dd82bd97420af65c882bd874a0af623682bd8ee60af615e831b858a0c6e1d6831b97520c6e41387a4857b2e8415ec725057b1c9c15ec567057b1ab423742bb8f760e1210fc21f057708ac3d342298e4a08a63938229988a08a65d88229873208a65d98229974208a65408229975208a615d8229857a08a63dd8229954e08a655282298ab608a65388229976208a65c882298efa08a6541822986d608a63d28229950e08a653082298e9a08a6114831b80fe0c6e5ce831b950a0c6e5d1831b81920c6e029831b84c20c6e016831b84460c6e18d8a898d062a261d2846e950f19a4543c74b0f552a165d38a8590862a16355880a9507269c4f04a8194e22a065d08a8197222a062148a81874a11b253fc68d0f4929f605d82ea94f71aac4014a7984ca29e65fa826087332ec41ccc72507332e841ccc727073129de5d48a77962220f2351c6a31741071e16281c68c1f2e643074a0394061662539c3f50b3129b602082ea94d30e94534c3f108d929365d28a4d949a1e8a530c2cd14c3087c17b42a790120a9e153880a8327235c0c9c19311c129765cf8a5d91ce29761ef810c8897112c52ec983173d29661d5846c9477097451dc559147714dc51dc2671477135c51dca3b10bd295e5c0894894ab01fc52ac07d14ab0e1452ac7571739037e2cc80df81be16821aac0dd06ab03841aac0d506ab03641aacbb306ab259c1aac35514ab01f452ac32311cd294e2ad8a53954e1682528c53114a3046c0cb4a0b8ade282e1118a0b8442282e5288a0b85d6282e068853093eb2e844fac17513e921865088548894b0bd4252c4a510c315ac2d0485b8b56410a00bcb9d002f218400bc01710b5035e69180d781ae34921f4c3e9141521be252886e928325045d449c5938a2412510cba114430b14510c17f14411ec63d88b9e895f12bc529c5570b4129461108a518ade29464ca8a51823614c2193c3271739279670089e58f0e37fa2bdcf9d0af715ec4f2c85d14a123264648f249283250417b498f94ca263e53a898f9746263e4c789e4919323247914a11974e284627c8a528827104c508c43508e1044e5d9811382262842227c1a3089d294e2aa8a538cee294e1108290931f29c44c7c39d17651bee62186fa8633263c18cc319173915fe2bd857f8afe29467fe85b0949f15c439e415f91a2057e0af84c4949b1d54526c751149b1fcc0f040bd80a202f2525cac716151d0e2e3874287ef0fdc525c97f0b351f6e5d187db80aa1f6e32487db8fb623420fec6f303fb07f43444a499c0229266ff8a498f0e2ea24f2c21513c91a1e3438a4986f629261c08a4980fe29263128a4991522e72523c04b0521291603e815094874124521c56910ad231679288c5918a3c8a520cba714831f0440546f587de1bd251fc21506211cc635b8730947b01fc1c24a3b80c2053a51cc6ed147310a451cc0b91473156c12e4a1b8d32286a51ac3db144f10ec2374a25975228963e0847894471b0c5d3456d87b615b62b6859a9443108c0564a1f8d0611ba50ec23b051d121e243868c94371aac3444a19884618b250bc55b142f154c5a74a158fa60982398c6c70e631cc40744a138866284e3418a11882611c24f4c9e908d927de42189f7974e15ba4e6c4e7139b12bc2a04521974e148624f852189c2148629089cd85ea27362d089cd93ee27364e6847e941f2e9c507c221141f099c507c071052128362a18a0d8a822836273855493bf226c4efc2df0621277624f85409317) (q (ReplayFast.packedGroup 6 0x311401fc03f0f2f1e5c3d9cb1917511e5e5d087978f2e1ece3e987b397221ece3d987b596a61ed6157853a8f672e442f9479797221e5e3cb87b38be61ece5c887b396ae1ece24187b395521ece5d187b3835629e23cbc2ad0f2f17cc3cbcb4f0f2f2aa43cbcaa70f2f2e8c3cbc1ab14f117ce3ce85f38d4a0eb201fc013007f1c9401fcc45007f1c9c01fc5f3007f1d4401fc749007f2e7401fc03f0f2f1e5c3d9cb1917511e5e553879785be1e5e002879793121e5e5d0879797221e5e5ab879796aa1e5e154879794b61e5e49e879792b61e5e5d9879790821e5e2fb879791861e5e03e879796161e5e2c78797816e1e5e0a88797958e271a01fc751007f2e7401fcaa7007f001401fcba1007f2e4401fc797007f2d5401fc2a9007f256c01fcbb3007f17dc01fc07d007f00fc3d9c06102a11e5e58c8ba88be71c942f9c7270be71ecc2f9cba90be72e442f9c7970be72e842f9cb190be70aa42f9cbb30be7230c2f9c5f30b291e5e3e9879797521e5e58c879796ae1e5e5aa87978f2e1ed615788368f6700143d9cb910f671c943d9cba10f671c9c3d9caa90f672ea43d9c8430f672c643d9cba70f670aa43d9cbb30f6717cc3d9c2230bed189e211862794ca189e53a86279186189e1ce86278a36189e28e86278d06189e50886278152189e25884928bef10cc46145f3974217ce5d1855d835629e21deca43077b264c1decf9b0af50cbe5d0832f88461a8a0e3c1c717510aa653882a9934e2d4a127c0c9049f2e74127c6690ab9082e27089f283e301fc3d141c7988a071e5c881c79622071e42481c7838e07c65ab81f194ca07c653a81f194e207c65d981f1974607c64c781f1875a07c63de89f2838f004c0e3c725038f31140e3c727038f1c7c0e3c723038f2aa40e3caa5038f2a8c0e3caa7038f071c0f8c32f03e32e440f8cba103e32c440f8c38703e31ef40f8c98903e3093c0f8c2a903e3082c0f8c2f303e30ef40f8c29f03e322442f941cd9742073632481cd91aa073632281cd91a607365ce81cd977e073606481cd839a07c60f885f78e0a17de52289028be72e442f9cba10be72c442f9c7730be72e8c2f9c4710be717942f9c3ab0be70e742f9cbb30be717cc2fbc0550bef19242fbcb9d0bef068c0f045f3974617ce42485f3931217ce5d085f391b217ce46f85f3945a17ce45085f3899a17ce5ce85f394ee17ce0d185f38fa629e2105cba304171ef4105c84904170834105c7b30417082c2f9c78f0be71e442f9c8910be71f6c2f9c4cf0be71ba42f9c94f0c4d133e0ff87b4849f2e44127cb11049f1dcc127c387049f1ef4127c849049f2624127c4cf049f146c127c471049f1794127cbb3049f0eac127ca83049f093c2f9c20d0be713342f9ca2d0be72af42f9c7db0be72de42f9c2d311b1093e267824f9722093e588824f8ee6093e424824f88e2093e1d5824f8bca093e3de824f9312093e179824f957e093e5bc824f986a093e12785f38f0617ce26685f38e2a17ce51685f38fb62362127cb91049f2c44127c773049f212412744cf9722133e58884cf8ee6133a127ca77049f20e4127c7d3049d133e2f984cf8bee133e3dd84cf8f7a133e44884cf899e1f3e22a85a4849f1eec127c7b7049f1ef4127c989049f0abc127c2f3049f2afc127cb79049f1f3c127cbb3049f133c127c3ab049f0e94127c823049f07c4127c24f11e723cc4e7c715139f2efc4e7c64511bd208e5d188238e76208e5ce8823834629e2267c4cf08d91f3e1ce87cf9186133e2a18596865f1c94197c727065f3114197c013065f071c197cba1065f1eec197ca71065f2ecc197c39d065f29d4197cba3065f1474197c47d0bed071e42481c79722071e1d681c7939e071e5c881c79742071e55381c7838e0cbe424832f875a0cbe552832f95520cbe588832f93120cbe1c3832f97460cbe227832f973a0cbe324832f865e133e0d584cf84ba133e53c84cf8916133e06184cf8fa6133e10a84cf8dd2133e0c084cf899e1f3e502853a865f2a9c197caa9065f2e84197c44f065f2e74197cb11065f1dcc197caa3065f2624197c7a7065f1334197ca2d065f21fc197c4eb065d1d36092813680272ec4009c01307dd13ce3de84f392a22e8a206c4cd081b20e4206c83f081b2c5c206c7cf05ed0e6641387a6866b04840a8432f97420cbe51e832f875a0cbe16280ac857713e43e64229881e08a62bd82299f36087e426821f881a087e30a8f5e80272ec4009c72500272e84009cc4500271c9c009cb9100270e64009cbb3002729c4009ca81002708a4009c3a5002711bc009c46d00271dcc009c41f0027087c009c2bb0027004c18ec435063b10ec18ec2eb063b1ab418ecaa7063b156c18ec31b063b2e9c18ecba9063b145c18ec2c50acd004e21a80138876004e17580138006004e5d080138d5a004e2218013887e004e2208013874a004e5538013954a004e2ad801394e2004e62280138e4e004e5c880138f7a004e4388013857a004e27c80138636004e5d3801380260c765d4831d95060c7658b831d809e0c76179831d8d560c763d1831d92de0c76482831d90060c761708a60809f2e9c027ca83009f20bc4ff403382b200ce2788033865e00ce19a84f280272e8c009c4bd002701fc009c66900272e74009c0530027013c009c033002700d4009c1e70027) (ReplayFast.packedGroup 6 0xabe30282af8a46158a144c543051311c4144c50b051314243234205931208165d08205954e08163a482058d9608163ee82058fd208162418205949a081621482058dd2081643f82059752081641f8205962e08161028289890a0a26420828996160a26562828985aa0a2617982898512236a0c0c725030306840c0c03f0303004c0c0cba1030331140c0c72703032e440c0c3ad03030b140c0c2af03030eac0c0c39703030e740c0c3a503030ea40c0cbb30303281c0c0cba3030306ac0c0c215030323440c0c18109a307a4268c01109a30b74268c2db09a32ef4268c5f709a313443aacaa70eab1d443aac4290eab2e743aac0c9004917de5d085f78ab617de2ca85f7885217de41a85f7908a0092268c2c509a32624268c44f09a317dc268cb9d09a3030c268c72b09a3228426842af97220aba2fbc1ab04b90abe5d082af875a0abe16282af940e0abe4c982af81720abe15785f7954e17de3a885f78eaa17de31c85f7885217de5ce85f7974617de0c085f783d217de46885f788e217de05685f7829e17de01285f780f217de03485f7812217de02385f7887e2ef2157cba1055f264c157c0b9055f28d4157cba3055f06ac157c25d055f28e4157c59508d9068601f81a1838e068600981a18e4a06865d081a1988a068639381a190e2068615781a18bee068655481a1954a068655381a195de06860d089c79326271e5d489c79086271e5d389c78446271e2ae8ba2932728d44c9c6ed132711b44c9c471132710d421941a1931206865d081a1988a06861d581a1873a06861d281a19766068648e81a18e5606865ce81a1835e068639381a18342264e5d3899390862ea20d0c39d03432ecc0d0c98903430e940d0c91d034306845ce49038ade240e16f89038b4a240e22a890387ca240e50589038f0223ce291849283432e840d0ca790343088c0d0c1a111e715bc479c2df11e72e8c479c4b911e7220c479c5a511e71154479c3e511e7282c479c43311e71364479c78111e70404479c52311e714ac479c7cd11ab008c249472b81861cae05f872b81921cae5ce872b8c921cae61d872b91421cae374872b891a1cae46f872b840e1caa402cba7100b1aac40248d38ee6234e22888d38eee18021d9cba107672e741d9c3b311a701d4469c07911a7131c469c65b11a7011c0f243b38766054241bc8db106f316446c45f7974217de5c885f796ae17de21485f78eee17de2fb883797ea20de5d48837908620de41388378f4a20de03f883782a220de5d1883785be20da1d9cb9d07670ecc469c02d11a700bc469c04d11a700a45de48838ade220e3008883832e220e21a88838aae220e2d28883863610ca41bcba7106f15bc41bc4b9106f180c41bc601106f284441bc435106f155c41bc5a5106f10cc3d5c061138d17de5c885f7974217de21485f7975217de41385f78bee1eae5ce87ab98761e922fbc32f0bef29fc5d943998e960e663ab839990820e6652582f6855f2e44157c2af07332d5c18ecba9063b209c3d342af863a0abe5d182af97420abe55482af954e0abe5d482af94f20abe0d382af97660abe1cc82ae863b0c745d4457d8f66220a17fca3305ff2a8c17fc2ff0afb227c2bec8a70afb2ecc2bec32f17390c765c8831d863a15f62ad857d848a15f611d857d969e15f65ab857d904e15f64c287aa863b210c18ecba7063b088c18ecba3063b0b7c18ec989063b2e8418ecb91063b17dc18ecbb3063b069c18ec31d0afb21fc2bec4b90afb15bc2bec5a50afb0f942beca0b0afb1a0c2bec4710afb18042bec7810afb0eac2bec5230afb1ddc2bec52b0afb124c2becb570afb228c2becaef0afb1f6c46b431d8ee60c7620f831d88520c76376831d8eee0c7618e857d8afa18023dacb9d0f6b192412745f7974217de2fb839997420e662118399886a146a157c399104500fe622803f8e4e00fe392803f972200fe002803f807e0abe5d182af855e1ed643887b58f6a20de15488239742208e5d988238846208e16f88239186208e1ce88238a36208e1c688238882208e21f88238d5a208e411883794ca20de53a88378a3a20de28088378a1620de27c88378bd620de28a8837815220de03b883780f620de4a5883781d620de4218ba881d72e9c075c65b01d70a44075c28b01d7088c075c0eb106f02ac31340a982a202a632a80a9975202a60548837908620de175883780c220de020828e90472e84411c6ad10472ecc411c39d1047108c411c2df10472e44411cb571047120c411c7b310472aa4411caa310470544411cba9104700c4411c84310470d1c411cba710471f3c411c655104702a4411c2eb10470c74411c06110470104411c1a510470674411c29310471554411c1d31047075c2a647cf89c21f3e27387cf8a2a1f3e17a87cf844229e23dacb1917511ece03f8384855f3114157cba3055f1c94157c727055f2e44157c7b3055f0aa4157cbb3055f0abc3daca650f6b29d43dacb910f6b1a943dac3ad0f6b1ef44f942af97520abe5c882af85520abe5d982af800a0abe5d082af96ae0abe5a982af89060abe55482af95460abe15787b58a761ed641c87b58fa61ed626687b5868e1ed653c87b58a2a1ed65d087b588461ed65c887b58bee1ed63b287b5858a1ed61d687b58f7a1ed63dd820a8f672c645d4479797661e5e33486f0807f))))) (q (q (q (ReplayFast.packedGroup 6 0x29e21a1c4bd06872a041a1c34303c1097e393825f8e4a097e622825f8026097e0e3825f807e097e0d0825f8262097e027825f9746097e391825f8e3e097e323825f839a097e5d0825f9766097e2b1825f8f7a097e5c8825f9312097e554825f954a097e553825f839e097e365825f8636097e110825f8fb6097e095825f874a097e4eb825f8d82097e135825f84ea097e20f825f91a6287a095caa902571ef4095c891025715bc095caef0257264c095c5a5025707a4095c3ab025710cc095c455025709ac095c8d702572944095c5fd0257228c479411f9752047e5d0811f8976047e516811f83c2047e0f4811f899a047e026811f83e2047e41f811f82a2047e08f812b82560a22117c669045f2284117c7a3045f1714117c4cd045f1df4117c841045f2304117c87f11b5073e5d181cf9312073e38f81cf8ebe073e0d281cf833a073e5ce81cf8aaa073e32481cf8cd2073e45081cf8f46073e10081cf8c56073e17981cf8462073e0e7822f8e2a08be117825f90821a6a117c7bb045f236c117c3a5057907365d081cd9766073602781cd8f6e07364c481cd972207365d381cd8d16073651981cd945a073638181cd8996073655281cd8d56073639e81cd9006073611781cd85ee073638881cd9752073624781cd8f46073658b81cd8fa207363b981cd96a6073641c81cd85e6073647b81cd91ea073647d81cd8e2a073648481cd920a073622181cd84be07362f281cd839a237a265c70309972e9c265cb4f09971cac265c9af09972104265c6ab09951c0e5d3870397421c0e2b1870395be1c0e5648703969e1c0e21487038e561c0e4d7870390821c0e355870385e61c0e3ea870390161c0e115870383e21c0e0a887028d172e9c345cba10d172ecc345c04f0d171ef4345c9890d172e44345c68b0eab2d3c3aac4290eab2c2c3aac9af0eab21fc3aac7db0eab2b243aacac70eab1aac3aac72b0eab0bcc3aac0030eab264c3aac3ab0eab235c3aac89f0eab23ec3aac2f70eab1e8c3aac7d50eab08ac405468b809e1a2e5d9868b8d161d565d387558f761d563de875597461d564c4875597421d5655287558d561d56571875591221d5639e87558fa61d5636587558ebe1d560d28755973a1d562aa8755892e1d5648e85428d172e84345cba30d172624345472b96ae1cae58b8ba88d170674345c13b0d1704cc345cba70d171ef4345cb910d172244345c1e90d17022c345c1cb0d171b2c345cb4f0d1726bc345c6ab0d171a2c395cae910051a2e365868b8d162ea2365caa90d972a9c53c468b974e1a2e5a7868b96161a2e4d7868b9592246a323c7250c8f1c9c323cc450c8f004c323c1a10c8f04c4323c04f0c8f1eec323c7bd0c8f2e8c323cba10c8f230c323c39d0c8f2ea4323c5ad0c8f15f4323c5f70c8f1d9c323c6470d172e9c345c5970d171654345c9930d1707a4345c22d0d17072c345ca790d172a9c345c7c10d172904345c6d30fdd191e33b864783d2165a2fbc1330bef12c4506457d89f215f22d6c1a50b5b06742d6c5550b5b1d9c2bec4e10a39013e5d1804f9742013e5c8804f875a013e162804f842a013e26d804f9752013e027857d97660bfe211857c809f2e9c027cba1009f0eb4027c2c5009f0bfc027c1a7009f158c027c567009f2d3c027cb57009f1e9c027c9af009f1334027cac7009d158e06487b48303093c5d94131834204c601f81318e4a04c60e38131802604c63938131988a04c60c08130877b3cf41dec9910fed0ece7b283b3881e0ece10f83bc85130704144c65b05130e5c1444329887e0ca65d18329973a0ca61d98329809a0ca619a832981761a0a16ac44105ab0bbc30042af85ca1bc2102cba3040b2e74102c329076504c65d18131835604c63c781318f3604c63dd81318f7a04c64c48131974204c65c88131912204c60f4813183c204c63ed8131840a04c6157813185aa04c63e981318262158e554856395de158e2b38563889e158e05c8563973a158e0d88992826304c441f42d594f20b5613382d58ab60b562ac82d58b2a0b5605c82d588520b5641a885e82632e84098cb4f026310a4098c87f02631a2c098c99302630eac098c39d02632ecc098c9af02631cac098c14f026304c451d42af83560abe5d082af97220abe5fa82af97520abe16a82af8eee0abe58b82af855e158e21485639552158e55285639546158e13085638fa6158e045856389d6158e135888289d72e9c275c93715090abe5d082af97520abe58b82af97ea0abe0d582af93120abe43f82af855e13ae5ce84eb8e9613ae3ab84eb908213ae17b84eb89d6158e4c9856388da158e2ca856384c2158e18d85638fa6158e5d384d1926e24ea157c04d055d0b5623f82d5942a20f2157cba1055f2ea4157cbf5055f2624157c777055f2c5c157c2af05ab15c416ac58b05ab15bc16ac2d509a30984268cba709a32a94268caa309a31f4c268c93710090abe5d082af97ea0abe00882af855e13462ac84d18b2a134623684d1906a134623984d1872e134642f84d18882134619a84d18a1613460488602866b2e8419acbbd066b131c19a42af97420abe5fa82af80220abe13082af8b4a0abe3e982af81160abe157883e85ab15c416ac56f05ab2c2c16ac5ad10810abe5d082af8b1e0abe38982af82a20abe03a82af80460abe14482af88aa) (ReplayFast.packedGroup 6 0xc8618c83218e9e2eca184c84111ad0036234800d8642003621a800d801a0c265d583098aca0c2616b8308801b0c84006cba5001b1594006c459001b1484006c7bb001917d6030843288b32ea422cc59108b30c8422cc46708b32e9422cc4590beb29942faca7504391166233845988d211661908459886a116629084598ab611662c8845987ea11665cf8459974a11662fa84598be611622fac5d30beb175c2fac21d0beb1efc2fac7bb060d08762a0821d8f1a087222cc4590beb2d3c2fac9490beb27ac2fac56f0beb18042fac2d70beb23b42fac813175517ce2ad85f38b9217863bb8b56886b10d42f0cb9f07e910d62ad8435886a2ea22b2c7bd043b08745d54435974e10d61908435886a159640985659756159610e85658cba2e8221acba7086b2e9421ac521086b171421ac565086b26b421ac435176517165d585c58e4a165a2b2c5210acb0c842b2c4690acb119c2b2c21d0acb16442b2c5650b8b29942e2c7bb0b8b2d3c2e2c5d7036d165e5d58597908622522b2c5410acb174c2b2c49f169d1486190852188d214865ca85219756148610e85218aca0c1a190c46906430c84290cb950a432eac290c5210b2f159418342c18582165e466859785ee165e56a89048acb0b145d04521842a2e8a265c1d90229118e5d584638e4a118e40f841c86430fd4190cb9f06430c84231c46309972eac265c72509971c7416f44998e4a1bca231c4631749123e409889a88c7154c231c32108c7156c231c4d708c72ecc231c2d708c72e9c231cba9086b154c21ac3f5086b2e7c21ac3ef086b2ec421ac55b086b0fcc21ac469086b118c21acba1086b1a9421ac2c5086b11fc21acb4f086b1a8c21acb19086b27ac21ac9ab086b2e7421ac6ab086b192421ac689086b2e8c21ac8130e650c862348321864210d621a848f858a2e8221ac311086b08545d1432187ea0c865cf83218ab60c862c4832187b60c86055832188d20c8622c832197560c86392832197460c8620e83218e3a0c864098321974e0c862a983218aae0c8619084358c0210d626c84358eee10d633b8435826210d65aa8435852210d60258435935a10d61228435847610d61758435974210d65d98435825a25ca190cbab064321245d4406d85be1802006cba3001b156c006c553001b135c006cbb3001b1624006c595001b155c006c591001b11a4006c463001b119c006cba7001b27cc006c321001b150c006c20b001b0954006c19d001b0904006c24b001b13ec006c515001b19dc006c7cd001b1484006c505001b0a34006c00d00db2e84036c62d00db01b44a5432186422e8a1a1c6fb0de50ca65d98329935a2572190c55b0643154c190c55706430aac190c20b04bf135c5d942278b42089e13a8260840b2e7c102c6f3040b1944102cba3040b12e4102c1a3040b071c0f041cf89de2d3a0e6c94f1745071e3de81c7842a10720ddce5103771f4c72941ab834a06ae2b281ab8642124a077c62101df03bc08a41a18a2a07a2098c227174d047e153811f8932202a075ca7101d7269c5a740a9875602a64f3846c807f10fc01fc441007f2e8c01fcb9d007f1cfc01fc1e1007f07a401fc2ab007f004401fc04d007f06ec01fc205007f0cd43414013802600fe4c4803f8e4a00fe5d0803f988a00fe393803f972200fe01f80a994ca02a653a80a994b602a653880a9976602a621180a98a3602a646180a9873a02a622080a9886a02a621d80a9887e02a635680a9823e02a63ce80a9826202a65d180a9835602a635280a98a3a02a61d680a98a1602a62f580a98bea02a605480eb80fa03ae03b80eb80f603ae4a580eb973a03ae1cc80ea82632e84098cb91026317cc098c1310343210c5d44131972204c62f9813185be04c65538131955204c65d18131974e04c65388131976604c6211813194ca04c628d81318d5a04c61ce813194ea04c60d581318a3a04c618d81318bd6189a08fc725023f00fc08fca71023f2ecc08fc39d023f1c9c08fca75023f311408fcba3023f013c08fcba1023f29c408fcbb3023f108c08fca65023f146c08fc39d023f29d408fc51d023f17d408fc5eb023f2e4408fc6a5023f1ab408fc43b023f10d408fc8c3023f0eb408fc823023f02a408fc07f023f1ea408fc8271751013e448878c807f00fc027c1c7009f004c027c725009f3114027c727009f1c7c027c723009f2e44027c1a1009f04c4027c04f023f191c08fcbb3023f073408fc25f023f2d3c08fc9af023f073c08fc5e1023f013c08fc7bd023f2e8c08fcb91023f262408fc891023f078408fc651023f1eec08fc343023f2d3c08fc9af023f2e8408fc429023f2d5c08fc563023f2ea408fcb17023f0ca408fc48f023f1e8c08fc669023f23dc08fc8fb023f2e7408fc8d7023f1f2408f448f9312123e266848f905e123e516848f8fde123e585848f8d26123e56282f28653013c194cba306532ea4194cb9106532d5c194c7bd06532624194c891065307a4194c1c1065306ec194c1e106531944194c77706532e84194c4290653158c194c48f065311b4194c835065311cc194c39706530ea4194c441065315bc194c5a506531564194c3290997217c265c66909972284265c22f09971ce4265c3350c49123e2cb848f9742123e5d1848f8ac6123e3de848f83d2123e0da848f9106123e2ca848f84d6)) (q (ReplayFast.packedGroup 6 0xc1c056c215174500063f58001821a00060568001976600063b6800184a200062ad80018fca00063f18001954e000655880018b82000617f8001974200063d980018e4a000662580018e4200063948001973e000605f80018c8e000631680018832000621680018e3600065d280018f4e00065d180018972000606f8001809200062d080018f7e000602b800192ce00062b88001875a00065d48001823200060908001947e000610a800189b6000636e800185b600063118001835a00065de8001800227c217fc2ff174117065d285c1821a17062b285c1860e170643885c18572170608685c18aca170618385c1912217065d185c1976617063dd85c19112170644385c18b4217065d485c18ad617062e08711834a1c460ce87118a2a1c462aa871189c21522128cba104a32a9c128c7e304a31f94128c55b04a30934128c2c504a32ea4128cbab04a32e94128cab104a30944388c8710e23221c388c8910e23170415ccba905730ae4388cb17134109465d08251858a09465d5825184a21c4612687118eda1c46056871197661c460868711954e1c463f587118fc61c463f287118ab61c463d987118f4e1c4638887b58f6a1f265cf87c993b21f2662587c98f920eb23dacab10f6b2eac3dacba90f6b2e843dac10d0f6b1c943dac4890f6b230c3dac5a10f6b17043dac4230f6b27dc3dacb2d0f6b05443dac7130a751db6056876d954e1db63f2876d8ab61db65a0876d8d4a1db65d5876d97661db63b687b58f6a1f561d687c98f7e1f2625c8ba28f7f16843dfc9f717511ed624f87b58aca1ed644888fe8edb29945d246239752188e31182d683272ec40c9c1930edb23843b6c8bd13e11b7616f86dd8e7a1b762b886dd8b421b7625c8ba28cf31eec5d240ad815a19e633c86dd97561b761628ba084ff2e8c13fc4b904ff168413fc27f03d119e60568679849a19e655386798fda19e63f586798fc619e63f286798ab619e63d4867994e619e62d086798b3219e65cf86798ae219e61f9867987de19e639186798e3e19e65d88679956619e65588679974219e61628679859619e65d28679975219e653886798f6a19e601886798f4e19e615c86798ade19e62e08679974e19e633c86dd90ee1b7616886dd85c21b763b686dd8e7a1b764f886dd8dba1ef648b88d88f6b29c43dacba90f6b2e7c3dac5650f6b221c3dac1e10f6b2a0c3dac6510f6b1ba43dac6ab0f6b2e9c2b747a989722e8a393c31d075917062d085c18ae217062b785c18cf217065d385c1926e170628b85c18aca07a2092c2eb024b2ea4092c12504f72c4413dc8490a7507ce2b281f391220732056c55b015b1f94056c7eb015b1fb4056caa7015b2acc056c0ad03e707cc13dc5c104f71c9c13dc27b174d1c9e500872784d21b262b286c991221b262d086c984ea07a213dc55b04f71f9413dc7eb04f71fb413dcaa704f72acc13dc1f304f7280413dc0ad04f71b2413dc26904f709ec393c8910b411b262ad86c98fca1b263f186c98fd61b263f686c9954e1b2655986c995621b260f986c98b821b2608686c98d921c9e5cf872787ea1c9e2408ba28d930434364c5650d930c1c364c8710d931594364ca010d932e94364c8910d931684364c1e90d9315c4364c73d0d932024364c6ab0d9324dc364c7710d932c544d045c1815a17065d185c18346170613485c18b821b2624485988b8304342e0c3db0b832e842e0cba50b8329c42e0c7270b830e142e0c6ed0b8301fc2e0c06102a507ce2ad81f38fd607ce3f681f3954e07ce5d281f3973a07ce33481f3912207ce2cc81f394e607ce1f781f38b822e7a056c10d015b07cc056c0ad0d9322442cc41f381922e82056c3ef015b2ec4056c3f5015b2e7c056c3db015b0fcc056cb9d015b1924056c8a1015b07cc056c6e9015b1894056cba1015b081c056c07f015b02e4056c6ed015b10cc056c005015b0bcc056c2a5015b237c056c921015b0eac05646279746189e32486278c96189e5d886278986078224ec669018d121e4ff8ba683230644243c627175105e65d28179890e0e12086c179021b12745cf40c780b6031e3648bb0816b2e7c05ac7a9016b031c05ac0b5021b239c086c51102191ea65cf87a98c421ea608a87a981aa1442364c9fd0d930144364c6c90c4910ae028842a8f372e7c3cdc0bf0f3724bc3cdc04b128d10ae36487f4858f0b1c3aa43eb87d610ae063842b885624423acc64917611d5610a83068e4f223c5d2471b822a1c6e0778a6c813717f404dc5ff013715e404d45818b02410237ec3210e3516ae4ad897686e702e437e43618b560d82013c0271bed03d607a8a0881c7348c071cd2501c7038c1b9c373174d06be3ac81af835e2e720bcc17917411276393849d893a2eaa27fc4ff17490b0646782c085c70b8c5d241bd80ea06f23a7c99d17411cfe4c189868e6715944ab406b8e7e2e8a032c06500d500c60188ba489e71eec27942bd8f760af2307c60f17551cae4f78ba080af086402b43a394ca0e8a0ccc24703311c0e4898ba487970f2c5d246138c262e92251c50109451bee4eb8ba28d1715944a2464792e62e8230bc6171739189e588853a877b3d1c1decf49077b0ef479f4521909201b2153cba7054f210c153429991ba0a6614c88d688b317fc22ccc0f0c090a9e3e082a6886b130c21ac3ef0b31) (q (ReplayFast.packedGroup 6 0x41e27381079766041e0ac810782ae041e2588107834a041e24f810783a2041e0e6810783c2041e5d88107973a041e0848107820e09ae194826b975209ae05f826b912a09ae2cb826b974e09ae135839989060e663b9839986360e6619c83998d0611ca135cba504d719a4135c0bf04d7209c135c7a304d72934135c55d04d70c6c1cc422f84ea2e9a108c49f0423001c108c1a5042312c4108c15704231394108cba5042307ec108cb9f042302fc108cb9104230844117cb4f045f2a94117caa7045f1b2c117c4e7045f2ecc117cba9045f2a0c117c22f04d72d4c135cb1704d71ddc135c17704d709ac25fc277097f208c25fc845097f133c25fc565097f2e9c229c8150a2d09de0bb8277897e09de376827787ba289a135c1fb04d707e4135c15904d7055c135c4b104d70694135c00704d714d4135c52304d709ac13bc45504ef1a0c13bc453078909ae5c8826b84d609de2ff82778c0a09de5d3827785be09de2b8827686730f9c1e24211973e084605f821183f608460fc821189ce08465d98211974a08460ac821182ae08462588211834a0846003821192b608464d68211935e08464d3821182ee08461088339954e0ce63658339966e0ce61178339867213465d384d1897e134629a84d18a46134613584d188aa13461e28682897f11c425fc46d097f0f9c34143999206264a19ccba906731f4c19ccb910673210c19cc2b9067109ae135839984ea07a2135c5fd04d709ac0f4433997520ce6421833992820ce65638276845f2ea4117c7d3045f2e44117c003045f0c6c117c2f3045f2e9c117c843045f2b24117c2b904ed08464ad821189ce08465d98211935a08465cf821182ee08464d38211935e084605f8211972208460ac821189ca08460ab8211800e084624f821196ae08465d48211962e08461fa8211973e08465348211976208465d28211890208462398211906a08460888211878a08463108211973a084647382118d0608464fe8211974e08460018211902a08461798211897e08461cc822e83f72e440fdcba503f713940fdc15703f712c40fdc1a503f7001c0fdc49f03f708540fdc1fb04232e7c108cba104230b14108c175042302fc108c48b042309a4108c3110423136c108c56704232024108c48304231f4c108c2df04232594108cba704232d3c108cba904232614108ca4d042307a4108c4d1099907ee5d281fb89ce07ee5d981fb89ca07ee0ab81fb834a07ee24f81fb83f608465c882119742084616282118d96084653c821184d208465a7821189ae084605c8211819e0846064821192b608463418211973a08460bf82118bca08463a882118ac62ec20fdcba903f708540fdc21103f7210c0fdcba703f707ec5d04211974a08463e98211800e084615c8211834a08462588211842a08460f4821189ce08465d9821189ca084624f82119722084654182118fa6084640f8211800e08461088339969e0ce64d7833989d60ce60fd8ba084231394108c1a5042312c4108c215042307a4108c4e704232ecc108c49f04232e44108ca8304231f4c108c81f0423001c108caa5042313ac108cba103f70b140fdc17f09b507e65c881f9974a07e627381f9976607e627281f982ae07e625881f9834a07e600381f9893e07e60fc81fb842a07ee0fd821184220ce65cf833997420ce6162833982fe0ce6188833985be0ce60f4833997520ce63358339870e0ce6541833994f20ce64d783398fa60ce61358243857213aa108cba104230b14108c48b042319ac5d441fb903607ee40f81fb973e07ee5d081fb858a122a0fccb9103f32e940fcc4e703f32ecc0fcc4e503f312c40fcc1a503f304bc0fcc00703f3127c0fcc88f03f31f4c0fcc68503f322240fcc9ad03f326bc0fcc9a703f32e840fccba903f329dc0fcc27b03f30ae40fcc66b03f32c440fcca5703f31de40fcc4cd03f31e0c0fccabd03f309dc0fccba703f307ec0fcc81f03f32bc40fccaed03f32e7c0fcc17703f302fc0fcc93303f32ec40fcc33903f31c740fcc21103f3133c0fcc05103f32e740fcc8a103f307e4121c7f50487090c321c8c70c8724944f844cf8a52133e139811483f32ec40fcc8a103f3236c0fcc8e103f307e4267c64301310ce65d883398aca0ce63c783398f220ce628f8339839a0ce64fe8339818e0ce65ce8339899e0ce6450833991060bca0fdc3ad03f722540fdc1fb06731e3c19cc7910673147c19cc10d0673004c19cc21106731cb419ccb9f06731cbc19cc0c706730ce4451c4cf0b8509de3e98277902a09de28b82778aca09de0f4827784ee1702447c4e5111f0694447c49f111f2e84447c6cb111f295c5d44889972222261c38ba89107230446d482380a2208e02d8822908b0744422c1cd104727b45d8480990360972402c4c30b35043e5cf810f80b6043a3fbca6516ad1fc63f886f68fc728343f1c5550fc730942a447d597461f5610a88d081e303c448647c9973e1f2635586f88f7f002449b47b597461ed62ea87b5872a1ed60ce84aa8edb19dc3b6c1cb10111c462b287119122078236ec843174d19e65ca841c8c471cc4147458d8ae216362c6862393ee188e2b7862383d217064cf8ba685ff3cfc17fc9911e7909ee13d8ba884a319e43d940ad8d5602b65d380ad8e6202b633b829280030944000c10d00030004056cbab015b) (ReplayFast.packedGroup 6 0x41c031c4b100c7055c031c59900c712bc031ca0300c7139c031cbb300c72e94031c15900c70694031c49f00c7018c084c9af0213269c084ca7302130fbc084cb9f02132ec4084c1fb02132e74084c66902131924084c10903f3030c0fcc56f03f32e9c0fcc813136504265cf8109974204264d38109935e04262b88109821207e653c81f882132e7c084cb3102132064084c109042107ee5cf81fb974207ee4d381fb935e07ee59881fb974a07ee06481fb83f609ae40c826b821209ae108826b80fe09ae334802c84231c44108c7d504231e94108c3ad0423209c5d441fb8ae207ee53c81f98fa607e65d481f993ee07e62b781f9974e07e640989fe82132e7c084c1450213269c084c9af02132e94084c819021304240fcc69303f31f840fcc7e903f30bcc0fcc1f903f70e140fdc1fb04231a24108c6ab04232e9c2b741fb8ae207ee36981fb90e207ee39e856e83f32ec40fccb9f03f32e840fccb3103f323dc0fcc66503f323ec0fcc8df03f30a940fcc68903f304340fcc71f03f326140fcc71503f30b143934109973e04260a281098dd204263558109974e15ba031c10700c712c4031c15700c712bc031ca0300c72e94031c4e700c72ecc031c15900c71394031c1a500c7001c031c49f00c70424031c07f00c719a4031cb9d00c72e84031c0c900c700b4031c05100c7014c031cb9f00c72ec4031c14500c7018c0fcc81903f307ec0fcc1f9169d07ee5cf81fb903207ee2b881fb965a07ee2b781fb974e07ee09581fb83f6084635582118d120846374821190ee08463f0873c83f72c645d4412b8d3a1fe2031c4e700c72ecc031cba500c719a4031cb9d00c70564031c07f00c70694031cba100c70324031c02d00c70144031cb9f00c700bc031c10700c712bc031c57100c712c4031c15700c71664031c0df00c7001c031c44f00c729e4031c2c500c71f4c031c06302572ea4095cb1902572c5c095c9f7025715bc095cba70257204c095c73d02571634095c6ab02571594095c53502570cdc095c5170257224c095c68302572e54095c10d02571bb423841098ae204262cc8109940604265d98109821204ae596812b94e604ae1f7812b8ade04ae5cf812b976204ae5d3812b8de204ae409812b856a04ae172812b825607ee1c281fb83f60846108826b818609ae12e826b84c209ae3e9826b975209ae4fb826b8e7a09ae369826b974209ae162889284232e7c108cba70423204c108c7f904231f24108c6ab042321dc108c73d04232e84108c7d314f107ee5cf81fb974e07ee40981fb8fba07ee3f481fb8ff207ee3e481fb8d5607ee43b873c82572e7c095cba70257204c095c565025721cc095c7110257221c095c1e902571f6c095c5c10257040c095c6f302571f4c095c7e104c104262b881098b3204265018109969e0426084812b8aca04ae388812b83d204ae5d0812b87ea04ae5cf812b828a04ae09581fb903207e63f681f98002017a095cb9f02572d3c095cbb3025729e4095c7d302571b24095cba70257204c095c12b03f30fbc0fcc87103f32ec40fcc2af0b8104ae5cf812b8de604ae344812b852e04ae355812b95062ea2084c7a502130e14084c10902572e84095c59902572ea4095cb4f02571fac095ca7902571f4c095c2e70257209c095c3ad025708542c641098b3204262b78109974e0426409810987ea2e7a083cba1020f07ec083cb91020f2e94083c4e7020f2ecc083c159020f1394083c157020f0694083c12f020f127c083c211020f004c083c81f020f1074083cba9020f2a0c083c597020f2e9c083c51f020f0514083c1070213260c084c97d021325bc084c3f302132624084c10902570bcc095cbb10257000c095c3a5025709ac095c6ed02572ffc51341078422041e40f8107974a041e27281078026041e0fd81079722041e5d481078b2e041e5d38107834a041e20e8107825e041e28f8107828a041e083812b83fa04ae344812b820604ae44a812b825607e63bb81f982b207e624f81f982ae07e625881f9838e07e60f481f989ce07e65d981f9950607e60fc8399969e0e665528399954e0e66365839985e60e6618d839984ea0e6619f83998a420e6637683998d060e661e283e483f31ddc0fccba703f30b7c0fcc9af03f30bcc0fcc6c703f327dc0fcc5a503f30f940fcc28f03f314840fcc2230d0504ae0ac812b83f604ae108812b903e04ae5d2812b89ca04ae009812b972204ae5d4812b8b2e04ae20e812b974e04ae24f812b834a04ae0ab812b912a04ae097812b8a3e04ae0a2812b896204ae0e3812b83d204ae423812b89ce04ae5d9812b950604ae083812b83f204ae099812b890604ae5ab812b96a604ae53c812b954a04ae4ad812b935a04ae111812b84ea04ae084812b84d604ae344812b83fa04ae179812b854a04ae35f812b873204ae341812b878a04ae22b812b87c604ae0958bb087331e041ccc5090733148c1ccc475073311c41ccc16f073305f41ccc65b07330bf41ccc60b07332bbc1ccc3ef07331ef45d8426b87e609ae4c4826b878a09ae5d8826b8d0609ae1d2847482131ab4084c1090205051632581458ca205165ce814580a62ec2084c3f302132624084cbb102130e94084c46f0213051423a4107974a041e27281078422041e009810783f6041e5c88107903e041e0e3810783f2)))) (q (q (ReplayFast.packedGroup 6 0x1a5c135cb9d04d73104135c26b0b3f01fc2cfc6330b3f2e942cfc7530b3f1d242cfc7bb0b3f10942cfc3ad0b3f141c2cfcba90b3f27dc2cfc4cd0b3f181c2cfc67d0b3f21fc5d8426b824a09ae213826b8e8a09ae620826b818609ae316826b8c6a060a092c12504d705fc135c637062104963a2812594c604965c9812598820496092826b830609ae3dd8ba4824b0494135c95b04d72e4c135c69704d72e74135cc4104d7030c135c9db04d718b4135c63304d72e94135c7e704d71eec135c7f704d70eb4135c50704d7209c5d441259726049634b8125973a049662081258d3a04963498125818604965a98125969e04962ad81258fce04963ef8125954e0496319812591a6049608681258da60496316812582a6049620b8125883e0496092826b975209ae2cf826b8ae209ae2b7826a91a72e4c469c6350839167e469859e824b2c3c092c9550249245e48b891d82fe247631b8310922f1d1448bcc41122f1c9448bc611174916ae2b285aa8e8b2eac3a2c17f06191c9e79b872790620bfa2bdc7570af71d2c17b42ff91060bfe79b82ff9e660bfe7a882ff9ece0bfe42782ff86560bfe2bd82ff8e8a0bfe7cd82ff85fe1c9a1c0c39d0af90de61c0837986f20e461c8894a87430e441d0c3a10cb51fc63f8826292273cb4488cf470453220c114490d9422180a484c3ef12130fcc46c46c187561b064ad89e8881720ec20542299eca08a21ecc3d90d831bb436043d988760f62463c0cf118f02fc463cd3d118f0334190c6c5064327445d3413d859a2e9209bc13d026f033409bc3b7026f356409bcd57026f016409bc13717410c7e266831f918e27c200ec027003b386400e402781ea009e6f3802686330c8418ccbb106330c6418fc31f1765240e1ce89dc91f71a0c2f248f783c223de26984aa8cb319645d548f580aa078207ac0f50dab365436ac10d1b250c7e36a831f863e2e7228ccba90a33030c28cc6930a331a7428cc14f0a33146429d48f39e9623ce79688f39ed223ce7a388f386560eca478cbd5029d239e5218858896f12dc473c49711cf0e94473c5a3119f17ac23742a185420bca466c0c3119b18b43bec77d03e122ce58b8b528e0f1c1c5d4477d8efa2e92454cf3711533d3c454cf5111533cf4454c9911e611d6e558875b8eb622ca37bc0cf0ded0c9e454832691471a0c302488f89be223e27282f49113229c5ce48839f2a220e1d58f92908b2eac422c56f108b27dc422cba71013204c44947dd8bc6152a141c55b0507154c5a74271974e09c65648271850609c613887dd902e29ea166c2cd0fbb30ec01842cd8f4a0b361c282cd859a13320d7c1af17491efe5aa87bf98be2d5a3decb9f0f7b05dc499479189561e462a784928eb3000444d472f946e1cbe5d8872f80b62e8a396c5650e5b1eec18343eb8ac20faa248c07f0923124431640c5818a2632393cf2d0e4f2134393cf4d1ec51bee5ca8b4e8d771eec44d466b81fe266a325c95b02a102f605e8b9e889b2ea4226cead089b27942264293974e0a4e149864b981e0a32321cb9d0c8700d4321c01913f5182e29285fe8bcf0fcc2f3c4750bcf11cc2f3c3a50bcf05dc2f3cbb10bcf26245cf44eb973e13ae0bb84eb89d604422c1c13b0b07169c0cb452394de179a28fc5eb0a9513ae5d084eb884e13460a784d181e611ca25fc3a5097f0fc425fc42708d912661d282bc81e7048c079c0f314d9120e08684838aca23c223dcba308f719dc37d43e391360f8e44a83e38aca0c421cfc39f07c724a41f1c92308f50f165cf83c587ea02f21ccc95b0733108c1ccc427073313545d942e380fa0b8e5ce82e380fe0b8e171839994aa0e6626687a4866f2e4438b4107820e2e8a180c7bf03950abe18082af8aca0abe16f83ac852f0c0414bc565052f224c16f420592d608164b8820592de081631d8bb083f704340fdc303112906565cf819593061262084c98902130fcc084cb9f021305dc23641078a2a0aaa076cbb101db0654076c2a501db1aec076cbbf01db245c46f4063893e018e0038063834a018e258806382ae018e272806389ce018e0ac8063974a018e5d98063820e018e06f80639406018e25780638b32018e03180ed94e603b61f780ed973e03b65d880ed83f603b640c80ed852e03b64d780ed934e03b608480ed96ae03b63f680ed800203b610280ed81da2e72084cba102132e7c084c81902130fbc084cbb1021315c4084c56f02132e9c084c109055f1aac157c145055f21dc2c14145973e0516355814581da05163e481458d1205163f48145828a0abe3ed82af8d1600b214bcb9f052f206414bc3ef052f2ec414bcb51052f1fac14bc7ed052f000414bc05f052f1bcc14bc0ed052f1f6c14bc56f052f1a2c14bcba7052f2e8414bc109005907ee0fd8ba084d727dc39e41fb94e607ee5cf81fb8b3207ee50181fb83f615ba108cb95042326b45a941fb974e07ee53c81fb8fa607ee2b881fb976607ee5d481fb93ee07ee34081fb934207ee3b881fb85c207ee16881fb8a5207ee0a281fb87de07e641b8bb08213204c084cbb30213030c084c0bf021302e4084c0cf02130324084c2eb02132e74084c005021319a4084c10903f32d4c0fccb9503f30fbc0fccbb103f30e4c0fcc8a103f304340fcc8f903f30eac4c94109935e0426355810987de04263ac86e880c7) (q (ReplayFast.packedGroup 6 0x5662df815982ba05660ac86e58b461b9623285408583269c160cb5105830ad437842a3808e1caa150c50905430e5c2a141f188b617f204ccc4101332eac04cc0c301331efc04ccba9013302640f8c56503e3120c0f8c3ad03e3209c0f8cba503e329c40f8c4d503e3261428340998d3a026634980998f7e02665d48099963202661798099962202663bb80999882026609280999756026634b8099973a02660618099974a026626b8099873202665d180998972026628c80998c5a0266012809980f2026604c81f183e20a865d382a1854e0a862cb82a18f820a8642182a18d560a8600982a18e7a0a862b882a18c060a8625782a189f20a860e5844c83e315bc0f8c2d5051102663df80999752026658c80998d2602660928099974a026626b80998732026662080998d2e02665ce80998d3a02665d580998eee0266588809994e2026628c809990fe02665d880998cc2026606180998c5a026603c8099829e026601280999746026625c809985e6026648f80998cda02660348099912a02661d680998dca026636980998e46026638f80998f6e02661448099974e026615380998f82026639e809985b202661508099854602662428099906e02660f88099919a02661608099889a02663c1809991be02663b7809885132e8c144c4b905130a2422645199746146625c85199756146608685198ce214662cb85198cda14664fb8519974e1466381851983461466300851989f2146622b851988b614662d285198a320aaa395c3950e57006401a47038a861c0e22d85fe8cb7196c22646d580a61b5602a86d597621b5633086888b0f161c0a9468f8da61cf22c3cbff029514660ab8540889b2e8c226c1e9089b2f3c0f143bd8f2a0eea115ca7117490496092822b859608aa01fc4f9007d0e7e1f7880486c32c641b0c9a716a10b665d382d98d560b6656a873c84570494115c2c504550a965d882a58d120a96152883684572eac115cb930457298c115cc4104572ea4115cba504571eec115c3ad045727dc115cba3045708ac16cc7bf05b3209c16cc7e90f4d08ae25c8a52836f0d840dbc56910b5049609281b7877a06de0bf81b7836e08ae213822b85ae08ae5d3822b975208ae5d2822b94ce08ae061822b8c5a08ae03f822b8d2e08ae5ce822b8e5608ae16f822b988208ae1cf822b8e5a08ae1c2822b8e0608ae226822b890a08ae56a822b8d86161a0dbc125036f0ef40dbc2df036f05fc0dbcc41036f1a740dbc0c3036f298c0dbc2d7036f2ea40dbcba7036f1f040dbc22b036f2e4c0dbc68f036f18b40dbc14f036f01fc0dbcba5036f11e40dbc11f036f1aac0dbc587036f06dc16cc2d90a331cb428cc5190d151a3e3f4868f877a1a3e115868f97261a3e531868f82fe1a3e34786d58d1606da347c1250d1f0ef4347cba50d1f2ea4347c2d70d1f2e9c347c7c10d1f298c347c2df0d1f05fc347c6970d1f2e74347cc410d1f1a74347c6930d1f030c347c1530d1f11e4347c2f30d1f047c347c6ab0d1f0cfc347c5870d1f1bb4347c29b0d1f0b64347c2a30d1f1cb4347c0590d1f00c4347cba30d1f068c347c59f0d1f00f4347c0350d1f2ec4347c8b10d1f0154347c9230d1f28c4471422b877a08ae092822b975208ae16b822b974e08ae3e0822b94c608ae16f822b82fe08ae620822b8d3a08ae349822b818608ae541822b85e608ae08f822b8d5608ae19f822b8b0e08ae16c822b84561a3e316868f80fe1a3e5d2868f8e5a1a3e1c285198e061212115cba90457030c115c95b0457107c115c7c5045722cc115c7e704572ac4115c2f704571df4115c22b0a33054c28cc74d107d11363ec844d8d3a1136349844d85e6113628c844d856a1136156868e877b04941decbab077b19b41decc41077b2e4c1dec3ad077b1eec5d241bb8376113218cc31907790fa636a83e88dfb06ec37ec8830df90d9e36a836786320d9e44183668db70c6436dc1bb0db71b5436d46a983761aa636a86a986321aa21a7c1bb069f1b541a745bb837616ee36a85ba81ef1b5407b4409910610221bac6d506e90dc636a837080170c640054139837604e636a813887ab0c641ea461b8376186e36a861a90ab220c42a434983760d2636a8348903b0c6440e43bb83760eea00ec01d10c706ec43143d383760f4e00e83d2922f06ec72d491186323c4a469c8831f31009e0138e1081eb03d46ef4745804e384a383c1bb1cbd18fe0dd8e628c6f0c6478b463386323c6a303c8831f35172e4418f9c86fb03d46ee4125824a0df65c9837d86fa0c32092c1250b9731042e5c6070b972e942e5c63f0b97172c319cba50c6718cc31bc72d0c6f107431bc6370621172e5d285cb94ce172e03f85cb8eee172e5ab85cb8fce172e34585cb8b9606da303cc410c0f030c303c6070e0f109c383c62d0e0f2e9431fc17f0c7f2eac31fc7bb0305181e09286079882181e06186078c0e18fe4ad863f8c5a18fe0bf863f975618fe0c1863f8f762e9231acf4b0c6b3cb431acf69122104c65d381318a9e04c62a88131826218d633b8635948e0baa319c10d0c67003c18641a9833e06a60d482f48c0f1ddc303ca6316a50ace6ac870685430acc150459f973a167e02c863e84d7004c3074125824a09ae0bf826b8c6e0c42092c745024b2e4c092c917024b0494135c42704d7298c135c74504d7) (ReplayFast.packedGroup 6 0xd8401fc125007f310401fc01f007f1a5c01fc0c3007f08ac01fcbab007f29c401fca57007f122401fcb9d007f2e4401fc013007f1efc01fc399007f165c01fc895007f1ddc01fc519007f2e9c01fc66d007f27dc01fc521007f00fc301422b8d3a08ae5d5822b988208ae244822b8fc208ae129822b8b4208ae2b8822b8ade08ae4fb848683e326b437d415d873a27320abcba302af0a8c5ce4121877e245a05dcba301772e7405dc2ab01770bd405dcba701771aac05dc6d5017700d405dc08d072902665c0809996221efa00fc01f013312e45d1401f803e026604c80bb842a2e8a04cc01f013305fc04cc3070133007c04cc17f01331a5c04ccb9d0133310404cc09901771f7c05dcab10177136c05dcba701772e9405dcba90177210c05dc2b90177294c05dc44d017715c42e04099824a026600f809982fe026634b8099973a026662080998d3a026634980998456026626d8099854202665d38099975202661b08099908602663e0809985e6026635580998e7a02662b88099853602665648099974602661cf8099834602663858099862202665d880998faa026605d809985b6026616e80998ca2026636a8099898e02661c18099911a10a200fc7ed003d00e65d580398ae200e62b7803993ee00e634788448053008c219401f9882007e5d5801f8186007e04c801f9702007e5c8801f9752007e00f80298aca00a65d2802994e200a62448029805200e60868039852e00e64498039908a00e64218039807204863f4868a8073161c01cc0230073166c01cc457007310cc01cc5fd007301b401cc0610073010421b40298d3a00a63498029975200a65d2802994e200a65d58029803e00a604c8029970200a65ca80298d2e00a60618029805200e601c81218fd21a2a08ccd2302331b1c692403994e200e61b0803985e600e619f8039973a00e6316803992b600e6376803996a200e608c803980c200e602c8039824200e63bb8039815e00e601a80398072055e5d181578426055e0238157977a055e13481578a12055e21f8157872e055e23781458b121812057c1a3174500a65d2802994e200a600f8029818600a62c380298fd21a2a011c123004704b4036401f9752007e5d5801f8132007e5c8801f9702007e349801f8d3a007e620801f824a007e34b801f973a007e061801f974a007e538801f8912007e1b0801f85e6007e19f801f803e008e086802382ee008e0be802382de008e1508023804600a62c38029974600a60d18029817600a60a28029977a00a601480af815e055e01a81578ade05720a2cba3028b04340a2c2f3028b05140abcba702af0a9c0abc6ab02af06fc0abc6d50729051628581458ade051617681f0828715bc2cd40bb974602ee02381e0815f04a4057c121015f00a4057c2eb015f10cc057c0bb005d008e34b8023973a008e62080238d3a008e349802380ea008e5d180238cb6008e5d1802385e6008e5d38023854e008e35580238346008e36a8023872a008e0e48023837e131a00fc69d003f1a4c00fcba9003f2e9400fca71003f0d8400fcc41003f049400fcbab003f122400fc099003f2e5400fc697003f2e7400fc01f0047008c057c07f015f01e4057c075015f050c057c0af028b0a24032c11d00c902be5d180af85e602be5c880af974e02be3e080af908602be35580af834602be16c80af8e7a02be2b880af8e1602be0578145962e05162428145870a051644381458daa0782057c70f015f1c4c2cd4023824a008e5d580239dca008e34980238d3a008e04c80239752008e5d2802394e2008e1b08023803e008e4f28023804e008e70c80238f16008e31f802387a6008e1798023867e008e2448023a106008e20880239702008e38c80239722008e838802390b2008e5ca80239fee008e2bb80239ae2008e34b8023973a008e06180238c5a008e75680238846008e20b8023883e008e37680239ede008e3a680238642008e00b80239ab2008e1e4802387fa008e2de802386e2008e1f48023879e008e07a80239bea008e70680238f12008e38380239cfa008e4158023903a008e5d180239bce008e6f780239c12008e1df8023922e008e73c8023901e008e414802386be008e3198023804602be5d880af9e7a02be46280af90d202be79a80af9e9e02be0e680af90a602be69e80af81ee02be3ca80af877602be73a80af900e02be41280af86b202be31b80af9e6202be7a580af9ed202be1d980af9e8e02be79680af922202be1a980af87fe02be3d680af8c3602be0e28e8280472e74011c4970047171c2cf401f8d3a007e349801f85e6007e19f801f9722007e5ca801f8d2e007e5ce801f8186007e2c3801f829e007e376801f9746007e00f8023892e008e1f78023874a008e4de8023896e008e029802389f2008e28480238b8e008e237802382ae008e1ca8023888206f200fcbb1003f2e8c00fc07f003f1a7400fc693003f0bcc00fcc41003f122400fc697003f2e7400fc0c3003f198400fc7e9003f068c00fc1cd003f0e1400fc1e1003f1f6c00fc887003f007c011c023015f1a24057c145015f1b1c057cba7015f088c05741f183e2150a2dfc3531221057651186d4817702ec2d1401982de00665d18019973a006628480198a1600662ef801882b311942a14019898e00660238019872a00660de80198032))) (q (ReplayFast.packedGroup 6 0x2ecc0abc39d02af108c0abcba702af15940abc56f02af050c0abc5a102af04d40abc22b02af115c0abc5fd02af2e9c0abc56f02af2ecc0abc39d02af14940abc37702af0dec0abc1b502af049c0abc29102af08cc2194135974e04d62b7813582a204d63d58992817702ec5d241258ade04960a18125801a168205dcba901772eac05dc69701772e7405dc01901772ecc05dc07d0177310405dc0c3017702ec092cb93024b1eec092c3ad024b1094092c517024b2124092c9f7024b108c092c151024b008c092cba3024b2e9c092c7ab024b10cc092c4b9028502ee00a8ba8805f2e0429e40159746005662080159756005624480158d2e00565ce8015803200565d9801580fa005634e80158d2600560618015884600560ae8015873a005647f80158416005615080158fc6005630d80158a8600560cf8015974e005628580158792005642180158f82005600a802f821a00be369802f918600be0a8802f932600be520802f8e2600be030802f80b200be0e5802f907e00be3c3819a802b2e7400ac61b002b2e9c00ac7c1002b01f400acba3002b067c00ac157002b04d400ac423002b049400ac177002b05f400ac16f002b02ec00acbbd002b2c6400ac015005f20f4017c02f03931e1c0e4c369039311e427a4125973a049630d8125974e049603e812593b204960a88125944a02ea034cbb300d301a4092c37b024b151c092c655024b062c092c3250c3501a6270806989ce186a00fc3f3003f260c2cd40199746006600c801f842a007e244801f8d2e007e5ce801f889a007e00c801f82fe007e00f8069859201a60928069842a01a61888069812201a62138069818601a60a7806980d2072616f81c98c5a072634b81c9973a072662081c98d3a072626d81c9854207265d381c9898e07265d481c9944a07263e081c98392047a0dec1bd0c85148e17f8856897f05dc25f433f8ea6148a184c4e50613223c184c579032d0ace1ea82b39e9a0ace18c82b39ed20aca01ccbb1007322a401cd049007315a401cc85700733ccc01cc2ff00730cfc01c42d592220b566f782d583760d4a159c32b045104c614b860a80eb0acc179403992160bca00cc48900332e9400ccba900332e8c00cc7e100330c2400cca710033007c00cc4270033049400ccbab00331a5c00ccb9d0033310400cc0c30033006401cc565007300e403ac0750263153c098c59f0263071c098c48302630abc098c3ad0263145c098c1af02631d4c098c7490263003c098c14f02632124098c023026301b4098cba702630b54098c603026310ec098c4f90261153e620854f8fc2153e5d4854f8032153e2b2854f8072153e00f854f8aa6153e5d5854f9722168203ac56500eb2ea403acbab00eb007c03acc4100eb173403ac5d300eb149403ac0750a9f0abc2a7c3ad066f21243014075803e01d62138075975601d60618075970201d65c88075866e01d630280758b4601d622b814e80332ea400ccba300331f8400cc3090033007c00cc4270033049400cc69700332e7400ccc410033030c00cc2a1003301d400cc5490033150400cc4f90033171c00cc0190a9f153c328c5530ca32eac328c5dd0ca3003c328c5970ca32e9c328c2ab0ca323540f0454f884e153e5d5854f85e2153e316854f8b2e153e44a854f88ca153e5d3854f93ee153e155854f8a9e169200cc01f0033154c00cc1250033007c00cc30900331f8400cc2a1003301d400cc65100332eac00ccb9100332e8c00cc69700332e7400cc5490033171c00cc4f90033109c00cc0c30033177400cc337003300640a74651803e19465d186518612194606186518b0e19462a9833680eb2ea403acba300eb007c03acbab00eb1a5c03acb9d00eb310403ac4e500eb137c03ac61b00eb2e9c03ac84300eb01d4328c5970ca31b4c328c80b0ca3072c22640758d2e01d65ce8075803e01d6272807589be01d62e98075974601d62138075818601d619b80758b0e01d60a7807580f201d603a865182de19460d9844c8c3701ac155433797560cde00f833796660cde5c88337866e186e5d3861b8e1e186e38986fe8b3f1a2c2cfc2f1038d0cb642588d286130b2c00f42d597460b565d482d597560b562b782d5866e0b562d082d58b4a0b561f282d586120b562b282d584260b5610c82d589060b561d682d590920b5629082d585aa0cb621f832d8d060cb619a832d808e0cb60e081e486130fbc184cbb106130fcc184cba3061315bc184cba906131134184c54906131504184c1e10613249c184c1b5061313e4184c45506130154184c55506131484184c79106130ae4184c32d0611146658c86d8803f1fb400f448791ce1c6210bcbab042f1c7c10bc893042f085c344443786b218da1e4cbab07932e542e242a397620a8e79e82a38e8e0a8a1d9c981076724844fc43958e4a19e21c1c56f14a50cfe5d8833f9e7a0cfe46288f2866f12e419b42ed971e135a01fc0510da9007e00f803f858a00fa16ccd5905b31d346ab403f807e2e92151cf4b122500fe620803f807e0a8e2b282a385360a8e00f82a389120a8e5d482a38fc20a8e12982a380721682115cbab04570434115c22b05471b74449429b97560a6e5c8829b80261072144c35905130d4c144c63705132444393422b8ade08ae0a1822b88ae180201fcba5007f29c401fcba9007f) (q (ReplayFast.packedGroup 6 0x180207ec0fd0d1f048c0a7467993ce1c7232dc9cb174d19561f080188ca32e7c328c4bb0ca31cbc267461f875a187e622871c8c3b25a439c4611974a18463dd861194ca184638e8611870a1846086874e86a32ecc1a8cf7106a30d4417f460b9ba2182e1808dce8c1316f41f4459f8c3e167e30e87a28327167c0c945d1925a174647585d185a61746470859f987223621abc35705fd160e3348583904e1e8a1aeca3306b915e60b185148a9f06942a7c5150a9f19dc2a7c5790521151e2c981e88a471f4c291c68514ed080e5d982038e72080e4508203934e080e4808203856a2d4a0ffc1ff0407080c41f432997660ca653883288a07061c7ab44f5973e13d65d184f5897a13d602d84ce87832ec41e0cead07830df41e0cdf307831d141e0cba9078327941e0ce0d07830f0c1e0c63f078339ec1e0c80d078320a41e0c35f078318cc1e0c5b9078316f41e0c3e9078337641e0cdef078338241e0c3c109eb1c1c27ace7709eb1fec27ac82509eb0d6427ac63709eb22a427ac01d09eb204427ac81d09eb3cf427ac86909eb06ec27ac35309eb244427acf3309eb0acc27acf4b09eb0f3427acf6909eb0f1c27ac32b09eb0eec27ac79509eb1dd427ac37109eb033427acd5909eb355c27ac70509eb1c0415143df87be043a23ccba908f32c4423ccaa313410f2661b8688846720542cb40e59a46039669280e581ca08ca1dec10d077b05d444a4395934a27821c8c32d09d90dde5cf8377925e0dde06a894c86d32e8c1b4c04906d307042ea435b94e208421aacb9f06ab01441aac355022903765cf80dd8092037606e8114866b18b419ac2e317510c964d68608862b24bc18ac04112990b265d182c997620b26164831580b60c5618a84c48647126c191c54b0647084c1c842c997620b2602d83448583126c160c54905832ecc160c49f03e109ae285826b8a12252a119cd2304673494119c95f0467035c368422b82461c220e4c12f0b0506ce11182928317062c5d141a9882e20d20cfcbb3033f29c40cfc6690581034e0bb80d38882034e069819f8dda11ca0c5c67703c904d644785d0811f1dd4047c3bd078d01661f480599ae216f2026c84d0c0d011e1b88774805712e4539401992c22e7a00ac01500331a5c00ccb9d00330064015cbb3005701f4015c0c3005700ac0894045821a0116392830680570b1400ac045002b0054015c02b008f2eac023c66d008f3104023c3ad008f1eec5d24045802a01165c98baa802b011400ac02b002b2eac00acc41002b0abc00acba9002b2e9400a4045975601165ca80459746011600c8045976601161ce80458846011601580458d2e01165ce804580fa01160618045808a011e0868047809a011e04780478432011e0d18046808b2e94022cbab008b00ac022cc41008b0a5c022c015175100ae022802b8d2e00ae5ce802b803200ae5d9802b80fa00ae620802b818600ae015805980b204d60898135973a04d603e8135815e04d63078ba4815f043405740598056016602280598d2e01665ce8059803201665d9805980fa016662080598186016602c811382fe286202ccb9d00b32ecc02cc07d00b32eac02ccb9100b3044c02cc19f00b301645d141139756044e24180af884618b202ccbab00b32e4402c402b858a00ae022802b805602be5c680af8d2e02be5ce80af803202be5d980af80fa02be62080af818602be5d580af815e044e2188113974a044e5d481138c1e044e3dd81138336044e08681138a2e044e1ce8134815f0114057c02b015f3104057cba500d309ac5d5402b858a00ae5d1802b808a00ae5d5802b972200ae34b802b803200ae620802b818600ae034802b8bb600ae5d2802b976600ae218802b897200ae5d5802b873a00ae0cf802b8f1a00ae241802b82ae00aa034c04500d32eac034cb9100d31a5c034c01900d3310402cc4b900b32eac02ccb9d00b32ecc02cc07d00b3108c02cc39d00b32e9402cc29b00b3004c02cc56500b3225402cc06900b32e9c02cc8431751013625c804d973a013603e804d91860136211804d873a01361f2804d942601360a8804d8a86013602c804d8b8e0136285804d806a0136026804782a2011e0328047973a011e23880479326011e21f804780b2011e19a8047808e00d2055c12301571eac175409d8b420276055859a808b02bc022c697008b2e74022c019008b2ecc022c07d008b030c022c17f008b108c022c2c50c5900ae5d9802b973a00ae03e802b873a00ae32a802b864a00ae28e802b86f600ae04e802b831600ae191802b93e600ae10c802b842600ae0a8802b918600ae089802b88e200ae032802b80560116219804581e601160d98045977a011602c8045808e011601a8045808a06a60b281a88337066c5d5419f8912262a0cdc7250c2102ee7b880bb976602ee09d80bb86b602ee2818522815f1a5c057c019015f3104057c0c3015f2ea4057c0bb015f02bc5d141259a4604963988d24815f2eac057c565015f055c057cbb3015f108c057cb9d015f01f4057c125015f210c057c893015f0434057c151015f0194057c39d015f084c057c219015f146c057c993015f10fc057c059015f0cd4057c047015f02bc01a4157872a2eaa092cb9d024b2ecc092c07d024b2e9c092c565024b00bc092c489024b04940abc48902ad00be0178baa82af) (ReplayFast.packedGroup 6 0xb8e5d982e3860a0b8e5cf82e3817e0b8e0ba82e38d5e0b8e4fa82e3930a0b8e31682e385ba0b8e16d82e380f60b8e36a82e38f760b8e12882e389720b8e3d282e385c613760d784dd9362137635b84dd8f0e13761a384dd84ce13760f084dd85ea137603084dd8092137627c84dd89c2137617584dd869a137236ac4b90dab1adc31943058ab60c165d4830585060c16358830583e20c165d983058aae0c163688305872a0c160bf801f8d62007e392801f9356007e4ad801f858a007e5d1801f9752007e26d801f8622007e5d3801f8cda007e247801f8d56007e409801f8f76007e448801f803e0c163f18305860a1b5605f86b68da308545d146cf8e4a123a358cbab0d6305fc35846cd93561b365528b4e803f1f0c00fc01f0d9b1f4452746b7833a1ade13386b7811607a2358cba30d632eac358c2c50d6308541834641814e190611187f08c3b05cc30ec61d0d110f2635e83c98c821a22158c8ad05632e7c158c6a105630ac41e443058d560c1634483058f920c1602a8305986e0c165ce830583460c163518305860a07821e4c7c907931aac1e446af82ea0c4234bc1890d2f05ec2a44663817e198e5cf86639306198e40b86638186198e02286638726198e1a186639762198e02a8663897a198e0f08663834a198e1d286638a86198e2a0863f82e213122bacba70aeb15d431fc6af0b3508462aa82118fc608462a182118a9208465d98211893e0846108863f8eee18fe22e85fe8bf7150c2fdc49b0bf70e942b3c32917610bb60d382ed8ace0bb2164c49b05932ec4164c3f9059317ec164c4e1059118de0d286378aae122a319c55b0c67155c319c555058116c625c85b1893616c602a85b18c9216c63e685b18b622ec2282c5570a0b16240cb43fb87f6226227ec3a51761129e2aa84a7894e0bd227dc4fb09fb2ef427ec50509f9129e253854288930bac224c44906ad184679286119e4618464648611917e1846465861185c618464f8861182a218463a688388817209c20545b189c217ea204c66d032d0346068811087233d7c1c8c39110b5101e204840687d321542d843c38e8a0f0a013c02707d1172e3a283e881eb03d46fa43cf81ea37ca1bec37d1be50dd61ba83ce86e30dc41e7454f86ea1dd21e1c3c30c7d0fa63c5863e87c71e2438343d187a20fa214ecba1053b1d340a7412f9726184205dc12f017503b614e80ec86f30de45d9430d87c60c32275c4eb17410b361668ba4842f153c5d340db842e2e7a069c0db01a500ce24f803286ef172c5d5413382660dda229c453175508ce1198baa8227044c5d0412b92f604aa15cc7e50eb104264bf81088153043405442b7856e0ae2278c755175511ee24f84f082e711ec5cf405782e6015a30fc61f1755161e2c38ba08c2f297c3ad46158aca23d20fdc66d03f50b1e1638baa8947070c25145cb90860eb22dec8430c3d0d4e1ff835386a616f648885bd9e6616f67a885bd856616f61e685bd878e16f61dd85bd8f2a16f63ba85bd86e216f606685bd918e16f669285bd824a16f637185bd86ae16f645685bd935e23922d9c8490c3d134e48584d289fb13f417a427184e2246a2c2c84f0b950d7e1af863289a71a5c35844ab8b662e721a1c343173d01ae269806b91ee01ae255806a88f71ba423dcc470c790efe6e883bf9b9e0efe3b5876286b338641accba50375087e1978bb28233348c08ccd250233046410fc6b705e504e65d281398cc604e63c187a28017009c005c78b001718fc005ce7b00172034005c82900170d7c005c63300171e7c005c5bd00170fa4005c0f5001737cc005ce0d00171e24005c707001739dc005c7fb00172094005c359001718dc005cf3700173d3c005c0cd00170dc4005c3cf001737bc005ce0900170efc005c917001739cc005c7ad00170ffc005c35300172444005cf3300173d2c005cf690017087c005c01d00172044005c00b027321a409cc32b0273185c09cc7d702710dde1bb8ba280eb355c03ac9b500e90dde09d837687fb011c3ca40218b0a008601083fc86ef067423d40b1814202c65cf80b180b602c61bb80b181622972195c85306570cac30ac6151ecd0d5e5d983579ee20d5a32bc9890725030603f80c18cd2030632b8bb281432e7c050c0a10183028c060c0c112991afe6b883c08d6706bc359c74f0709015e03d80568d3b2e9434ec7a50d3b30ec3d346978d7e1aca349c07f02a519565d286559452195651786078af600c218ecba9063b2e9418ec31d0c0f209c303464b974a192e3a5836a8ba317445d8460798761e922bfc0270aff1e2c2bfc63f0aff39ec2bfc01d0aff20342bfc4050aff20742bfc37d0aff1e7c2bfc5bd0aff0fa42bfcdd90aff37d42bfce0d0aff1e242bfc7070aff39dc2bfc7fb0aff20942bfc3590aff18dc2bfcf370aff20c42bfcdef0aff38242bfc3bf0aff245c2bfce730aff1eb42bfc3ff0aff0d4c2bfc9110aff3ccc2bfc2ff0aff3d442bfc2b30aff0f342bfc3c70aff0eec2bfc7950aff1dd42bfc3710aff03342bfcd230aff34942bfc6cd0aff1b3c19e409f973e027e04f8654881f01fc325439187223fea205c6a516a5023e1b8808e83db09cc0f6421f909e087e207821f8c2a3d8a09cc5cb02731aa409cc139043f3d2410fcf65043f087c205c40b0aff181c2bfc8d30afd1a3e1dc868f8202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e4a4801f8506007e358801f8be6007e1ca801f801a007e26b801f9766007e046801f8b16007e2ab801f9746007e392801f803e042e40f810b8606042e4e4810b9422180a046cba5011b1594046c00d011b162c046c559011b155c046cba3011b2ea4046c6b1011b0234085cba70217042c0c7c215031f118c0c7cb9f031f08640c7c213031f00640c7c849031f19b40c7c65b031f28440c7c6830f010066006801988c600665cf8019817e006624f80198ab6006626b8019976600662ca80198ab200665d180198e3a00661d68019821a006657d801995fa006603980198c760066088801981ba006600c818f80aa063e5d8818f81b2063e498818f8832063e1bc818f864e063e46b818f8756063e1d1818f84d60dea085cba902172e8c085c6b102170034085c59502170234085c55b02171594085c58b0217155c085c283021717cc085c94902170854085c105021719b4085ca110c0504165d481058d620416006810588c604165d181058e3a04161d68105821a041639081058e5204164f3810593c6041657d81058902041603981058c7604165ce810580aa04165d881058d3a041646b810591b20416453809d863e027645e84cc811b1594046c21508a500365d1800d89720032039c10b173d019e5328ba4801b2e94006c08d001b127c006c00d00cf2994033ca7100cf23fc5d9400d974a00365d1800d842a00362b2800d97520036358800d801a019e2d0806793ee019e30f806794e62e7a006c08d001b2994006ca71001b2ecc006cba3001b0854006c565001b127c006cba9001b1ac4006c557001b1564006c00d00cf0434033c48300cf1c74033cc4f00cf2124033c9f700cf19b4033cba700cf166c033ca1100cf282c033c29100cf17f4033c51d00cf180c033c57500cf0a3c033c1c100cf19dc033c06700e7046c039c0ab00e70e84039c18d00e7063c039c32300e70bac039c04300e50036006809d973e0276385809d8ab60276046809d94ca0276538809d9766027624f809d8b1202761ce809d8732027628f8476801b2e8c006c215001b2ea4006c6b1001b1c94006c2f9001b2e9c006c00d028502365d1808d897202365d2808d813a0236086808d811a04161288105974604165d481058d6204160f881058b4204162cc810593ee04162b781058e3a041644a8105974e04163dd8105902604165cf810583e604161fc8105820a0c165ce830597620c16468830586520c160ce8305834a1f8a0f8c09d03e302340f8c25103e31ac40f8c55b03e3155c0f8c1f1060b2ecc182c30508bf123c22fc177173d0c165d483058d620c162f98305860a117e04e845f821a117e128845f8e3a117e4fb845f88be01b2182c09d060b0434182c08d060b0944182cba9060b1ac4182c849060b2c44182c415060b1c74182c47f060b2ecc182c7bb060b1684182c49b0bdd02765d1809d813a0c165cf830589720c165398305813a0c165cf830597460c163588305974a0c1625c8305811a0c1612883058ab60c16141830583e20c164ad830597660c1618284b38f7612ce24d84b3801a12ce38584b38bd611da182cba9060b1ac4182cba3060b156c182c949060b17cc182c47f060b0a0c182c557060b0c14259c23b096712cc26ec41d09bb1c7426ecc4f09bb27dc26ec66d09bb2e9c26ec60309bb0a4426ec1b50aa912ce4f58282813b023404ec251013b2ea404ec6b1013b1c9404ec09d09670be4259cba7096712cc26ec89109bb16842b744b38d6212ce5d184b38ab612ce2ab84b383e212ce5d984b38972123e5d4848f8d62123e392848f85f2123e5d3848f974a123e3dd848f8936123e280848f89f2041a17cc8130b2d0236128808d974602365d4808d8d6202362b2808d8972023604682f9821a0be638e82f993ee0be62d082f9801a166a046cba3011b1594046c4b9011b0274046cb9f011b29cc046cba9011b1ac4046cba3011b1594046c09d011b2e7c046c0bf011b12e4046c251011b156c046c557011b1564046c283011b11fc046c5f3011b295c046c1f1011b256c046cbb3011b0c14046c24b011b123c046cb9d011b1204046c051011b01f4046c589011b0454046c2f9011b0544046c0f3011b1814046c555011b0234294448f8aca123e141848f88fe123e18e848f93d61c72207cba5081f2ec4207c2e3081f16dc303430597520c1605f8305930a0c163d28305904e0c164f5871c85c72ec4171ca2b0ba102765d1809d89720276128809d97520276358809d8b7a02762d9809d8c3e02765d3809d93ee0276336809d828602762d0809d813a0b8e2ad82e385060b8e23f82e38be60b8e0f882e3904e0b8e03682e38a1e0b8e5d982e381560b8e171830597ea0c1620787a485c7256c171c6a305c71a745ce4251974a094616282519746094635882518da209461718251889e09465ce8251860a09465cf8251817e0946259825182ea094624582518c6e09465d882518652094625c8251833a09460d7825184c6094606f82518fc609461288974860b05fc182cba3060b0b8c182c6b1060b0b14182c44f060b2e74182c6d1060b0c44182c66d060b1c94182c2d7060b2e9c182c48f060b1eec182c891060b1684182c5ed0bf50b8e36882e3858a0b8e5d182e397520b8e35882e38ab60b8e2ab82e38ab20b8e14182e38be60b8e0f882e392b6) (ReplayFast.packedGroup 6 0x6ce5d281b394e206ce5d981b389e606ce5d881b38cae06ce08d81b38366070653881c1976607062b281c1893e07061d381c1896207061c082f4836711ac10e41ab82ee008a07fcba701ff03540d9402380ce008e24f8023801a008e35880239746008e01180ff973e03fe39280ff88c603fe4c180ff903e03fe2b280ff81fe06ae06181ab872606ae37981ab976206ae02a81ab937206ae25e82ba81ff2e8c07fcba901ff1ac407fc00d01ff008c07fcb9f01ff118c07fc56501ff019c07fc49f01ff207c07fc3a701ff171407fcba701ff006407fc11b01ff2e9407fca7101ff2ecc07fc1ab01ff12c407fc38105e9008e5d180238972008e5d18023974a008e07f8023966a008e0338023893e008e00680239752008e35880238046070642181c1821607062b281c18f2607062a481c1838207c60ce81f1834a15520e0c6cb03831f4c41e40239746008e0068023817e008e00c8023974a008e5d380238236008e0338023893e008e53880239766008e0d58023804607062aa81c1873a152a0d5c46303570e7410e40239746008e00c8023974a008e53880239766008e0d28023893e008e2498023896a008e5d88023864e008e006802381fe008e36580238fa6008e5d38023817e008e22580239546008e5d480238d62008e01181ab909206ae29181ab88f206ae3c981ab899e06ae51681ab8e3a06ae02a81ab8e4206ae39481ab813a236a011cba5004729c4011cbb30047019c011c02303570e744ee4023817e008e5d18023974e008e06e80238032008e0d280238636008e5d2802394e2008e5d98023893e008e24980238356008e033802380ae008e07f8023801a008e35880238aca008e10980238716008e2b7802395e6008e01182ea82d30f5418c40ff801a03fe5d180ff81fe05a65cf816988c605a625c81698aca05a6033816993ba05a61ce8169976605a626b8ba481ff2e8c07fc4b901ff2ea407fc6b101ff2e9407fc4d701ff2ecc07fc00d01ff127c07fc0ff02d3042c0b4c39d009d03fe35880ff974a03fe26b80ff976603fe00680ff893e03fe07f816988c605a61ce804e81ff03fc0b4c0bf02d32e8c0b4cba702d300640b4c11b02d3019c0b4cba502d3135c0b4cbb302d3127c0b4c55502d30e742a540ff803203fe5d380ff975203fe35880ff974603fe5d280ff89ae03fe5d980ff94d603fe00680ff817e03fe22580ff893e03fe0d280ff892603fe25a80ff81fe05a61308169976205a64248169962205a629181698fa605a6193816996aa05a64d081698f2605a62678169945a05a638e816993ce1fd208dc19d133103fe03380ff974a03fe26b80ff976603fe07f811b873a277207fc6b101ff2e8c07fc01901ff2e9407fc4d701ff2ecc07fc1a501ff127c07fc49301ff12d407fcbb101ff0c9c07fc0bf01ff2e9c07fc31b01ff098407fc1ab01ff037407fc06701ff015c07fc00d01ff112c07fc56501ff084c07fc38b01ff15bc07fc96701ff0bac07fc5a501ff03fc011c2af00470eb4011c02302371a3c08dc0770237070408dc36f0237046c0b4c54b02d314240b4c26b02d31d040b441c18c06070630081c1888e09aa07fcba701ff15bc07fc21301ff037407fcbb301ff015c07fcafb01ff133c07fc7f501ff076407fc0ff03830eac0e0c3a303830a2c0e0c50903830bbc0e0c94b03830d341bf418f893e063e2aa818f873a152a00cc00d003300642c9418b85de09aa085c81506ed04163928105903e225207dc38501f71e9407dc2c3099902a6333867a811b2e9c046c4f9011b1554046c501011b1454046c677011b062c046c221011b03ec149401f9746007e5d4801f8d62007e006801f88c6007e5cf801f817e007e229801f974e007e5ab801f962e007e37d801f92b6007e4a4801f89ae007e225801f81ba007e5cf801f9766007e10c801f8426007e297801f8a7e007e29c801f88b2007e1aa801f973a007e207801f8142007e058801f925e007e189801f888e007e222894a80332e9400cc019003f023400fc55b003f1ac400fc4d7003f1eec00fcbb3003f240c00fc01f01531ac4054c55b01530234054cba901530064054c7bb01530b04054c4d701532ecc054c00d01531654054c55701532e8c054c283015311fc054c95b01532c5c054c633015313e4054c5010153123c054c3310153041c054c7cd01532e7c054cba701530144054c2c901532054054c23301532e74054c97f015302a4082c841020b2c2c082c7f5020b2b1c082c8a705ed007e358801f8ab6007e046801f8032007e3dd801f8582007e2ab801f9746007e006801f858a007e36a801f89f2007e280801f8cc6007e0838ba680332e9400ccba300332ea400cc6b10033003400cc01f0033118c00ccb9f0033156c00cc4d700332ecc00cc1050033299400cc0570033127c00cc08d0033152400cc45300332e9c00cc58b0033155c00cc8610033142c00cc66d003104165d481058d6204160068105803e041622981058ab604162ca81058b1604162ab81059746041614181058be604164a48105820a042e336810b9422180a00fc98f003f0b1400fcba9003f1ac400fc55b003f023400fc00d003f165400fcba3003f11fc00fcb17003f007c085cb9f02171ec4085c0bf021705d4085c05b02170144085c44b02172e74085c40f0da9007e2ad801f9752)) (q (ReplayFast.packedGroup 6 0xbcc058c57b0163081c31440a9974602a600c80a9974a02a605f80a9804602a65d480a98d6202a608d80a9815202c62b280b1822a02c60d280b1825202c625e80b18c7602c602d80b1816204f6497813d8baa04f6335813d838604f6143813d94a204f6588813d882a04f65d9813d8f9e13ca094cba302530454094c1a302532e74094cba502532ec4094c32902530024094c0a902531594094c39d0b59045605481158aca04565d18115803204565d28115801204560e881159762045605f811594f204560f5811580a204565ce81158652045608d8115822a04a62588129895204a61c082f4822b074408acbb1022b2e8c08ac019022b2e9408ac0bf022b29e408ac1eb022b014408acb9d022b0ca408ac11b022b0e7450640a9803202a65d180a9817e02a608d80a9801202a65d280a9804602a60548115835e04560d28115834e04561c281159766045603f811580ae045608a8129897a04a60588129925e04a61cd81298fc604a620c812981b204a62be8129842604a60a881298a2a04a6094813d8676128a08ac019022b2ea408acba3022b2e9408ac6b1022b003408ac10b022b008c08ac0a9022b068c08acb9d022b06bc08ac385022b199c08ac07f022b1e9c08ac785022b069c08acbb3022b02fc08ac11b022b002408ac1a5022b155408ac36b022b112c08acbb1022b210408ac13d022b064c08ac7e3022b077c08ac1d7022b01cc08ac0ef022b03fc08ac9670229064e05f819383ba064e0e9819380e6064e077819381fe064e4b38115822a054209ecbb1027b2e9409ec849027b295c09ec387027b1c7409ecaa3027b04f40c9c9e703271c840c9c09d032504561f38115822a06ae38d81ab81e606ae080845881530064054c0bf015329e4054c4f501530024054c0a903572e8c0d5c019035702fc0d5c11b035712a40d5c4b103570bd40d5cc0503572e940d5cbb1035729e40d5c1eb035701440d5cb9d03570e0419440a9975202a65d180a9801a02a601180a9817e02a600c80a994f202a65d880a9835602a605481b3883a06ce38e81b3899e06ce02881b3973a06ce18e81b396ae2bca0d5cba5035728b40d5ca33035713340d5c4cf03571a743f940a9974602a600c80a994f202a605f80a9974a02a601180a9815206ae5d981ab935a06ae41184ce81530064054cba301530034054c0bf015329e4054c11b01530024054c44b0153133c054c6b101531ca4054c72101532ec4054cba301530064054cba50153008c054c00d01532ea4054c05501530144054c06701532e74054c3ab0153279c054c69d015315f4054cb4f01532a8c054c2cd01530274054c3470153236c054c2f501531f3c054c327092500265d180098032002605f8009975200263588009801a00265d280098f7600260858009974e002608d8009889600260118009801202a60d780a9834602a60d280a98f4e02a61c280a986d602a65ce80a98f0a02a603f80a98caa02a600f80a9816202a61dc80a9820202a605481ab954206ae2aa81ab88b206ae42481ab8cf20e1a054c5130153186422c401f974a007e3d3801f8f0a007e171801f881e007e551803080130064004cba900131ac4004c00d00132e8c004cba500131eec004c10b00132e9c004c0bf0013046c004c44b0013008c004ca790013007c004c009015312f45d84009974a002632880098f760026496800991d600266028009897a002625880098952002617a8009801202a60f580a980aa02a602880a98fea02a646c80a9973a02a645380a985a6181a033c05100cf1fd4033c88900cd007e00c801f94f2007e5d1801f9752007e358801f801a007e5d2801f8f76007e085801f974e007e05f801f803e02a65d880a980b6133a00fc0bf003f2ea400fc6b1003f003400fcba3003f006400fcba5003f1eec00fc10b003f2e9c00fca79003f194400fc023003f23ac00fc50d003f007c054cbb3015326b4054c35b01530e1c054c82301531ddc054c115015309e4054c26d0c05007e006801f8d62007e5d1801f8032007e5d2801f9752007e3dd801f8216007e5d3801f803e02a629c80a98f9e02a60e181e8803f2e8c00fc019003f2e9400fc6b1003f1eec00fc023003f02fc00fcba9003f003400fc10b003f2e9c00fca79003f194400fc8eb003f24b400fc44b003f007c054c54d01530e6c054c0a9035701540d5c05103571fd40d5c8d903572e740d5c8a703570b4c0d5c4cd0d3902a60f68114803f003400fc6b1003f006400fcba5003f02fc00fcba9003f1eec00fc10b003f2e9c00fca79003f13d400fc00d003f2e8c00fc019003f2e9400fc01f01532a8c054c92d015302fc054cba901531ac4054c7bb0153042c054cba7015329e4054c6510153112c054c023015306ac054c71d0153133c054c84701530154054c0510153019c054c0a9173906ae5d181ab803206ae05f81ab801a06ae22581ab975206ae35881ab974a06ae3dd81ab821606ae5d381ab94f206ae32881ab925a06ae00f81ab954606ae01181ab8e4206ae39481ab899e019e5d2806780aa019e028806791b2019e5ce8067813a1a7200fc6b1003f1eec00fc023003f2d5c00fc777003d008e352802380ce008e24f80238032008e00680239752008e35880239746008e01181ab821a06ae11981ab974e06ae0d581b3973e06ce23181b3903e) (q (ReplayFast.packedGroup 6 0x8e1cd80238aaa147200fc44b003f043400fcba5003f2e7c00fc233003f2e9c00fc3fb003f25fc00fcbb1003f043c00fc0d5003f299400fc7bb003f04bc00fc3cb003f0e1400fc849003f19b400fcbb3003f030400fc3eb003f008c00fc08d013500661658019817e00661198019974e006602d801984ce006613981e4801b2e7c006c0bf001b0024006c2cb001b003400cc17500331a9400ccba50033006400fc1af003f068c00fc19d003f069400fcb9d003f1d3c00fc385003f159400fc7bb003f154c0504019817e00660048019859614da006cb9f001b003400cc23300332e9400cc019003f1eec00fc565003f002400fc2cb003f02fc00fcba7003f219400fc01f00db068c036c1a500db2e74036c06d0141042e19484fc81df1674077c4e901df2a8c054c3251765028608a80a183be02860eb80a1895202860a080a1911e02862d380a1884e1772036c0090aa5007e004801f8596007e05f85368033003400ccba50033002400cc2cb00332e7c00cc0bf003308cc00ccba70033219400cc71d0033212400cc66d0033006400fc1af003f068c00fc1a5003f069c00fcb9d003f2ecc00fc01f00db1554036c4e900db0e7428e401f973e007e5d3801f90ca007e532801f870a007e00f806d8e9e01b6060806d87d601b62a9806d8cfe01b6011806d811a026a011cb9f0047048c011c0f307bd00660048019859600665cf8019817e006643280198916006613380198abe00662b080198b92006611180198aaa00663418458801b2e7c006c0bf001b0024006c2cb001b0434006cba5001b003400cc87100330064011c44f0047122c011c26300472e74011c19d00470694011c7d30047008c036c06d01432ecc050c329014326b4050cbb10143208c050c0a1015318ec054c79b015303bc054c0fd0153106c054c191015316a4054c5550153163c302406d8f7601b62b2806d89d201b625c806d8aaa1522011c7bb00471594011ca7100471554011c8910047126c5d940198012154a006cba5001b0434006cb9f001b02fc006c009001b0b2c006c10b001b2e9c006c865001b003400cc44f0033122c00ccb9d003306bc00cc1a50033069c00cc74f00330e1400ccbb30033299400cc18f097100362a98009975200265d180098d62002600680098032002601180098d9a00261ca8009801201b6162806d889e01b65ce806d80da02a65cf80a98e4a02a64c180a9903e02a605880a98d5602a65d380a9801202a616280a9815204a62b2812982fe136a08ac5550bf502c65cf80b193aa1872054c00d01531ac4054cba301530024054c2c5015301b4054cb9f01531c94054c81f0153226c054c2df01530854054c17f062101b600c806d974601b6004806d858a01b6227806d973a01b65d4806d8d6201b6011806d872a01b6006806d8d9a01b605f806d82ea01b6245806d974a01b60d7806d80da02a639280a9903e02a605480b18aca02c635780b18f7602c643a80b18aca02c640f80b1834a02c60ce80b185ae02c62aa80b1816204565d3811584e2045602d8115897a04562ea811585820456551830081531a74054c3850153226c054c985081501b600c806d974a01b6358806d80da02a63dd80a9801202a616280a989160452036cba300db0064036c00900db0b14036c48b00db0694036c19d00db06bc036c0bf00db0034036c17500db112c036cba500db113c036cb9d00db008c036cba900db0bb4036c38500db2ecc036c21500db1244036c64700db10b4036c41900db1c6c036c31500db077c036c01f0fc50026006800997520026358800997460026004806d973e01b6392806d88c601b640f806d8b8a01b6082806d8aca01b632c806d974e01b6336806d974a01b63dd806d80da02a60ce80a9834a02a60548129897a0842054cba3015302c4358406d8d6201b65d1806d803201b6336806d974a01b63dd806d8aca01b653c806d844201b603680a9976202a625e80a9842202a603189ba80db1594036cb9f00db1c94036c0a900db2ecc036c9ad00db0d6c036c3b300db1ddc036c44300db01b4094c275025322440f440a98f7602a62b280a9815204a62588129895204a61c082f481530e74506400982ee00265d18009803200265d28009817e00265d480098d6200260068009801202a639280a988c602a640f80a98b8a02a608280a98aca02a63dd80a98cb202a65d380a98cda02a608d80a9815204a60d28129816204a625e82108163068c058cb9d01631eec058c56501632ec4058c32901630e742d640a9912202a62b280a9974602a600c80a9974a02a635880a98f7602a60e880a9976202a65d380a9817e02a608d80a9839a02a65ce80a9865202a61ce8a0c80130034004cba900131ac4004c009015302a4058cba70163042c058c0b1022b2e8c08ac11502531ef45d84115974604560d18115973a04560d28115833a04562b28115974a045619481158fc62242058cba901632e8c058c01901632e94058c6b10163008c058c39501630034058c6cd01632e9c058c5650163210c058ca7901631f4c058c2b701632054058c89101630744058cbb101631f4c058cba701630784058c1cd016307a4058c05501632e74058c08b01630ca4058c7e30163001c058c4e70163124c058c5c1016324dc058c32701632b24058cac70163047c058c80b0163) (ReplayFast.packedGroup 6 0x58c094c16d02531ed4094c3410a8504560878ba882272e8c089c4b90227042c089c2150227043c5d440d7801a035e00480d78aa6035e5d180d78972035e2cc80d788d2035e5d180d78012035e00680d78aa6035e16580d784ba035e0d280d78f5e035e22780d7973a035e05480d78972035e2d080d78b32035e21380d7974a035e06b802281530024054c00d0153154c054cba3015312e4054c599015311a4054410b8186042e11f810b8c4e042a054c00901530034054c55301532e8c054c2cb01532e94054ca65015312e4054c5a10153109c054c0df0153113c054cb9d01530454054c0cf015302e4054c2eb0153044c054ca79015306bc054c55301530e14054c0a9025319a4094c5dd02532ecc094c4e3025314542b541138012044e00681138596044e2a981139746044e2278113973a044e5d2811394ca044e25c8113811a044e5018113822604a61c78129822a04a605f8129818604a62d0812981de04a61378129974e04a61a181298c9204a637a8bb0822b154c08ac2cb0045044e00481139746044e00681138aa6044e25c81138b42044e07781139752044e4fb81138d9e044e2b78ba6821f27dc30f410b83d2042e1a1822e81df0024077c00d01df154c077cba301df00ac5cf40d7893e035e2ee80d79172035e233854a815304b4054c0a902990236086808d80120236006808d8aa60236165808d97460236227808d973a02365d2808d811a035e06b80ef973e03be05f80ef8c6e03be24580ef92da03be3d780ef8e9e03be0d780ef976203be0778328820b15ac09a40ef974a03be07d80ef8e5a03ba07dc4b901f7011407dc5a101f722e424d40ef974a03be5328384811b2e8c046c009011b0434046c08d01df1c94163408d974a0236004808d859602362a9808d889e02365ce808d821a02365cf808d817e0236245808d92da0236131808d83ba02365d8808d80e602361f6808d922a0236194808d8012023620d808d859602362a9808d821a02360468044801b00345d140d7821a035e392830681630eec058cd7107f902a603f83848143348c050cd250143035c4a1409b8d0a065a046c12d029d0116218804589d21772011c6b304b900365d4800d801a008e0118045902e01162e2804582fe01165d28045801201161658045801a01160118045902e01162e28045814201162278045973a011605880459766011633480458152011610a8045808a02364c1808d858e0236352808d939202363dc808d81de02361e4808d813602364ae808d811a03ee5d880fb875603ee48c80fb897a03ee2a180fb8a8203ee27280fb89be03ee26280fb80aa03ee08180fb8d1203ee12e80fb8d7203ee0d780fb93e21e8a077c00d01df008c077c81701df2e94077c5c501df0024077c2cb01df0854077c0a901df1a94077c0a101df113c077cb9d01df02c4077cbb301df19a4077c48b01df06bc077c19d01df0694077c0c101df137c077c59d01df223c077c8af01df12a4077c0ef01f726b447c40ef976603be1d580ef98ba03be2a180ef90461312060c2150183109c060c5dd0183042c0b040b1815202c600480b1859602c600680b1804602c640b80b18b8a02c605080b1842a02c621880b189d202c62ee80b18cc602c613180b184ba02c604280b1834a02c61ce816081530024054c2cb01530034054c0230153205c054cba501531714054c21501530114054c06d0cb9028600485528137268c04dc9a901371aac058408d93f2023615888f880db1eec4e44023804601b65d5806d801201b60bf82c680472ea4011c00d00472e9c011c02300db1c94036c81f11d9008e00680238e4a008e40f802380da008e0468023838e008e0d28023833a008e011809b974e026e004809b8142026e424809b8b4e026e3b3809b8aaa026e22e809a81430034050c7250143207c050c00901430b2c050c105014305fc186408d80120236165808d801a0236011808d80da02365d2808d834602365ce808d835e023640f808d8e4a02363dd808d833602361e5808d913602365d9808d85be02362d3808d94ca02363d9808d842e023611f811280db0034036c81f00db1c94036c98300db0024036c2cb00db01b4046c48b011b0974046c0c3011b0e4c046c6f3011b2ec4046c055011b12f4046c1c703c101b6011806d8b920022011cba90047008c036c00d00db2e9c036c06d011b0234050c66d0143041416b408d974a02360d1808d973a02360ce808d835e0236004808d85960236213808d884202362ee808d97660236184808d8cd2023658880ee80db00242a94023801a008e40f80238e4a008e4c180238012008e1658023804601b6245806d84ba01b6061806d872601b6379806d976201b602a806d897a01b60e381e0804700242a9400d975200365cf800d80120036165800d801a008e5d5802382ea13c200fc0fb174900665d280198f4600661ae84cc801b2e7c006c0bf001b0024006c2cb001b003400cc3fb0033112c00cc97f0033043400cc17500332ec400cc2330033016c00cc10f00332e9c00cc8650033006400fc1af003f068c00fc1a5003f2e7400fcba5003f007c011c4bd0047008c036c56500db1754036c1c300db09cc036c27d00db19dc036c28700db223c036c38900db0724036c95100db2c440544023974a008e0d28023834e008e5d9802389d2)))) (q (q (ReplayFast.packedGroup 6 0x150c019c17100671454019c16700670594019c90f00671bcc019c3f30067270c019c033069504d65d18135809e04d65d28135972204d60098135903e04d60e3813581a204d600c8135811204d60d78135889e04d60628135834a04d61318135810a04d62aa81358a862242094cb190551034640f80d1802603465c880d18f7603464ef8068818b2e74062c3ab018b0e94062c39d018b2ec4062cbb3018b2624062c649018b2284062ca71018b19a4062c1b1018b1cec062c7a3018b18ac062ca2d018b28cc056c2e90eb9022640f80898012022612e80898172022632b8089976202261d283d8809f254c027cba3009f04d4027cbb3009f013c044c01901132e94044c09b01132e7c044c0bf0113098c044c25d011306bc044c12901132ec4044cb9101130024044c17701130314044c1a701132e74044c565011319a4044c7a30113020c044c089015b2a8c056c0ad01a311b41fa40ad976602b65ce80ad914202b60d780ad973e02b60bb80ad817e02b64ad80ad882e02b620f80ad8ee602b647c80ad922a02b617380ad83be02b602a80ad924e02b62a180ad8c5602b60b880ad846202b63e3851481130024044c177011302fc044c399011311b4044c47101131d94044c0fd0a21020e5cf8083817e020e13180838252020e5d880839766020e0628083973a020e450808384ba020e0d28083810a020e3e980838012020e0bb80838756020e1d4808391f2020e4ad80838c5a020e0128083829e020e3b280838102020e0448083810602b617d80ad846e02b619980ad867202b606880ad88e602b61ee80ad8a2202b63a680ad825a02b608e80ad846a02b613d80ad81ba02b209acba3026b2e7c09ac177026b006409ac0bf026b097409ac1af026b2e9409ac39d026b108c09ac04f026b026c09ac491026b0e1409ac5650b5902b627d8458809f0064027cba5009f026c027cb9f009f02fc027c263009f0974027c1af009f1eec027c385009f01fc027c04f015b2ecc056c1a71745026e5cf809b9746026e538809b9766026e1ce809b94ca026e24f809b817e026e12e809b84c6026e042809b834a026e28e8554809f0024027c177009f02fc027c423009f0e74027c47d009f11b4027c38d009f0554027c3e70455006600c804f9756013e0bf804f8e6a2e8a00cc5570033162c00cc55b00332e4400cc1630033207c00cc019009f0434027c17f009f2e94027c60f009f120c027cba3009f013c04dc2550137026c056cbb3015b04d45d4409b873a16b2027cb91009f0064027cba5009f2e8c027c10d009f05fc027c163009f207c027c895009f07ec027c483009f044c027c60f009f05dc027c593009f1564027c557009f162c027c55b009f0784027c055009f013c04dcbb3013729c404dc4d5013703ac04dc5f3013726bc04dc09b015b030c056c245015b195c056c63d015b2ec4056c0ad03270e940c9c2bd032705c44de409b9746026e35b809a809f2e44027c019009f0024027cba5009f058c027c81f009f120c027c17f009f044c027c10d009f183c027cbff009f164c027c595009f155c027c39d009f013c0c9c49b032711d40c9c13d0d5900660b18019903e00665c880198b2a00662ac80198ab600660048019918600665d98019974a0066009801994e200661cc801989920066236801988e6006643f80198d1a00665d880198cae00660a78019832600661338019835e00663af8019973a00660d88019945a00620c9c0610d05063e4c48bb082eb00240baca7102eb10a426841638b2a058e0048163973e058e0bb8163817e058e08881639722058e2ac81638ab6058e4ec81639766058e5d2816394e2058e2148163829e058e2398163808203420b0c55902c3156c0b0c00902c310a40b0c4730d0500665ce801980322ea2094c00902532e7c094c177025302fc094c92f02530e94094ca6902530fc4094c04b025105061008284827b05c41d74135821a04d604c81358f7e04d60fd813585f204d63bb812f941e065a027c39d009d024e0f4809383c2024e04989be8253107c25641159756045610a865c82272eac089c81f053503ee70683c281df376407a40d181fa034607980d181a20baa06bc68b02a503063bc857e815320bc34e408d9e6218d2004cba300130024046cb95011b2eac046c2150cb90036295860480132e8c004c4b900130304004c0b9001302fc004c0cf0013030c004c0a900131594004c0ef00130024006c2cb001b0034046c553011b2e8c046c44f011b2e74046c08d01af280c06bc5a101af037c06bc59901af042c06bc2eb01af29e406bc41b01af2e9406bc0d701f7145407dc5af01f7177407dc17101f717ec07dc4690e59035e0b680d78ae6035e48780d786862e9a060c0a901831594060c65d01832e8c060c00901830034060c55301830b2c060cba501830974060c1a501831ebc060c0a901831594060c7bb01832244060c5a1020902a600480a9801a02a62a980a9974602a625c80a98b3202a605480c188d20b1a054c0090153035c054c00d0153154c054cba3015302a4060c4b9018302fc060c08d01830b2c060c44f01832e74060c0ef01831cfc060c5a101832e94060c5990183044c060ca79018306bc060c1a501830674060c11501830854060c0fb01832ecc060c0c10253158c094c88f0253137c094cbb10253) (q (ReplayFast.packedGroup 6 0x11f402bc46d00af110402bc43f00af0fc402bcbb100af28dc02bca3300af28b402bcba300af015c081c1930207114c081c84302071594081c103036716b40d9c54303671d340d9c093036701dc0a841938702064e0538193973e064e5d3819381fe064e05a81938cee064e0ec85f6826b012c09ac4bb026b002409ac577026b006409ac2c5026b3b9409acead026b39ac09ac01d026b386409acba5026b2ea409ac9e5026b009c09ace7b026b20ac09ac81d026b2eac09acb91026b420c09acff7026b2e8c09acde7026b04d40c9c0130327044c0c9c81f032701a40c9c233032719640c9c56503271edc0c9c7b9032722540c9d04903272e9c0c9ce85032705940c9c847032715a40c9c39d03270e940c9c1c5032720340c9cbb303273dbc0c9cbb103273cf40c9c37d032720a40c9ca7103272a0c0c9ca33032728b40c9ce0d03270d7c0c9c3e3032721a40c9ce7703271fec0c9c825032710dc0c9c8a9032705540c9ca01032707340c9c615032734f40c9c1fd03271a240c9c163032704640c9c2f30327134c0c9c5b9032723140c9cf67032701640c9cf31032716140c9cdd903273d2c0c9cdef03273d8c0c9c1bb03271bf40c9c04d032716fc0c9ca43032721740c9cf2d03271ffc0c9cffd03273d1c0c9c39106c9058e5528163935e13520aacba502ab0e740aacbb302ab29c40aac3a502ab2ec40aac3ab02ab2e440aacb9d02ab03140aac66902ab19240aac8a102ab1cec0aac57b02ab237c0aac8ef02ab1c540aac19902ab080c2464135803204d65d28135858a04d65d58135809604d65d181358f7a04d65d88135873a04d65d9813594e204d65d48135946604d65168135899a04d65cf8135972204d60aa813580a204d65ce81358cd204d63d181358af604d648f8aee80970064025c2c500972e94025cba900972eac025cb910097012c09ac10d026b05dc09ac233026b2e7c09acba3026b2e9c09ac113026b207c09ac069026b23b409ac565026b225409ac9f7026b04d40b1c01902c70b140b1cbab02c72ea40b1cb9102c7012c0b1c17702c72e7c0b1c81f02c704340b1c89502c727dc0b1cba502c719640b1c45b02c711940b1c39d02c714840b1c78102c72ecc0b1c52702c729c40b1c5f30b49012e00c804b858a012e5d2804b9752012e5d5804b9722012e0b1804b8096064e00981938226064e40f819380d2064e1198193912a064e2b281939746064e336819393ee04d644881358f1a04d62a1813580c62842027c499009f12f4027c04f1375046e08c811b9ae20f02025c01900970b14025cbab00972e44025cba9009704d4025cba50097058c025cbf500970024025cb9f009709dc025c11b0097114c025c56500971eec025c89100970fd4025cba300971e34025c54300970444025c46d009705c4025c5010097012c0c9c42903271454365411b82c6046e004811b973e046e13b811b814e046e00c811b858a046e08d81939756064e5fa8193974e064e07f8193816a064e06a8193925e064e5d881939746064e2158193836a064e0ed819383b2064e4918193924e064e027854282372ecc08dc1630237006408dc2c502372eac08dcb9102372ea408dcba502372fd408dc1930237004c08dc1130237207c08dc2330237183c08dc56502372e8c08dcba702370e0408dc5ad023717dc08dc767023719dc08dc5470235064e0b1819283572e7c0d5cba7035703fc0d5c0b50357075418d41938012064e5d981938846064e2368193973e0fd20b1c13502c700640b1c2c502c72eac0b1cb9102c72ea40b1cba502c70eac0b1c3a502c70e740b1cbb102c72ecc0b1ca8302c7058c0c9c0130327044c0c9c81f032706c40c9c56503272e740c9c19303571f6c0d5c8d7035707f40d5c2a51139064e2b28193839a22420b1c1631745059e243841082cb1c642084163973e058e00c8163873a058e5d98163874a058e5d881638756058e5fa81638856058e31083f482ab00640aacb9f02ab2fd40aac62107e904d600c8135975204d61628135974a04d60048135893e04d6532813594e204d65d98135873a04d623e8135826a05565d581559722055600981558226055640f8155846605562b281559746055644a81558a8a05562fb81558cda05562f58a10826b002409acba5026b29c409acbb3026b2e7c4ec4103881a2ea207dce6b01f70df407dc0fb020739ec081c80d02073834081ce1902070f8c081ce7702071fec081c40302070d7c081c01d02071014081c81d020716e4081c00902073fdc081c60902073764081cdef02073824081c121020739cc081c7ad02071004081c359051103462a1804f80c6155200ccba30033006408a4033801200ce3568033834e00ce5d98033873a11f200ccba50033013c00cc01900670024019cb910067004c019c81f006700cc068c17f01a32ffc068c18301a3120c068c06901a32e8c068c44f01a30224068c65701a32ec4068c3a501a30af4068c4bd01a31504068c06301a305c4068c4c501a30154068c10301a3179c356408984ba02260d78089833a02260d28089818a02262aa80898a862242019cba300670024019cba50067013c019c0130067207c019c1350067195c019cbb100670e94019c0c9006702fc019c0cf0067030c019c01900670224019cb910067071c019c4bd00670344019c5410067) (ReplayFast.packedGroup 6 0x22600c8089859602260c180898906022630780898112026e061809b8726026e379809b9762026e02a809b8932026e45b809b897a18fa011c01900470b2c0114033814600ce02b8033833a00ce0d28033974a00ce00c80338066026e2b2809b8f76026e04d80a5816a029605f80a5814a2e7a05ac057016b068c05ac1af016b2e9405ac0c5016b028c05ac019016b0b2c05acba5016b015c05ac1a3016b2e7405ac74f0105026e2aa809b8a3a026e26f876681070e74041c01901070b2c041c09b010500ce051803380ae00ce0d18033973a00ce5d28033803200ce16580338066008e5cf8023817e008e04d80228067015c019c19d00670694019cba50067028c019c033016b155405ac1a3016b2e7405ac1af016b006405ac2cb016b029405ac023016b127c05ac0c50a3900ce0d18033973a00ce00c8033859600ce53280338066008a051c0190aa5015e00c805780ae028e5d580a382fe0b1a02bcb9100af028c02bc17f00af043402bc01900af0b2c02bc057016b122c05acb9f016b207c05ac41d016b159405ac25d016b030c05ac393016b1bcc05acbb1016b015405ac4bd03c1028e05180b580ae02d600c80b5859602d624580b5973e029606480a5973a029605c80a5819e029606180a5903e02965d280a58012029600c80a5884e029616580a58d5a029647d80a588e202965d880a58756029632b80a58c92029600780a58e3e02961ce80a58bba02965d980a5893e029634680a5849e029610d80a59142029639d80a58e96029642080a5891a029646f80a58d3602960cc87a481470064051c2cb0147097402b40758aca01d65d58075912601a64218ba880af00642a9404f84ce013e0a7804f81fa1c22025c00f0bb9006600c804b858a012e5d2804b9752012e5d5804b9722012e025804f80ae013e009804f8226013e40f804f80d2013e4c4804f8466013e2b2804f9746013e5d8804f974e013e099804e80af015c03ac00900eb012c03ac3f300eb006403ac2c500eb2e9403acba900eb2eac03acb9100eb2e7c03ac17700eb09dc03ac46d00eb000c03ac42300eb0e6403acbb300eb2a9403aca7100eb2a0c03ac2f300eb08145d140578096015e02b807598b601d61d28bb080af0eac02bc04b00af0fcc02bc01900af0b1402bcba500af2ea402bcbab00af2e4402bcbf500af0e9402bc39d00af2ec402bcbb300af262402bc96b00af25e402bca7100af2a0c02bcb9f00af0bcc02bc17700af188402bc9fd00af015c03ac45300eb210c03ac7d100eb2e8c03ac48100eb2e7403ac66900eb228403ac14100eb1e3c03ac83f00eb07fc4cb40578032015e5d480578096015e5d880579312015e4bc805792d6015e03a8057973e015e16280579756015e5c88057974a015e5d9805794e2015e54180578012015e1f9805782ee015e0d4805781c6015e5fa80578c42015e4fe805785e6015e2bb80579dca015e84180579fee015e73580579746015e79e80579d5a015e00e80579c32015e5d280579752015e4f28057804e015e73d80579056015e40e80579d0a015e40680579052015e1af805790d2015e5d380579a7e015e3cf805780b2015e5d9805794e2015e2b480579ede015e5d880578902015e0e28057973a015e255805781de015e6ec80578cd2015e45080578a9e015e70680578282015e46e80579ae2015e6f8805787c6015e6f380578eae015e1a780578376015e73b80578d52015e2df80578ff6015e0b48057904a015e41d8057886e015e19680579e66015e45480579e96015e15980579ed2015e7b280578b0a015e026805790ba015e27680579ffa015e7fd8057836e015e42d805780ae028e3dd80a38f1e028e82480a386ca028e3ff80a382ca028e42480a39622083202bcba500af279402bce1900af1a7402bc4cd00af232402bc2d300af1b6c02bc67d00af101c02bd04900af3fe402bc36500af160402bc7ff00af0d8c02bc30f00af1dec842404b8032012e162804b974a012e5d4804b9756012e5c8804b8096015e25d805780ae028e08680a382ee028e11980a3973e028e5d180a3974e028e08980a3903e028e03480a391da028e2b280a3912a028e05280a381461e32052cba9014b211c052cba5014b2e7c052c81f014b0434052c4bb014b2e44052c465014b0e74052c3a5014b2ecc052cbb1014b29c4052ca83014b058c052ca2d014b0554052ca01014b1854052c1fd014b1a24052c9f7014b1694052c2f3014b1b1c50e40578096015e25d80578032015e1628057974a015e5d480579756015e5c88057826a015e02b80a58026029608980a5903e029603480a5846602962b280a58f1a02965d180a5974e028e2a180a382e2028e03180a38cee028e28081a080af12ec02bc01900af0b1402bcba500af2ea402bcbab00af2e4402bcbf500af002402bcb9f00af09dc02bc05701472ecc051c0a3014b114c052c565014b1eec052c78d014b150c052cba3014b05c4052c063014b1404052c7bd014b1d9c052c515014b2ec4052c331014b08b4052c6cb014b247c42040a3814e028e5cf80a38976028e5d380a381fe028e05a80a38e5e028e5d180a38356028e0ec80a3836a028e068813e80af002402bcb9f00af09dc02bc0a500af028c02bc4bb00af006402bc2c500af2e9402bcba900af2eac02bcb9100af2fd402bc42300af))) (q (ReplayFast.packedGroup 6 0x168407fc0df01ff098c07fc7d301ff190407fc26f01ff1bb407fc191132903e600c80f98b4203e64fb80f994e603e65cf80f98c3e03e635280f981fe2e8a01bc037174503b600280ed8cc22ec2071cbb101c722a4071c32b01c73cf4071cf3301c70bfc071cf4b01c70174071cf690545028e2cd80a388aa150a04dc0190137002404dcb9f01370fd404dc1110137156404dc92b0137028c04dc4ad01371a0c04dc9b1013703e404dc5270c09024e2ac80938012024e5cf809387ea024e04d81a8806f00dc049c10d012705dc049c17f01272e7c049cba50127024c071cba901c70954071c4b901c7154c071c55701c7156c071c2f901c703f4071cba701c71594071c7bb01c70aac071c13b01c7082c071cbb301c70264071c6ad01c71554071c56f0c09024e01b8093974a024e0bf809382ee024e5cf80938032024e5d48093821a024e25c80938aae024e17c8093974e024e43280938212024e2b280938f76024e2aa809382b2050a044c0ef0cc100de5d48037801200de5d280378ab600de1cc803790fe00de5d88037811200de2b280378aa600de01b80938172024e05f80938192024e5cf8093973a024e3ed80938126038e1d580e3873a038e5d980e394e2038e48f80e39142038e2b180e382c2038e2bd80e387e6038e0d880e3859e237a049c009132500de0448037974a00de00480378ab600de1cc803790fe00de5d880378f7200de3db80378f7600de2b28037897200de2a980378aae00de35b8037812600de01b80e38fb6038e0d780e39402038e5ce80e381c603b65d980ed833e03b653880ed8f7e03b634680ed87ae03b645080ed827203b63d180ed8d2203b639c80ed8c5603b641380ed906603b62aa80ed8cc203b607681038a86040e1d581038e76040e46f81038332040e14f81038e3e0c2a071c39d141900de25c8037811200de2b28037974a00de35b8037801200de2ad8037873200de3dd80378aa600de388803783d200de1338037802200de0718037976600de5388037813200de01280378c5a00de0a78037806e040e032810380c2040e1508103977a040e0b0810381221412071c55701c7126c071c13d13e5024e2ac80938ab6024e0048093973e024e1fa809393b2024e088809382ea2eca044cba901130064044c00901132e94044c55b01130e64044c87f01132ec4044c4b90113154c044c1030113038c044c12f011316f4044c81301130854044c6a501130c44044c7db01132524044c2a101130b74044c0890127030c049c0b9012702fc049c6ad01270584049c51b01271624049c0451765022600c80898012022625c80898ada02262ac80898112024e0128093809e024e238809388e6024e1d480938b12024e0498604825f038c097c557025f2e9c097c133025f16cc097c61f025f043c097c66d025f03f40974133842a04ce16b8310821316cc084c71d0213043c20440e38012038e5d280e38ab6038e1cc80e3973e038e071810993b204265388bb282070024081cba50207156c081c39902070064081c4b90207154c081c55902072994081c949020715b4081c10302131ab4084c089009d040e238810388e6040e2968144808b166c022c65f008b10cc022c6e9008b001402240a38ab2028e00480a3973e028e1fa80a38352028a07fcba501ff097407fc1a701ff256404440fd8c3e03f64fb80fd8d5a1482077cb9f01df1ad4077c6910c79038e5cf80e3817e038e1fa80e38112038e49581608107022413340458d5600ce4d787f880473a14011ce6b00470df4011c5cb004739ec011c80d004720a4011c35f00470074011c40500472074011ce0d00470f8c011ce7700471fec011c825004710dc011cf37004720c4011c55900470024011c0b9004710e4011c0c300471e7c011cba70047156c011cff700471824011cdd9004737bc011ce0900470484011ce7300471eb41a940198066006600480198032008e2138023804601162f3804581de01160228083974a020e04180e388b6038e08480e39762038e24c85e2810703bc041cba501072e8c041c0e301070024041c03301070fcc041c0190107109c041c2cb010711b4041c9c301072704041cbb301071a3404140e38032038e2e480458012011600c8045884e011601980458bce011602280e388b6038e08480e39762038e01180e381de038e16580e381c603f62ee80fd974a03f65d180fd8f7603f626f80fd89ca03f62b280fd8d5a03f625380fd833a0972022c0ef008b0064022c009008b109c022c2cb008b038c022cba5008b2e8c022c04501fb2ecc07ec03301fb0fcc07ec46d01fb270407ec68d010503be01180ef8aca03be01980ef803203be21380ef859603be5d580ef830a03be0bf80ef89922e7a071c0190aa503466b880fa818b35c405acf6f01f5008e0198023804602d60bb80b5973e02d662480b582fe02d65d580b59722060a052c43705fd028e49582ea813725845cf40239746008e00480238066008e1f980238032008e213802388e6008e3568023974a008e00480238066008e1f980238032008e16580239382008e2408023973a008e011809b8ac213aa044c1af0f4100ce0198ba280af127c02bc4e900af05e45d94033822a00ce5c880338066015e0bb8057973e015e40f805782fe015e08680578146015e02b8089834a02260d18089974a) (q (ReplayFast.packedGroup 6 0x1365d1804d806e01365c0804d9726013625c804d8ada013616c804d8f3e01360bb804d9a7a01365d3804d8d8a0136066804d87a201361e7804d8b96013673d804d803a0136741804d901a0136202804d903a01360be804d82de0136086804d8fa601362bb804d9fee01362aa804d85ea0136524804d87020136706804d9ede01361f1804d9cee01363fd804d880601361af804d80ea01360f4804d91a20136150804d8a8601362a4804d892e0136008804d88b601360c3804d9762013679e804d8bfe01367ab804d90d20136336804d81220136435804d9126013639e804d977a01363db804d8f72013635c804d85fa01363a3804d9e6a01367a7804d9ece01362c2804d87d201367fe804d90ba013602680c19ec603067a580c19e62030621b80c1904a3ab2027c10d009f2e8c027c4b9009f166c027c457009f1814027c601009f1554027c2970d6d0036004800d8032003601b800d972600365c0800d8aae00365d2800d97460036133800d8fa6003604d800d81f200362a9800d8ab200362ad800d897200362b6800d801a013e2b8804f8b12013e2b7804f9186013e0d4804f974e013e5d9804f85d6013e538804f8006013e030804f80d2013e116804f9752013e15b804f8e7a013e2aa804f86c2013e361804f85e6013e4d7804f8182013e2b2804e81832ecc060cba3018312e4060c1e90183150c060c49701831704060c3ab01832ec4060c89f01831a4c47c404f8032013e5d1804f84ce013e2ac804f8012013e01b804f9702013e5c9804f8972013e2b6804f801a013e2c4804f8352013e175804f9d5a013e2b7804f9d06013e735804f8aae013e70c804f974a013e5d4804f93ca013e013804f9cf6013e406804f9052013e461804f9766013e5d3804f8136013e07c804f8fa6013e2b8804f80d2013e39e804f8d86013e001804f94e2013e2a9804f8ab6013e1b0804f85e6013e4d7804f80c2013e7b7804fa0e2013e841804f82ce013e16c804f9bce013e2bb804f9fee013e10a804f80ea013e772804f8e46013e370804f8da6013e36f804f86be013e6b8804f82a6013e69e804f91ca013e03f804f9156013e3d2804f8c160302006c037001b2e04006c019001b2e8c006c267001b1564006c557001b0024006c4b9001b15b4006c59b001b013c006c22d001b1adc006c683001b00344c9404f8aaa013e302804f88a2013a07cc01901f3155c07ccba301f300dc07ccb8101f32e4c07cc87d01f32e9407cc0f901fb067407ec1a701fb155407ecbb301fb108c07ec38101fb145407ec34701fb15ac07ec86f01fb0cd407ec4570c0903e62ac80f98aae03e601b80f9970203e613380f9813603e640980f9974e03e643280f98ade03e611180f98aaa228a04dcb9f013705dc04d403781fe00de07c803782ee00de5cf803782fe00de0868037806e03f600c80fd974603f621a80fd897203f650180fd976203f61c980fd974a03f608580fd81fa2ea2082cb9f020b0fcc082c105086503fe07c80ff82ee03fe5cf80ff82fe03fe08680ff806e03fe00c80ff974603fe25c80ff84c603fe12e80ff8b4203fe2cc80ff810a03fe5d280ff834a03fe23280ff81fe2ea2082c343020b001450d40ff974603fe25c80ff85f203fe08480ff974e03fe2b280ff8f7603fe3c680ff8ae603fe08380ff82e2150a07ccba901f303e407fc4b9174503e607c80ff819203fe5ce80ff817e03fe5cf80ff803203fe01b80ff974a03fe2cc80ff87de03fe5d880ff8c9203fe2d080ff93ee03fe5d180ff81fe04162b281058f7604160858105825e04160d78104825f02fc097cb9f025f0324097cb9d025f0064097c599025f0fbc097cbb1025f1924097c3f3025f030c097c6f3025f1c7c097c6e9025f1ee4097c7b7025f1eec097c565025f2e8c097c0df025f1bdc097c005025f1684097c571025f29e4097c1e9025f1f4c097c6c9025f1a04097cba7025f06b4097c771025f1da4097c6ab025f24f4097c129025f2ecc097c563025f26bc097c57b025f19bc3cb412982ba04a6105876c82171eec085c56502172e8c085c0c902172e74085c0bf02172e7c085c01902171664085c3ef02172ec4085c64902170fcc085c5a1021721ec085c10b02530994094c55d020b040c0c040ff974603fe07c80ff819203fe5ce80ff817e03fe5cf80ff803203fe00480ff806e03fe5d280ff8b4203fe4fb80ff81fa03fe35280ff842a03fe18880ff8d3a03fe3c280ff81fe04160828129835e04a60d38129870a04a65d9812980fe04a61ce8a20820b0324082cb9d020b02fc082cb9f020b0064082c009020b1664082c3ef020b2ec4082c649020b1684082c571020b02e4082c0df020b1bb4082ca79020b07a4082c27f020b1f4c082c5c1020b17c4082c757020b11c4082c24f127d03fe5d180ff842a03fe18880ff817e03fe5cf80ff902603fe5d382d681f31ea407cc03701f3006407ccba501f3098c07cc25d01f3021407cc1af01f31f4c07cca7301f3168407cc59901f32e7c07cc57101f327dc07cc3ef01f32ec407cc0f901ff159407fc7bb01ff280407fcba301ff2e7407fc1a501ff03fc082cba7020b204c082c73d020b1b0c082c103020b2ecc082c669020b0f5c082c739020b041409441038936040e105857881ff097407fcba301ff069407fc01901ff166407fc3e501ff) (ReplayFast.packedGroup 6 0x20e5d4808388ca020e50580838866020e389808393ca020e2a5808384da020e09380838b6a020e24f80839a46020e7ab808385ea020e1a380839342020e6b880838296020e52a80b481030064040c26701030034040c7770103156c040c55301032e94040c06101031564040c557010300dc040c17701032e7c040c17f01030434040c47f0103127c040c04d01031594040c48301032ea4040c71d0103204c040c5b30103043c040c66d01032e9c040ca0b0b3501865c987f6806f006401bc009006f00dc030c08300c30184040c60d01030034040c77701031684040cba9010327dc0404087873a219a041c4b91745018600680618eee018603080838106021e01b80878032021e0438ba28113098c044c5f50b31021e0ce8087834a021e2cc8087894a021e2aa808788c2021e0bd851c810700dc12e408184c602062cc80818fa602061f28081853a14ea030c42300c32ecc030cb9300c3298c3b9404f8012013e24f804f94e2013e5d9804f8846013e1ce804f9186013e28d804f8b221f7201bc00d006f154c01bc777006f155c01bc55b006f2e8c01bc4b9006f00dc027c061009f06bc027c19d009f068c027cba5009f1554027c04f01032d44040c95b010316ac040c7e301031524040c543010305ec040c47b01030ea4040c4f701030094040c62d0103021c04040619746018601b8061801a01862a980618eee01862ac80618ab60186004806184ce01865d28061809e01865a8806192b60186041806180c2053a041c95b0107217c041c12d029d013e004804f893e013e538804f9766013e211804f873a013e28d804f8bc61472026c549009b06241d74037801a00de2a980378eee00de2ad8037972600de3fb8ba4801b00dc006c019001b0024006cba3001b12e4006c56d001b0034026c0c3009b02e4026c0bf009b0324026c6ad009b1bdc026c6ed009b2e7c026cb9d009b0014026c04d009f10d4027c5a1009f280c027cbb1009f15bc027c649009f2e9c027c813009f0d0c027c6e9009f0434027c6ab009f264c027c51b009f2294027c3ab009f2ecc027c9af009f1fe4027cb41009f23e4027c6691749013600c804d97460136004804d806e01365c0804d897201362b6804d801a013637b804d800a0136064804d973a013605f804d973e013605c804d8dda0136356804d8186013612a804d809a013e0278083821a020e03a80838b12020e2b7808388ea020e5d38083874a020e5d880838c92020e044839280eb02fc03acb9f00eb006403ac39f00eb166c03acbb100eb0fcc1c9404f8032013e2ab804f8ab6013e5cf804f8012013e5d1804f8972013e2b6804f8dda013e4c9804f88e6013e2f2804f8a36013e2c4804f9762013e5d9804f8c0a013e324804f89f2013e295804f808a22d2026c037009b2e4c026c019009b41c4026cb81009b154c026d083009b059c026c00d009b0324026cb9d009b02fc026cd3d009b2e7c026cba3009b12e4026c56d009b033c026c2d9009b379c026c885009b204c026cee5009b2e9c026c1c5009b2ea4026cead009b2e94026ce19009b2794026cd710045003600c800d806e00365c9800d9746003625c800d801a0136015804d886a0136227804d8b4201362cc804d84c6013612e804d973e01365d8804d973a01362b7804d8ad60136042804d974a01360d2804d8c9201365d3804d8a2a01362aa804d902601361c0804d976601360d3804d8aca0136443804d8a860136082804d88c201362328764801b0064006cba3001b00dc006cb81001b2e4c006c55b001b155c006c553001b03e4006c00d009b2e94026c1af009b0674026c1a3009b1554026cb9d009b0134027c10d009f05dc027c17f009f013c03acb9f00eb15bc03ac56b00eb2e9c03ac51500eb01d4041c3810107125c041cbb301072ec4041c66901071f6c041c19f01072284041c3d701070804041c661143501365d1804d801a01360d1804d973a013600c804d8aae013601b804d972601365c0804d833a01362aa804d848201360d7804d801201365d2804d8aa601362ac804d8ab6013625c804d8ada01360268083810603062c480c18ade030646180c1835203065d380c19766030617580c194e203060d380c18cd2030600180c180d203062b280c1910e030624c80c18a8603065d880c1875603063ed80c1833e030645080c187ae030639d80c191f2030631580c18cc2030634c80c18e7203064ad80c191be030635580c1853a026e0cc809b853e0c2a041c4b90107166c041c60501071154041c4510107028c041c51d01071594041c49f010501365d1804d801a013600c804d806e01365c9804d97020136004804d974a013670c804da0e201362a9804da10601360b3804d8ab2013625c804d9bce01362bb804d9fee0136735804d973e013669f804d8f7a01361fa804d93b20136039804d828601360d4804d976601360ea804d9d060136050804d834e01366e7804d8f6e01363dc804d9116013677286be801b0064006c037001b2e4c006cb81001b155c006ce19001b03e4006d071001b154c006d083001b059c006c559001b2e8c006c4b9001b099c006c09b001b2e94006c00d009b0434026c17f009b013c026c571009b15bc026c56b009b0134060c6b701832ea4060c56510890136004804d82fe0136772804d9cd601366f3804d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x414022c6e7008b1a04022c73d008b20f4022c53b008b0434022c71f008b1c8c022c239008b1aac022c1ef008b0534022c867008b146c022c8a5008b2efc022c07f008b0eac022cbb3008b237c022c247008b26bc48340238032008e2a980238aae008e01b80238192008e5ce8023817e008e5cf80238186008e00680239746008e0118045808a01d62b280758c4e01d60418075809a01d65d38075974a01d60448075910e01d603a80c18de6030607780c18ada03062ef80c18dee030624c80ec8113156c044c77701131efc044c5f3010f2ecc043c39d13b9020e02280838f762e92022c023008b379c022cba3008b0064022c553008b420c022c557008b156c022c00d008b1ddc022c037008b02fc022cb9f008b02e4022d071008b0024022cba5008b0184022c087008b2e04022c167008b15b4022c6ad008b1bb4022cba9008b2794022c083008b1bdc022c843008b1b14022c127008b16d4022cf57008b10f4022c04501133a0c044c089018301d4060c89301831624060c17f08e5022600480898d5a022605f80899a7a022606780898172022621c8089821a022644680898a36022677280c4808b0024022c0b9008b0064022c56d008b1bb4022c6ad008b2e8c022c557008b156c022c0bf008b2e7c022c0c3008b050c022c56f008b19dc022c3ef008b01d4022c1e5008b2ec4022c10d008b0154022c0450113146c5d940838012020e00c8083801a020e01b80838172020e06780838eee020e0118083974a020e2ad80838aa6020e03080839752020e2b680838dda020e5d18083848a020e2ab80838192020e5ce8083817e020e5cf80838186020e5d38083809a020e10a80839dca020e04180898cee02260f2808980aa02260a180898ade0226149808987e602261f780898866022603a80898dd2022606d8089976202260968089821a022639180898e6202260a6808990ce02260278089914a022634580898756022634e80898eae022604e88de810f154c043c55b010f0024043c7bf010f060c043c399010f021c5d94023806e008e05f8023973e008e4098023974e008e5d180238aa6008e2ab80238ab6008e00680238eee008e5d2802380c2008e0268023842a008e77280239c32008e04180238cee008e5d18023974e008e0e280239bce008e00c80238aa6008e8418023848a008e0648023973a008e05f80239a7a008e5cf8023819e008e83880238ade008e2b680238522008e16c80239752008e75680238bd2008e4f2802382ce008e6b8802281070034041c7770107156c041c0190107154c041c06101072e8c041cba701070714041ce850107379c041d083010700dc041c0c901072e74041c0bf010734f4041cb9f0107033c041c0b9010710e4041d07101070634041c189010705ec041ca4901073d5c041c51d01070e94041c39d01072ec4041cbb301073dbc041c19f010729c4041c7bf01072d44041cb81010726bc041cd710107059c041c11901f5013634b82aa806f122401bc04d006f00dc041c17f010705dc041cb9f01070034041c01901072e8c041c26301070974041c59901071684041c08501072e94041c1af01070694041c465010722e4041c0830113150c044c54b01131594044c49f011328f4044c587011304b404440839726020e3dd8083821e2ea2026c489009902064218290809b0134040c00d01031ddc040c55b01030064040c55301032e94040c0610103420c040c5590103155c040c009010300dc040c17f01033b94040c177010334f4040cb9f010341c4040cff7010339ac040cba30103379c040c19d01030204041cb810107059c041c5550107020c060c0c101f3159407cc54901f3150c07cc17b01f3119407cc86f0a29030608680c1834e030644980c1976603061c080c18a2a03062b580c190de030622b8780816b155405ac10d016b15bc05ac143016b115c05ac465016b03042984083833a020e2aa80838aee020e0d18083973a020e0d780839c32020e5d280839026020e43e8083974e020e7428083838a020e2b780838286020e1cf808388ca020e2a580839752020e24f80838f4e020e1c28083947a020e6b880838ef2020e33380838b0e020e1e08083825a2742040c04d01030674040c00d01031ddc040c55b0103154c040cba501030184040c557010311fc040c7bf0103127c040cbb301030e74040c54b0aa90136026808189722e8a026c019009b099c026c7d3009b0034026c777009b156c026c553009b2e94026c061009b3864026d083009b1564026c557009b0024026c037009b05fc026cee5009b05dc026cd3d009b2e7c026c10d009b41c4026cff7009b39ac026cba3009b379c026c081009b2e04026c167009b15dc026c083009b2ea4026c0b5009b2e9c026ce83009b210c026c893009b20f4026c565009b1edc026c7b9009b1e4c026c6b7009b1f8c026c04d01f32d4407cc55501f32ecc07cc17b01f3269c07cc49701f326bc07cc43d023502d608680b590ca02d60a180b5816a03e62aa80f988ca030614b8542816b282c0a140838aee020e84180838032020e838808382ce020e13380838fa6020e5d28083806e020e0bf80839dca020e0bb80839a7a020e5cf808397fe020e006808390da020e409808390fa020e5d380839d0a020e0e2808390ca020e0a180838446020e11280838aaa) (ReplayFast.packedGroup 6 0x79401bc89f060100865d880219d5a008670c8021974a00865d4802193ca008601380219cf600864068021905200861af8021803a00864158021903a00863cf80218c1200861e780219c1a00861f180219cee00863fd8021904a008621b80219e6e0086418802180060086538802196a200863fc8021905e008601c80218d3a00862df8021802e00860dd8021804200de1b88dee80470064011c00900470034011c2cb00472e04011cb93004712e4011c56d00471564011c2d90047155c011c577004741c4011d0830047059c011cba500472ea4011c9e500473ab4011c2c500473b94011ce1900472fd4011cff7004739ac011cb9f004734fc011c7bd004705dc011c3f500472764011cbb100473cf4011c3c50047024c011c111004706a4011cbb300473dbc011cb9d00472e9c011c2eb00470284011ca710047184c011c6690047010c011c64b00471d5c011cde700471304011c3b700470bdc011c60b00472324011cd7106cd002e006800b9752002e165800b974a002e5fa800b8032002e011800b8aca002e448800b8f76002e388800b83d2002e5d1800b80aa002e0058037806e013e53c804f8b42013e113804f8fa6013e2b8804f93ee013e5d3804f8d02013e15b804f9026013e3b8804f8ed2013e49b804f8e7a013e094804f927a013e5d9804f9506013e355804f935e013e55784d4806f008c01bc00d006f2e9401bc019006f0b2c01bcba9006f224401bc565006f07a401bc711006f2e8c01bc055006f002c01bcde7006f1eec01bc7b9006f1edc01bc9e5006f3ab401bc2c5006f3b9401bd083006f386401bd071006f002401bcff7006f39ac01bc55b006f155c01bc559006f022401bc037009f0f6c027c3f5009f0fbc027c589009f0b64027cd3d009f1e7c027c03b009f2e9c027ce83009f1b14027c2f9009f0334027c059009f1c7c027c3cf009f35c4027ce0d009f0dc4027c3e3009f37bc027ce77009f06ec027c7fb009f16fc027c825009f10dc027c045009f0264027c0871291011679e80459d5a011600e8045975201164f28045804e011673d80459056011640e8045901a0116414804586be01164348045a09201160b2804582ce01162bb804590b201161e08045887a01161058045817601167b780e280772e8c01dc2ab0077082c01dcbb30077026401dc4f90077028c22c4037801200de0068037974a00de2ad8037873200de00c80378aae00de0118037859600de5d48037912200de2b2803783d200de3888037974600de02a8037801600de0088037858a00de2cd80378ae200de4fb8037828600de5d38037902600de17c8037821a00de38f803790fe00de461803788e600de2368037976200de5d98037875600de04b8037807600de538803789aa00de28c8037935e00de0b080378d5600de0018037888200de40180378cc200de1798037860200de0df8037913e00de46f8037977a00de17e871480170034005cba50017379c005cba300171eec005c7b900171edc005c01900172244005c2cb00172ea4005c9e500173ab4005c2c500173b94005d08300173864005cbf5001741c4005c00900173fdc005ce6b00172e7c005cd3f00171ef4005c17700170fd4005c1f3001729cc005c9d900172ec4005cf3d001726c4005c11100172e74005c55b0017155c005c5590017024c005cbb300170b64005cba700173a0c005ca71001719a4005c4d500172284005c099001726bc005c1610017059c005cd7100170394005c0030017010c005c57700170f04005c00b006f374401bc60b006f1dbc01bc757006f04e401bc625006f18ac01bc3b5006f170c01bc36d0d4d008e5d180238972008e00c8023801a008e1658023974a008e5d48023858a008e01180378c3e00de2d98037821e00de2de80378cda00de2d080378b3600de5d380378ab600de11d80378aae00de14880378cee00de0da803789b200de22b8037832e00de3bb80378be600de030804e80470064011c00d00470b2c011cba500472ea4011cbf500470024011cb9f00471ef4011c17700470fd4011ca7300471c2c011cbb100470f14011c0730047156c011c571004727dc011cb9d00470154011c399004711b4011c3ab00472764011c09300472ecc011c19f004729c4011c61300471354011c8a10047247c011c7bf00470584011c69d004726bc011c57b004720bc011c003004723f4011c2f300472004011c2d1053100365d1800d897200365d1800d806e0036011800d84aa003600c800d8b4200360d7800d8b3200361f9800d8172003606f800d8dda00361f7800d97620036219800d800a00360068045825a011603a8045974e01160648045973a011605f8045973e01163248045818601160228083849e2e9203ac0c900eb2e7403ac0bf00eb2e7c03ac64900eb030c03ac81300eb0d0c03ac6e900eb1aac03ac8a500eb18c403ac10d112d01165d98045824e01160d780458ae6011628a804582f601161ce86868047008c022c00d008b00dc022c0b9008b0064022cba3008b10d4022ca03008b037c022c599008b1684022ca79008b1bdc022c6ed008b1f4c022c005008b04b4022c037008b0324022cb9d008b02fc022cb9f008b2ec4022c649008b033c022c00d008b02e4022c0f1008b15c4022c777008b0024022c56f008b2ea4022cba7008b27dc022c813008b)) (q (ReplayFast.packedGroup 6 0x5e0b3801797ea005e7fb80178042005e36280179086005e066801780b2005e44980179bb2005e38f80178e46005e6f780179ae2005e7048017808e005e09080178f2a005e73980178776005e40380178f32005e412801787fe005e21b80178b7e005e45480179e66005e19580178566005e7a58017879a005e7b480178452005e2dd80179e8e005e79680179e4a005e7918017917e005e465801793e2005e027801794e2005e34e80178f4a005e00b803780fe00de2198037932600de3418037820200da027cf25009f3c8c027c8bf009f2e94027cba9009f232c027c9f1009f3fdc027cbb3009f1124027c423009f1844027c017009f2cbc34e402180320086004802187de008679e8021801a008616280219dca008675680219cd6008600e80219c3200865d28021975200864f28021804e008673d80219056008640e80219bce00860e2802186fa0086706802187c6008673b8021901e0086414802186be00864348021976200861fa80219a7a00861658021801600865c080219726008625c80218ada008616c80218f3e00868418021a0e200862bb802182ce00867fb80219d0a0086010804f8ff6013e412804f886e013e454804f809e0176053805d86420176066805d80b201766ec805d9bde01760dd805d8b7e0176799805d856601761e6805d81620f1a027c009009f264c027c04f00bb0e747b74033803200ce004803387de00ce79e8033801a00ce16280339dca00ce75680339cd600ce00e80339c3200ce5d28033975200ce4f28033804e00ce73d8033905600ce40e80339bce00ce0e2803386fa00ce706803387c600ce73b8033901e00ce414803386be00ce4348033976200ce1fa80339a7a00ce1f98033859600ce0058033970200ce5c98033897200ce2b680338ab200ce16c80338f3e00ce2ad80338aee00ce8388033a10600ce0b380339fee00ce40980339d0a00ce3fd8033904a00ce21b8033915200ce6b880338c1200ce6ec80339bde00ce0dd80338b7e00ce7998033856600ce1e68033878e00ce1dd80338f2a00ce0238033819a00ce6928033824a00ce4e880338dae00ce0198356809f0034027cba9009f2e94027c2cb009f29c4027c361009f0714027cde7009f0064027c009009f0fd4027cd3d009f002c027cb93009f12e4027cb81009f15dc027d071009f420c027c167009f2794027c2c5009f3b94027c433009f264c027c683009f00dc027c777009f049c027cb51009f3d5c027c9af009f04640684037807600de295845880430b14010cee500433ab4010ce6b00433864010cba500432ea4010c9e50043379c010c1c500430df4010ce0d00430f8c010ce7700433a14010c7fb00432094010c4370043009c010ce7b0043203c010c82900430d7c010c01900430024010c4b9004315b4010c2d900431e7c010c57700433fdc010cbb30043108c010c39d00430e04010c51b0043264c010c2ab004319dc010c4410043084c010c21900430a34010c0590043039c010cdd900430b541a8401f8016007e011801f8032007e004801f801a007e165801f9702007e5c9801f8972007e2b6801f8ab2007e16c801f8aae007e2ad801fa106007e838801f82ca007e42c801f82ce007e162801f9752007e2cd801f908a007e4fb801f821a007e440801f8e3e007e391801f8352007e6b8801f85d6007e5d2801f8596007e004801f8032007e5d4801f858a007e25c801f8b36007e422801f821a007e461801f9766007e538801f9dca007e756801f9cd6007e70c801f93ca007e013801f9cf6007e0a1801f9d06007e406801f9052007e1af801f8f3e007e304801f9ede007e5d3801f8d8a007e2b8801f8aee007e00e801f9056007e40e801f97ea007e7fb801f9bce007e1e7801f9c1a007e1f1801f9cee007e3fd801f904a007e21b801f9e6e007e418801f803e008643f802192b600860a3802196a2008601080379a7a00de066803786e200de6f78037837600de2df80379e6600de17f80379ea200de15980379eb200de7ab803780ba00de1e6803791d200de1df808e80430434010c9d30043016c010c6e10043010c010c73d004302a401a401f9bce007e5d2801f94e2007e5d3801f8d8a007e741801f8aee007e7fb801f8042007e69e801f8dde007a010cead00433864010cba500432ea4010c9e50043009c010ce7b00432034010c82900430d7c010c79f00431824010c3cf00433834010c3e3004339dc010c7fb00432094010c43700432ec4010c8a900430074010c82b00432074010cf37004320c4010c0cd00430dc4010cdef004306ec010c5bf0043038c010cf33004307d4010c1f700431de4010c2b300430efc010c69d0043005c1a4401f9752007e5d2801f94e2007e1b0801f8006007e5d8801f8cc2007e756801f9c32007e4f2801f804e007e73d801f9d06007e406801f9052007e1af801f803a007e415801f903a007e3cf801f8c12007e6f3801f879e007e706801f87c6007e73b801f8ff6007e412801f886e007e79b801f9062007e086801f974e007e2bb801f9fee007e370801f8dd6007e39e801f9006007e010801f92b6007e360801f935e007e239801f8072007e179801f8886007e2df801f806e007e482801f9182007e45d801f8376007e00f804f9bde013e332804f877e376201bcbb1006f019c01bc8d7006f) (q (ReplayFast.packedGroup 6 0x7e2ab801f8042007e741801f901a007e414801f86be007e001801f87de007e5d8801f9bce007e2b6801f8ab2007e16c801f8f3e007e1fa801f80b2007e1e7801f9c1a007e1f1801f9cee007e3fd801f904a007e21b801f9152007e00e801f9056007e40e801f9e7a007e434801f8702007e21e801e80070024001c01900070034001c2cb00072ea4001c00b00072e4c001cb810007005c001c56500072e94001c89100072e8c001c55b0007155c001c021000715b4001c55900070b64001c1e900071c44001cde70007221c001c873000721f4001d0710007420c001c16700070b14001cee500073fdc001ce6b0007230c001c1a90007166c001cbb300070bac001c571000729c4001c3610007000c011c023006f00cc01bc3a5006f233c24c4033974e00ce36280339d0600ce3cf8033974a00ce5d1803380aa00ce6f380338f7200ce3db8033912200ce2b28033975200ce4f280339d5a00ce70c8033806600de0f98037807e00de69e80378d7200de02c8037819a00de1e780379ae200de706803786e200de1f180379bde00de73b8037837600de3fd80378b7e00de4128037886e0112019cbb100671984019cba500672ecc019ca7100672e9c019cba300671594019cb9d006719a4019c8a1006700cc01bc6ab006f0bcc01bc803006f1cf401bc301006f06e401bc757006f155401bc7a3006f18ac01bc543006f20b401bc3ab006f1cec01bc09b11bd00ce4d780338d321fe2011c0190047166c011c57100470024011c56d004706a4011c2eb0047230c011cf6f00470b14011cee500473ab4011ce6b00473864011cba500472ea4011c9e50047009c011ce7b00473a0c011c80d004720a4011c35f00470b64011c79f004715dc011c01d004720ac011c81d00472fd4011cff700472e7c011cd3f00471ef4011c3c500470444011c8fd00470284011c05900473cf4011c0430047200c011c3cf004721a4011c3b7004706e4011c1cb00473834011c37500471554011c3e3004737bc011c549004739dc011c1bb0047061c011c7fb004716fc011cf570047209405240218ade0086026803a802f005c5d1401f801a007e162801f9dca007e756801f9cd6007e70c801f974a007e5d4801f93ca007e1be801f9c1a007e1f1801f9cee007e3fd801f904a007e21b801f8f3e007e69e801f973e007e004801f8596007e5c0801f8aee007e5c9801f8032007e838801fa106007e0b3801f9fee007e1ce801f8826007e190801f80b2007e066801f9bb2007e6f7801f8376007e2df801f9e66007e159801f879a007e1e3801f8776007e3ca801f9ae2011a00bc00d002f0b2c00bc00b002f2e4c00bc019002f41c400bd083002f2e0400bc167002f2ea400bc2c5002f12e400bc56d002f005c00fca79003f00ac00fc435003f166400fc5a1003f1f4c00fcb9f003f34f400fcbb1003f3cf400fc3e5003f15c400fc845003f27dc00fc56f003f043400fc881003f1c7c00fc723003f2e9c00fce83003f1cf400fc6c5003f1af400fcde7003f0b1400fcee5003f3ab400fce6b003f007400fce19003f2e9400fcba9003f279400fc027003f39ec00fc82b003f207400fc80d003f20a400fc35f003f21a400fc2d9003f1e7c00fcd71003f182400fc0cd003f0dc400fc0f5003f383400fc3e3003f39dc00fc7fb003f209400fc437003f22a400fc32b003f002400fc577003f2fd400fcff7003f37bc00fc1bb003f16fc00fcf33003f0acc00fcf4b003f0f3400fcf69003f08a400fc3c7003f3d1c00fc3bb003f3cb400fc795003f3c9400fcf23003f232400fc047003f03dc00fc8bf0041005e00c80178012005e00f801787de005e79e80179762005e1fa80179a7a005e00580178046005e00680178596005e5c080179726005e25c80178ada005e2ac801785b2005e3cf80178aee005e8388017a106005e0b38017858a005e77280179d5a005e7358017803a005e70c8017974a005e5d4801793ca005e01380179cf6005e4158017903a005e5fa80179fee005e6f38017802e00ce5d380339d0600ce3628033902600ce4218033901a00ce066803380b200ce4498033905200ce1e78033821a00ce38f80338e4600ce1af80339c1a00ce6b8803390d200ce1f1803386e200ce73b80339bde00ce3fd8033837600ce41280338b7e00ce21b80339e6600ce4548033856600ce7a58033865600ce1e680339ed200ce1148033878e00ce7a38033877600ce79680338f2a00ce79280339e4600ce4648033808e00ce07b8033917e00ce46580218fae00861df8021809e00864f88021927a008633287a4802f006400bc01f002f162400bc00b002f008c00bc557002f003400bc23b002f2e4c00bc4b9002f2e0400bcba9002f0b1400bc033002f005c010c10d004302d4010c893004306d4010c66d0101005e00580178046005e00f80178066005e00c80178012005e1f780179e7a005e0068017858a005e77280179d5a005e7358017803a005e70c8017974a005e5d4801793ca005e01380179cf6005e4158017903a005e6f38017838a005e1be80179c1a005e1f180179cee005e40780179052005e1af801790d2005e5d8801787ea005e69e80178b12005e16580179702005e5c980178972005e2b680178ab2005e16c80178f3e005e2ab80178476005e2ad80178aee005e8388017a106) (ReplayFast.packedGroup 6 0x1163dd8045808a01361c2804d89fe013603f804d976601361ce8a20808b000c022c015008b00cc022c7ef008b2ea4022ca65008b1eec022cb93008b0eb4022c8210f4d00ce5d18033800600ce5d480338f7600ce25c8033954e00ce2ad8033972600ce2d0803393ee0ae2004c15300130534004c95b0013258c004c4230013105c004c0090067032c5ce4023804600ce019804587ea2e7a01fc5cf0bc100ee3868ba680672e8c019c2c500672e4c019c7bb0067000c019c81900672ea4019c10f0067094c019c2cb00670a6c019c4b90b4100c6162851680472e8c011c03100472ec4011c023006718ec019cba9006700c4019cbb10067130c01940378c8a08f2018c031006f12e401bcba900671eec019cb9300670b14019c10f0067166c019c5a50067175c0894031800600c60118031973e00c605e8031973a00c63a880318f7600c63098031976600c64ec80318f7600c60018031804600c65cf8031817a00c65ce80318ea200c653280318c2e00c65c98031897200c60198031817e00c64b68031806200de5d38037975200de162837680632ea4018c031006f0b8c01bc3f70add00ce40d803384a61662011c7bb00472e4c011c00300472ff4011c42500472064011c177173d007e24a8ba680331be400ccc3f0c79005e2ad8017954e1662006c9af0255002e15a86a080072e8c001c003022900265d980098cd224d2001c01900070034001c2c500072ea4001c0030013092c004c0090017005c005c10d001705dc005cb9f00172114005c00b17450076421880880130034004c0030013092c004c1af00130b14004cee500133ab4004ce6b00130074004ce1900132e94004cba900132794004c027001339ec004c82b00132074004c2cb0013420c004c019001341c4004c009003f3fdc00fc565003f280400fc891003f1eec00fcb9d003f29cc00fc0df003f166400fc5a1003f2e8c00fcde7003f2e7c00fcd3d003f0fcc00fc3e5003f0fbc00fc571003f27dc00fc1a5003f040c00fc2d9003f2ec400fcf3d003f2ecc00fcf6f003f1e7c00fc7db003f29c400fc669003f228400fc139003f1e8c00fc625003f080400fc62b003f1a6400fcd71003f182400fc3cf003f383400fc3e3003f39dc00fc80f003f20a400fc35f003f21a400fc56f003f2e9c00fce83003f1b1400fc7fb003f04dc00fc825003f0dc400fc437003f37bc00fc1bb003f16fc00fc01f00472e04011c165004715dc011c03910b1007e5d3801f8d8a007e409801f9d06007e6b8801f8d32007e538801f9762007e6f3801f9746007e3dc801f8f6e007e3dd801f8aca007e5d4801f9dca007e841801f9506007e17c801f8e72007e355801f8e3e007e38a801f9006007e0a4801f938a011200bcba3002f003400bc003002f092c00bcba9002f2e9400bc2c5002f006400bc009002f067400bc1a5002f069c00bcbb3002f108c00bc017003f2e9c00fc01f00470fd4011cb9f004716f4011cb9300471294011c39d0af9007e1ce846c802f000c00bc00d002f092c00bc019002f15bc00bc4b90b41002e25c85a080070034001cba900070b14001cee500070b2c001d08300072e94001cbf500070064001d07100070024001cff7000739ac001c00b00072e4c001cb810007005c001c56500072244001c87d000721cc001c88700072e8c001c711000707a4001c56d00070154001c003003f00ac00fc435003f280c00fca79003f166400fc5a1003f089c00fcb9f003f2ec400fc1fd003f1f4c00fc08b003f0f9400fc571003f0adc00fc5c1003f0b6400fc129003f001c00fca6b003f2ecc00fc555003f227c00fc543003f0eac00fc8d7003f0afc00fc3610065000e0068003974a000e00c8003802e000e44880038012000e16580038016000e5c080039746000e2b680039bce000e2b280038aee000e5c98003a0e2000e841800382ce000e16280039dca000e75680039cd6000e00e80039c32000e5d4800393ca000e01380039cf6000e4158003903a000e7fb80038ab6000e2ab80038ab2000e16c80038f3e000e0108003974e000e7418003901a000e414800386be000e001801f82ee007e5cf801f9a7a007e6b8801f8d8a007e02c801f819a007e1b8801f879e007e6f7801f9c1a007e0dd801f87c6007e2df801f9cee007e3fd801f904a007e21b801f9e6e007e799801f9062007e7a8801f8566007e1e6801f878e007e1dd801f8f2a007e023801f887a007e1c0801f89f2007e7b7801f8a92007e28182fe80070024001c01900070034001c2cb00072ea4001c00b00072e4c001cb810007005c001c56500072e94001c89100072e8c001c55b0007155c001c02100073a0c001cba7000715b4001c55900070b64001c71100070154001c1e90007379c001c887000721cc001c7b900071edc001c87d000715dc001d0710007420c001c16700072794001c2c500073b94001cff7000739ac001c003003f0fcc00fc3f5003f0fbc00fc1fd003f2e7c00fcd3d003f1a2400fc6c5003f1af400fc6b9003f007c011cbb300473dbc011ca7100470d84011c33d004700cc011cd71004703ec011c7fd1ba1007e006801f858a007e772801f9d5a007e735801f9c32007e5d2801f9752007e4f2801f804e007e73d801f8032007e165801f8016007e5c9801f802e007e2b2801f9122007e5d1801f8ab6)))) (q (q (ReplayFast.packedGroup 6 0xa6168802985c200a60f28029908a00a602a8029821a00a60fc802991b200a646d8029976600a61d58029864e00a603e8029932600a601e804c8023000c008cb9f00230054008cba300230fcc008c3ef00232ec4008c07500232064008c7c100231fbc008c75100232e74008c0c90023210c008c399002319c4008c02900230044018c56500631e74018c7db00632d3c018cb5700630ab4018c043043d004600180118ce200460d78011903200460048011875a004631c80118faa004618880118c5a00460f4801185420046008803185b600c616e84c68053000c014c01500532064014c7c100531fbc014c753005306bc014c843005300c4014c25300530adc014c565005316342d040279702009e52b80279092009e04c8027893e009e4c78027875a009e5d98027873a1e32010cb9f00432e94010c00300430024010c01500432e8c010c3f300430fbc010cbb1004301d4010cba7004301e4010d07100430f94010c3db00430b64010c8190043420c010c56f00431684010c4af00430924010c25b00430964010c021004f1594013c215004f00bc013c165004f059c013c859004f00a4013c0270073043401cc0b50073017c01cc1b50a51009e5d3802787e6009e6f380279746009e5cf80279032009e0138039976600e61ce8039870200e633b803983ca00e60378878804f0854013cee5004f2e7c013c819004f1594013cba7004f0714013ce19004f0fcc013cbb1004f019c013c79f004f2794013cd3d004f00dc013c00d004f0494013c059004f0334013cdd9004f37bc013ce09004f0484013c02700731be401cc2970c45009e79e802793ca009e70c8027804e00e65d38039838a00e61be80399c1a00e61f180399cfa00e61e980399d0a00e64068039880a00e640e80399cf200e63fd8039880600e61af803990d200e653880398aee00e65d880399fee00e638f803990ee00e66b88039865e00e602380399ede00e63ca8039877600e673a80398f5a00e62008039886e00e64548039865600e6756803987fe00e62df803981c600e601c80818ef202063e580818f4e020679e8081976202067568081856e02061ff8081890a02062df808191920232014c5650053000c014c8190053060c014c39900530eb4014c2af005300a40a74079800601e612980798b4215ba03acb9f00eb206403ac00100eb294c03ac6f300eb1f6c03ac56500eb0854422406f974e01be209806f81d20a4a021cb9f00870fcc021c3ef00871ba4021cbb100870034355403581d600d60b182f2805b2e7c016c05f005b014c0c7401b9746006e1fa801b82ee006e0d4801b8006006e0d7801b8ea2006e027801b973a006e109801b8432006e028801b822e006e299801b803600b601a802d872e00b6263802d8c8600b653e802c806b2e7401ac177006b09dc01ac46f006b010c01ac43f006b131c01a404d80fa0136211804d821a0132036cba300db2e7c036c81900db22340364045896e01165ff8064803b002400ec423003b0e7400ec8c3003b11d400ec10d003b17ac00ec045003901b602f87d480cf2e7c033c64f00cf1c8c3794065892e01961d889bc80c30534030c58700c3105c065405d80de017600d84c6809f2e8c027c1af009f1d44027c7f311a10136209804d81960542022c565093500de5ce80378ea200de33483d680671594019c215021d00260048ba4804b2e7c012c96d004b095c250401f8ae2007e2b7801f8e7a007e511801e803300645cf400b9766002e4d3800b80162d6a004c00300130024012cba3004b12e433a40098f7600265c9800983060022011cb9f00471bcc011c195004705cc011c9690047280c011c209004713bc50b40099746002600480238066008e0128023973e008e05e8023817e008e5c980238f8a008e5ce80238006008e3a88023804600de53280378f7600de316803780fe0e12012c023004b2e4c012c025006f066c01bc725006f1aec01bc66d006f0854188402580060096004802580660096011802594ca00963dd8025972600963e2802588e6009625c80259752009601b8025835e00963a88025973a0096022802588da00962398025812e00960648024808b11cc022c3ad008b145c022c10f008b19b4022cba7008b06a4022c43b008b050c022c0cb008b044c022c5a5008b053c022c551015500de01b804580fe0e1201bc003006f18b401bc14d006f096c01bc12306e5009625c8025829e009601280378c5a00de032803780f200de10a8037889a00de4688037862200de048876080132e8c004c009006f0fd45cf4009975200260118009972600260048037833600de392803780da00de5d38037842a136a004c00300132ea4004c0330013008c004ca6500131eec004cb9300131f14004c04500131d4c004c75100132e74004c009006f013401bc89b006f1c7c01bc723006f00dc027c0c90c5900de1f78037976200de03f803780fa00de2838037976600de3c18037899a00de04e8037924600de51580378cfa00de01b8908809b19b4026c215062100260018009808a00263a88009973a00261f78009976200261ed8009806600265c980098f8a00265d480098046002653280098f7600261d680098a7a002628b8009821e0026336800980520026478800880531eac0144045806601165c980458f8a0116011804594ca) (q (ReplayFast.packedGroup 6 0x4c00ecba5003b29c400ec037003b07cc0bc401385960042007c00d001f0044007c427001f2e7c007c553001f003c009c48300270b2c009c013003b012c00ec1c71745004e2b28056801f2e8c007c00f00270044009c00900272e7c009c00300272e94009c4890027262c009cbb300270034009c0150027154c009c4270027004c00ec7ef003b1f4c00ec01d003f00dc00fcbb1003f0fbc00fc0650b490076064801d834609a2009c01100270024009cb9f0027000c009cba500271224009c98b00272ecc009c0150027154c009caa70027004c00ec037002f2ec400bc3ef002f01142d140138006004e24480138706004e5d380138026005e086801782fe005e2cb8ba880270044009cb390027000c009caa70027003c009c4890027154c009c42700271834009c01b00271c3c009c713002d003e1658010801b000c006cba5001b1d44006cba3001b2e74006c00d001f2064007c653001f2e7c007c17701790036001800d974a00363a8800d973a00365d1800d80220036213800d803e0036006800f82ee003e1fa800f817e003e027800f80a2003e1e2800f88da003e239800f8426003e0e3800f8a66003e08b800f872e003e02e82f0801b0044006c553001b003c006cba3001b0034009c56500270854009c02f175100365d2800d80120036008800d884e00365cf800d800600365d1800d8972003600f800d803a00365d9800d801e003600a800d8ea200365ce800d8ea60036009800d835e0036014800d89be0036272800d8c3600365d3800d90a20036338800d90fe00365d8800d801a009a014cb9f00532e8c014c04b00530784014c02d0053017c014c3f30b31003e008800f8aa6003e5cf800f803e003e5d1800f8022003e213800f8052003e0e3800f855e003e025800f801e00c629280318c0600c60198ba88053000c014cb9f00530054014c01f00530024014cba500532e8c014c4b900531d44014cb9d005306bc014c0110053109c014c0210053137c014c4e50053186c014cba7005300a4018c10d006305fc018c2f9175100a60018029974a00a60088029801200a62138029835e00a600980298ea200a65ce8029803e00a65cf8029802a00a6010802989be00a65d18029897200a627280298c3600a600e8029976600a63a9802990fe00a65d88029801a009e5d380279752009e28c80278f82009e4218027848607a2010cb9f00432e8c010c4b900431774010c04b00431524010c5df00432344010c02d0b41007e1658010803b262c00ec4e9003b012c0e3401b829e006e5ea806080271fac00140118022004e5d184b88023000c008c011002705dc009c0bf0027004c00dcb91003729cc00dc70b00370fd400dc9d90037156400dc2590037094c00dc571003719cc00dc56d003706a400dc67500372ecc00dcba700370bac00dcba5003729c400dc0690037007c00dc0210037007400dc1110037034c00dc0410037006c06b401d802600765c8801d802200761fa801d974a007600e8ba880432e8c010c1cd0043013c010c8d1004312745ce401f8006007e00a801f8fc2007e47e873c80272e94009c01100272e8c009c1770027000c009c3f500272764009c01700272ecc009c399002729c4009c7bf002729a4009ca5900272ec4009c01f0027004c010c07300431204010c9fd00432e74010c751004319a4010c8a100431cec010c62b00430804010c0c700430b94010c03500430a64010c841004308c42cf40138006004e40d80139746004e00a80138026008601b8021838e073200fc011003f0fd400fc177003f11cc00fc0bf003f000c00fca73003f156400fc253003f053c00fcba9003f03cc00fc01d022100465d48011974600465d28011800600465cf80119032004600a801180120046008801f802e007e013801f803a007e5c8801f8026007e1cc801f838e007e00f8021846600863e08021939200860bf8021899200863f7802180be00860d78710803f2e9c00fc56f003f23b400fc5a5003f155c00fc08912190076001801d903200765d1801d802e007600a801d8b3600762cc801d828600762b8801d93ee00762ab801d84b200765d3801d807600763e0801d8fde00763a8801d8ea600765ce801d86020076226801d83ca007610a801d80a6007600e801f9762007e5d9801f94e2007e006801f86c2007a008cba300232e94008c00300232e7c008c81900230054008c3f300230fbc008cbb100230044010cb910043004c010c6f30043071c3ed4011800600465cf8011903200465d28011974600460048011802a00461f9801187de00465d8801180ea00460138011804200463e08011908600463f78011835e00463a88011973a00460648011802200a60368029805200c60188039976600e603e8039815e00e602f80398e22224a018c7c100631fbc018c753006306bc018c3ef00632ec4018cba300632e7c018ca7100630034018c3610063010c018c6ab0063007c018c9fd00631684018c4af006314a4018c30100632904018c281006306d4018c67700631414018c53100631554018c17b006311542a54029800600a600a8029903200a63f780298ea200a65ce80298ea600a60d78029974600a61f78029976200a61ed802987e600a6129802980f200a615b80298b4200a624280298ae200a62c68029807600a62e080298aca) (ReplayFast.packedGroup 6 0x560058015800a00565d28015809e005605f8015805200565ca8015877a00565d18015897200563e080158fde00560e68015802a00965ce8025804a00b634f802d976200b615b802d8c5a00b60a8802d865200b6126802d944a00b6270802d83d200b6003811e80470024011c00b00470014011c01f00470064011c0bf00472e54011c00f00470ef4011cba30047018c011c4b90047008c016c171005b140408340238052008e16080238bb618b2010cba3004312e4010c44d00430144010c1c3004306d4010c06b0043223c010c171058100665d48019800600660048019801600665d180198972006600f8019801e006600c8021974a00860278021800a00865ca8021877a00863e080218fde00860e68021802a00865ce8021804a00865d8802191fe0ca2003c1cb000f001c49b40198016006600f8019974a006605f8019974e00660028019972a00660078019877a0066010801989b6006644a80198e4a006631680198032008e011811080432e8c010c4b900432e9c010c56f0043000c010c2530043008c2d2400f801e00864218ba8801f007c007c00f004300845d44029893e00a64ad80298bb21bea010c00300430024010c00b00430014010cba50043013c010c49f004319b4010cba3004312e4010cb95004327dc010c849004300a4010c021005b2e74016c02d005f2ecc017c583064900b62738a1080530b04014c5cd0c05009e3a18ba2801f2ea4007c009001f2e8c007c4b9001f1504007c005001f27dc007c023001f003c2d2402387ea002a010cba3004312e4010c1cd0015007e5d1801f8016007e001801f8ab6007e553802a803b047449c401b84d6126a00cc0e10033035400cc42f0033259c12f40178cb60baa009c249051d00465ce80118d2a00463f78011841e18ba007cb95001f1174007c521001f1724044400d84d60c8a005c00500172e7c005c72500172e54005c00b001b071c5d1400b80160036002800d973e0036392800d8006003600a800d80120036244800d801a003e4c1800f8aa6280a006cba3001b2e7c006c6f3001b017c006c8d1001b1f6c006c00d001f0e945d8400b9746002e5d2800b800a002e5cf800b8e4a002e001800b802a002e5ca800b8012002e244800b8016003e26b800f9766003e007801187f600464c080119762004600880138736004e5ce801393ba004e3a880138b62004e01187ee801f0014007cb95001f000c007c4d7001f2ecc007cb9f001f0024007c489001f2e8c007c725001f0054007c6f3001f017c007c8d1001f0034007c39b001d00465d8801180a6004618b83448017000c005c00500170024005cb9f00170054005c72500171224005caa70017156c005cba300172e7c005c00b00231664008c05f00232344008c4670019003e3ed8bb0801b1504006c543001b056c31f400b87f6002e4c0800b936e1662002c003000b0014005cba3001712e433a400580160016008800597220016002800d87ea00365d1800d89721bfa002c011000b154c002c005001b1594006cb9f001b1224006c00d001f002c007cb81001f0044007cb91001f109c007cba3001f0854007c00f00271734009c013002f043400bc131002f115c2cc40138022004e00580139722004e5d280138006004e5cf80138912004e5d180138e2e004e5d38013884e004e0068013802a004e00280138aca004e10a8013801e004e27480139766004e29a80139666004e43f80138c1a004e5d8801388da004e4c98013806e004e1f28013816e004e14e870e801f012c007cba9001f21142d04005802200162a98005801200162448005801600165c88005802e00165d18005802200160048005974a00160018005973e00162448005931600165d98005802a00160068005801600165a18005806e00163bf8005802200160048005974a00160018005973e00162448005931600165d98005801600165a18005968e00160958005802a00160098005821a001600c8005884e00160068005801e0016272800589be001601b80058c3600165d380058d560016002801b9722006e0d7801b8ea2006e37f801b9746006e0be801b82de006e086801b8542006e001801b973e006e00a801b87e6006e1ed801b88ca006e219801b80be006e065801b8a86006e0f3801b8a1606f2007cb9f001f1224007c98b001f2ecc007c9bd001f003c00dc0371761004e00880138012004e5d280138006004e5cf80138912004e4c580139766004e00a8013801a004e00580139666004e5c88013884e004e43f80138c1a004e5d88013806e004e007801389be004e27280138c36004e5d380138036004e38780138e261662007cba3001f1524007c5c70041003616580108017000c005c00b001b2e8c006c4b90ce9002e008800b8aa6002e008800b801e002e0bb800b93b2002e5d9800b974a002e538800b884e002e00e800b8e6e002e009800b87ea002e236800b8756002e25f800b9762002e006800b8006002e00f800b817e002e5d1800b8056002e05e800b8c42002e19f800b973a002e4fe800b818e002e450800b8e76002e34a800b8d3e002e00580278c56009e17980278532009e5168027815a1e8a00fc003003f2a9c00fc02b17450076165801080270044009c00f002705dc009c9d900272ecc009c4bf00272ec4009c00d0027000c009c0150027))) (q (ReplayFast.packedGroup 5 0x1e0098007802a001e2748007972a001e03e800789ce001e27080078936001e262800793fa001e0088007839e001e024800796ae001e1738007984a001e3f180078036001e00b8007800e2ea200bc0d9002d001e5d18007854e001e2d68007800e07a200bcba3002f19dc00bc2ab002f15bc00bc2ef002f021414a4015893e00565d280159746005625c8015972a00565d9801589ae00564d680158ba60056411801583c200560f1801580e20056447801582da00561fa85a480270024009c00b00270014009c00f00270034009cba500270004009cb9500272e9c009c02100272e74009cba700272e8c009c4b9002715bc009c017002701ec009c49b00271424009c0150025005e5d980178652005e26b80179762005e2e9801787f21692006cba3001b002c006c009001b005c006c0bf001b0014006cb95001b120c006c565001b0854006c157001b0eb4006c001001b003400cc5171751003625c800d974e003606e800d8ade003600c800d81b20036006801d974a00765d9801d935a0076538801d87ea007641186208033132c2fc40178012005e0058017974a005e5d180178972005e00280178032005e5ce801791fe005e5d180178652005e45b8bb080272e8c009c4b900272e9c009c369002713e4009c56f0027004c00bc5a5002f0bbc00bc01702bd00665d180198972073200ac3f9002b2ec400ac3e1002b0fb400acba3002b12e400acba7002b0da400ac027002b2e7400ac329002b062c00a40139746004e25c8013974e004e1b480138006004e27c80138ade004e2d28013802600660af801981b2005e02d801784d6159a00ac077002b2e9c00ac50b002b09ac00ac56f002b1d0400ac16b002b007400b400f8ab6003e5d1800f8016003e001800f954e00aa000cba30003002c000c00500032e54000c00f00031594000c48300030abc000c21500030eb4000c0150003127c000c5250003000400cc0bf003300a400cc62d00332ea400cc03f003327dc19b4001801e00060028001972a00065d18001838e00060008002802b001400acb95002b2e8c00ac00f002b085400ac565002b0eb400ac0150033210c5d44015975200565d38015974600560018015801e005610a8015800a00562b2801582ae00565ca8015890600560058015974a005605f801592da00565d88015875a005610c8015842600561578015897200564fb8015909200563478015813e005600a8019973a00663a88019865200663098019802e00661f68019885a00662d280198222006604a8150802b014400ac0b3002b193405e400f803e003e0078015803200560118015975200565d380158006) (q (ReplayFast.packedGroup 2 0x1625c86748003002c000c00500032e54000c00300032e8c000c001000f0034003c49f000f2e94003c0bf000f001c004c5650013120c004c21500131ccc004c1570039001e0078007800a001e0068007893e001e00480078006001e00580078002001e03f80079746001e25c8007949a001e5d28007809e) (ReplayFast.packedGroup 1 0xba100030004001cbab0007000c002c005000f05fc1834005800200165d58005842a2e8a001c00100070b145d540018006000600080059746)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000100001001000000182020002000000000520100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000100001001000000182020002000000000520100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000100001001000000182020002000000000520100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 56, 58, 97, 113, 121, 127, 128, 156, 168, 188, 253] 0x2000000000000000100001001000000182020002000000000520100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ false
    have hv : Q7.OrbitH7.ext p d 63 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
