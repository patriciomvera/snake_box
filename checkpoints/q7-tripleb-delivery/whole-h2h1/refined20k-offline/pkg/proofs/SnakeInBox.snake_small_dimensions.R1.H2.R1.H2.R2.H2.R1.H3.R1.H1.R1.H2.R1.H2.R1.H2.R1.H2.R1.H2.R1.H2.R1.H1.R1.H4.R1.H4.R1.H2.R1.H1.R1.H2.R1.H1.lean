import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5602c)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb024a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcbd9031e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x102145) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10915f) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1da1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13a2344580d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba372)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239462865)) (.fork (leaf 0x1e61d439833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b634c49853)) (.fork (leaf 0xee1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x79072)) (.fork (leaf 0x17a2844e88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e638c69873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdedb624c)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x122814)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac738e3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe95cb252)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2844f897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239464869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2444788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc037e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xea1942a845)) (.fork (leaf 0x1662ac51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2022043c861) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf0dda256)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x6a054)) (.fork (leaf 0x1b22844c889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcdd94242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc8250)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c64869)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc658523e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2744680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe2dbe24e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da394668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4246)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1da39462865)) (.fork (leaf 0xee1cc31853) (leaf 0x139842))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5d64234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xeedd63aa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462895)) (.fork (leaf 0xee19c31847) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb836e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x109147) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1dc39837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc9d8c240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1288a0)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd95ab248)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12c828)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69853)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x5b036)) (.fork (leaf 0x1422644a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121892)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d639c718c3)) (.fork (leaf 0x10716f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11518f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe75c7250)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x18620c21803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xe21bc3582f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12789e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4d62234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21b43284d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1101a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e634c59873)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21e434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x104a07) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x105147) (leaf 0xb0d5a2b2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea5cd252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc39837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x120810)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe45c1380)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8d6a236)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x20238460881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf1ddc256)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x72064)) (.fork (leaf 0x1ba2844e895) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x128649276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xced96242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c436851) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1822c456831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x19222424809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc758723e)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba15426845)) (.fork (leaf 0x16629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043e879) (leaf 0x13be70280))) (.fork (.fork (leaf 0x108153) (leaf 0xd65a5348)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b9370)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f42e83d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63897)) (.fork (leaf 0xd219c32849) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ee1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcad8e240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d639471863)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1be36c678cb)) (.fork (leaf 0x1da2c45688d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12589a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5702e)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbd5732e4)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b869) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121812)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x11318f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe6dc638a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xee19c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a473869)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc4d82302)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x109159) (leaf 0x12781e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61b43582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227448821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d239452865)) (.fork (leaf 0xf61dc39863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeddd4254)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd219c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e638c59873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b724c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x102a03) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x122894)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe9dcc252)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2844f88f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239454869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19e2444788b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10a13d) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd7da8248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf15db256)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6b056)) (.fork (leaf 0x17a2844e895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbf57723a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239434865)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c437831) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239c728e3)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x15222414809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023846c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2744680d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe37a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x103153) (leaf 0xd5da4346)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61dc39863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6565234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x10a163) (leaf 0x12b826)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xce18c23827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2444688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b924c)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3686b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d83d) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd259d338)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0x10c147) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd9dac248)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe618c29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba56d236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12c8a8)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x5d03a)) (.fork (leaf 0x1b22644a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11d80a)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcd593242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c718a3)) (.fork (leaf 0x108a0f) (leaf 0x118629450))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe75c738c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11f88e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb5563234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x110619430))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb824c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10c17b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd159b244)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61d439853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x107147) (leaf 0xb155b2b4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfe1dc39867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10815d) (leaf 0x128820)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd8daa248)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb956b236)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf25dd256)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xee1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x73066)) (.fork (leaf 0x1422744a81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12681c)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcf597242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1378be))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1622b448831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1298a2)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a472869)) (.fork (leaf 0xea1942a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc758730c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f18d) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xda19426845)) (.fork (leaf 0x16629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2022043c871) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124818)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf05d9256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba24c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123816)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcb58f240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10d18f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdb5af24a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbc5712e0)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4f01e)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc220e5ce9d03963a7a1bec6f30de206da1b6c80906d90dd637786ed036d0dce3a4862486e31ab44a7436d900e06da0eec1dd14050a4e149836b84f6283a1b4ca0b10922b24421436782fa06ea1a8c163095a077a1a6c78b135223ba1a5c80f0dde175219fc80d036d0cc619d8a73066d0cbe3748a10865b072c2a5432b8d0e2832051c0a3140a17f450543238e921ab419143298a0e2842191c5a712c21b02190c2f705e606d218fca0302c612b413a42ef85f60bba188ca05139e1c32187c16308550c36502815704750c2e4248ab9108d0c260eb8a02860f232c46681b6860b0f6c29d8502860714f44ee8a048603213c42981ba85df0be40da42ed940a14ec050823085d703fc08081b885d3281411d8a5b046d0b9e1b2836303690a2e3f4828a85cb0ef4171c7e910d50b861a0834703710b7e75f8ece84ef09dc67a42dd84ee33ca16dc27719e10b5e13b8cee83a3074460242d583a2300a169c1d118010b3e0e88bfe858307445fe416782ce2fda15fc16717e90af60b38bf28573059c5f842b782ce2fba107c20f17b10ad61078bd68563083c5ea42af841e2f4a152c20f17a10a8e0058bc884c7098c5bc42a184c62dda14fc26316e90a761318b72842b08545ac422d845a2d2214dc22d168d08be1178b3a83fb08bc59c41ed965607b40fe8b1c853307b458c429793fa16e2149c9fb059d052e4fb814a85231e34506428f90ce2af4435428d90020a2e4478864810f021c0da428981ee27fa13ecd091a1609ee3d18a0a84ef33a40008cea84eb074c501426f919e23440db4047862a011c18e42698d8e2a54362424d96a22d4c115c5e701322822113c5fb1415083e5e681c1179d059e5f58bed02cb280c0b28167140a1a4450741fb97b6294c5ee41d197f207145fd41cf97722edc5258b8e80172df4005825104c62ecc0e78b6916f22e240058263042a2ecc0e78bb517362e745c78b8516ee09a45b341cf974a2e8c5af8a4716c1002e137827504c62dec1288b6d049a2d741168b4f045607440fd820f044e073c0058ecd1d962b7a005c00b15d9073e0e78afa844f089c582420f841e2c4a0fdc1fb164507460e88b32845708ac5a0427596fa2e32137c26304a208545cf8ba1171e2df45c48b7916d609a65ac8b5114822d4a0f6c1ed160e06f458441ed83da2c2a131cb6f03862dc2128c215049a2d6a10ac25104c608540fe81ed165a2cbc5938b1b163a2c5c585812b1611098e1178b3c84a308b45a5424d849a08bc1158b3e849b08b45a6422f966a000c59b422d968606fc5a2422b83a2085459841d183f6074459041fb841e07ec588420f844e083c5814227844e08ac7658ec915b908ae0058aea844f073c57c421583a207f458f41d183f6074458741fb841e07ec580420f841e08547648ec715b508560058ae8841f073c57b41fd83a207b458641d183f6074457f41fb83f607f47638ec515b107f60058ae683f7073c57a41ed83a22bf40f681fb1d863b0456a41fb80162b8a0f6c1cf15e107460e881ed1d8a3b0c56b41ed80162b920e8caf3039f27ec577400b93ee2b82004c0091526002a0e6c0091522002a0e5c009151e002a0e4c009151a002a0e3c00914fe002a003c00914d6002a002c005145a001a0e2c0051456001a0e1c0051452001a001c005144e001a000c001144a000a0e0c0011446000a0dfc0011442000a0dec001143e000a0ddc9fd13f228620dcc9fb13ee285a0dbc9f913fa28520dac9f713f6284a0d0c9eb001506664ef800a832f2604005419592fe002a0c7c8a9001505fe453800a82fb1ecc003417b8f62001a0bcc7af000d05de3d4800682eb1e9400341738ef2000a0b8c777000505be3ba800a82db1dcc005416b8d42001a0b4c69d000d05263348002828f181c00341458c0a001a0a1c603000d05063008006827b1744003413b8b9e001a09cc5cb000d04d62e4800682631654001412d8b1e000a095c58b000504a600385870009049e00385850009049600385830009048e003857f00090466001857b0001045e00185770001045600185730001044e2b3800882231564004410f8a920022085c5450011041e266800881db0f1c00440eb878a0022073c2ef00090396176800481c70bac00240e185d2001206fc2e700090366172800481ab0b8c00240d385c20012068c2df0009033e16e800481970a9400040c985460002063c2a10001031614f800081870a6400040c1852e000205fc293001102de1488008816b0a3400440b385160022058c289001102be0bd8004815b05dc00240ab82ea0012054c1730009029e0b88004814b05b4002409d82d6001204dc1690009021e0968000810b04ac00040818252000203fc125000101f6091800080f702dc0024079816a001203bc0b3000901ce058800480e302bc002406f815a0012036c0ab000901ae054800480d30294002406780fe0002032c07b0001018e03b800080bf01cc002404b80e20012024c06f0009011e0368004808b01ac002402f80ce0012016c065000900ae0318004805300bc0004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3f61828a10809327fc024802d01f903ee3138a9b0c5903de07b80fa8b3f1ccc50340b9838602e2285c50b1421140e2818a108a1b1434508442b8856283a2ccc71514090e161c28a088b2f00043be459591e228322c9c90b141d16464898a0e8b1f2434507458d800a1ed22c5c909141d157e4888a0e839b07342af45898e6a281a2c3c731140d16164248a0a8b07210c50545819096282a153c001054d15fe4168a088afb07040974383870628221c3c38714110e261c48a08871b0e34504438b871628222bdc1bd006107660ec8a0285e3001417844cf885a283a21ac435141d10ce2198a0e886310c450741c98392133a0eac1d5140501d60018074852b07043394235846a281211bc237140908ce1198a04800f001c14a4239847228122bcc8f3141915de47a8a0c8aeb23dc5064573839a27a22b8c847141515be4208a0a8adb26745084009801227ba2b5c997142115a639b8a068acf23b45064565933e28422b1c99b142115864cc8a1081eb03d44ff40f381e627fa282c5051421157632289fe86170c2c505455b837e17522acc64113fd155632389fe8a971ce450345498c8627fa2a3c733140d0ac63978a06853f00242b4422f85620a7c5e081cf176e2ee45e18653174a2ea45c98b7d045d0a7e14f8547053e2df41178b9516fe0a740eb824d053607f42648299162a28cc58b4547971e2e4c5be822e8a8b32ec3a68cb88a8736bc1fb8db08a7b281c3a484048a6f21f414742ff85fa0bfc0da45339406062c0ae827486a3219455d886a869b0d34506402f80be00bc1a840f981f227fa264c4c9165112be2578e928a6312bc748429f853e2eba126c24d16a9075e0eb8b628a5f25b44a744bb9cda39bc29784bb141d12de16684b90895129e25b84a7143514be73689751cdd14ae6ad83491ab9149e6478721192114966d788551b610fee14083fb0a4318fc07a451f8142282c44989fe8a3b220c1ff88670f8206da28bc86702e210f228ac31501b20c5a288c7d310cd142666782811999141e64e8c9f191e32446418a6918f513fe3868a0489f727444e58a0f059210d2278c163086513be18e8a310631138e03f807d04e9126e4ae849a83b7076c50144e185021d7c50189ff0972137e02e827489bb057c50144db90a2213450e44d5939e2744266ca05047e08e2241c4b30306120a265c6a90d6206da140ca0709960a0450144cb8eca27fa217c5f90c810a8e195841484a30e6442a8a08842b1acc35a81b6841f10bc50741fb837a165a0e8c7f70fe606da0b3c86915862192005c1fb099607440b3822d17d2083c0058b7d042a2e1415181cf172d002e15181cf04a22e6c5d8800b1795132e2528c1283f7309c61284cb182a07ea265c22d17ca0afc16a82b5894a3042116c2b509960a7c5d8822d04a22e72265cbc7053e2eb45d18ba5178a2ee45268bb6853f08b45cc8b7d045f07b45c0422d83da08545c341ed853e132c266822d045e13240f644cd849a2d5a265c1d716c913265018b2700c22c92263ccdb000e3372262cd17000a3462261cd250fa6349a25ecdeb07f637a2258ca0d1cc625ac73244af941a3a3c22b8e8c85433abc0e68eb084c73adc0048eb884a308545c5826303ae09445b44215854212bc1268214895f075c5b344a5980e281c35b8c0884fb342c684827d059a283a251c243043a1286049887d141108c61188a04893b0cfc0db87c510c9075e5af80a316c1074e5db8bb90cc619740dd409d9406074c04e81d68937253c55f894a893316742cb44958ffa17742ea448d82ca028c385823086c328344798ab311e90d5e1b083570371122e502815b087108ee11d8a04891301a4035821a890f01ec039821a890b115c50644818a12284223ac2e10372014c19844739422272c461899688d722e445d81b688b31abc5034457935a149450843e78c9a06ea100c23f048209140dc835307ce286a0ffc1ff040206d222ac9a91162267a229c487091e286a228c7a11095113e521821e8443090409f8220889b14a4122821c87cf121c1aa831c87cb0f9c1f281b488970ce419e8a39076a27fa220ca09105a2acc417443f85c20c5a21ec829141110ee4778a0c86cf282c4258367108110e61208238886f08c411b80a5084f090c0dc442392ba283220fc65f0cc2287220dc91d1232245c48d81bb0cb2196c50e44199c82247c721441785c20cea20ac21b147a087a208c43514b210ba207ca09071228344d685231339103633286671439102e2ee862488131b343688a1c880f280c1e384b306fe0ccc0e980d1013a06e219fc80f067d101650386a70de21cc2201c9cb139e283c18f8a0488031eec0db43ff901a1eec43343fd940e1d7c374873487f7225450543f98e921cc21fbc85f10b606ea1faca5703b10fce4228a0a87e3231c46281b687df310c62c4247991e091c64843ed90962a7c42240fb81f627fa1ecc90d156e24421ebc67b0ce50f5650789cb060e24321e9ce77039239e21b3c14306cd0f4607e89fe844f282c449830a81ef27fc52280f68147028c11389fe879f35fc6ca43cd9bee071c6fc43c59d320f121e5ca7d0a150f2639a8a06878f12cc19b41cb83963a8a1e2c1cb1d410ede48c891714390ed64508a0a8763271c4e18a1c8753243c50741698d8605a436043a789660ce21d2c523040614221bfca030966)) (q (ReplayFast.packedGroup 6 0xb060eb82a118560b02352c87d10cd1a8e45b85648d430c5c34fc343068a286a34ec243048211d434dc2e1058e0cf21c0c291070208ac21e4097812a025c21e45b18f8221e4433459b8b62166c0fd46998a5635a234bc1cb0b4e0f1434941ed8ebe1b9c0f64691923e112450744b7889612dc1b545b7941a26a43c2843a80170a842db8697185207a4348800a8d2f093400541e983d2305234ace0507c6381a150cbdb06562f720ebc1d70b520a82349cead04c51a46117822c82f712ac215417582ea05ec2c2468d809e00cc2bd4559926624c40dd403580b200d20bec8b7134100d601a857a826b157409a855882ef05dc0be45e58bca10f2345c2c9054d1a261d7888b141117ce61e81f7187d13fe62481fd985612ba0f6c5f309fd073e0f681cf03f91a1e615824d1406312c62681e91866305411746839aca19fe69d8d4e8cfb30f43658c3e8cf339044998e4283d330f40f48c3e87db0fb45054677941e083c53984328ceb19fc36586c68ce7387c71a467198ca31b2337cc8f0e4e3242336c09f0171050e4e5853f141d04862c081430add047608e8121037119ae6d38dbc8cd333dc15d8cf885970b2c153413b8d8204ec363466792ae257c50e46658996252a330c2510371197e6368c8282fb05f42c2465d93fe192c2f7855c8cb7148c28246598bea156a328c5e50eaa189215dc29105762822327c877110a0eda2d0c7870b41193624880410629192611a8a57046d191e1588aa90b11191620d86330b4a03ea321ca0d143a0edc4b2857887b30f6450746418d561a9c0db43e391a628441f188c9141d18fe0af857c87af1a9c1eb41798aee05e421d463d916622d40db454b8e8611642a54637836a07fc0974633923624740dd462f88b20fe230ec2810b110fd650183f50611115e29184570ac1186e356895d12a5185e3c285a08c2b283c4e68a048c1f2844291820909010e961d28a108c1b1d7c502420b841a082c0da460b85020ac2304c3e107be06d2303c1e103ca06e2208c411141d115e22b8a0c89371ab424d4605942226a445b85608c0700dc0c6857a8c03025450445ff8fa221922fec87f075e282216dce4505b517ee70d8e30859f382c6ef82ce8b8736d46e445af9b1236922a9cd891b3d15066b08d76855f34dc6a5429985320aba284cc951951132664a8cae898f31a463f44c598d23212160c2c118b10a961528c348987306c61a44b1854a30ba257cc1b185d12961e1850919550f0e1e084c9192d0f061e084c719010f061e084c518d50f0616084c318b50b0616084a518890b0615282c118610a9615b82a5183900c6007800d037a01641908030877f0ed41df428792f6170a142c28705090e8e1e183c085bf0f0c1d142d987860b620a7c541029d05362a9814c83db07b42d741fd83da2ea40fe84b1177d0ade0f682b705be2eaa1e9c3d3095d16ae1e985aa8b47168c2d545f19c7e394a2f6ce3d1ca517a671f8e508bcf38f472845d79c2638a22eace131c4d174e6ea82d68ba336ac6e145cf9b5637022e6cd7f1b2d172e6ab8d6c8b9335646b645c79ab235ba2e2c27d1a8509de65a82768b8332dc13b45bf991a32822decc8b194116ee6468ca28b73318463a400b801631422dbc00b189d16be5d482b683db16bc0f68b828b5f2dfc5ca42639d4e098a16acea504c50afe7538eaa856b3a94755422d845a30e2126c22d186d002e116800b187508be1268c1e845b16bc15a82d5057e08bc1168be68b5f093461145ad849a3082131cea904c5072e74d81ca895f3a2c25745ab9d1212ba298ce870a61169e742853087a739841e945a39cbe0f4a16ece5d05b912f672d82dc85b7396416d42d79bce0b5a169cde505a50f366f183cd097a37c21e6c3cd1bfd09f6682827c857b340c15e42b99a020ae2157ccfd055d09de6648276853b331414e429b99860a6a14cccbf0531142664984c998fa131e63384c598ae130e62084a5985a0b061528c18856f2ef40fe42a58962129416082b717be2eec15244a5894a302a258cba705bf2dfc5c841d7962e075a150cb1503ad098e16f826305423ad2131c2631d790b7e16f84b105423aca258c2631d750f4e1e98e75096239aa1e9c3d31cfd0b7616e8e73096239a216ec3d31cf90b6e16d8e710962399a16dc3d31cf50b5e16b84bd1be90b5e1e68e0285a70b4c25e8df285a70f3470042cf859e12f46f742cf879a37f213ec2cf05a609f468a42d3898a348a167c4c31a610af615e82cf04fa344a167c4c51a410af62618d2e85730ae415e827d1a210af62628d1e8573130c69642af855e0ae413e8d0e8573131468e42af898634aa13bc277055e142466c42af898e339a14ec2dd053a142466b429d898e339214dc2db0536142466a429b898e338a14cc2d7053214246694299898e3382126c24d05a608bc5f182bc849b129460741fd83fa0b3c15c82af17c107f62528c0c83af0a740eb824d053607f414c84c8877b376c6ec83bd1bb20ebc6ed43bd90fe28221dac3b5077a27fa100c243040110de21b8a04825f07040c5815d025d168600087c50f361df2041c1bf01760284041449992ba1a1c36344958e5e281a227c1bf09290886120813f089e088222ac1bd09310f5e0e083d688731154508441f940a055c21c441b922e246420f841a869706fc1a5430585021da2141c2810505) (q (ReplayFast.packedGroup 6 0x139c27c84f70402011c03e807f0e3e07040a2833f0162281c26c84e709f213dc3a38723141a13543c2878b06fa06dc4d0864705021cf411880a30ab6207443387d305c218e2023c719082a025c39180470afa12740b28a0f14161c041b6858f0b620df2023c08508c611ec0238a3105c20c6204bca0703820cfc100871910f20ffc1be89a108da116450685870f16025a236c7011415025e04b80b6840328241c68a3f070d011e2be846308da0c7402382010372281406884cd08551c6638c857d0316280a391ca0709b213cc27384f90e4e1c8c4d087370e8604cc2c384590af91cde2308133140a10544e680a5015e10cc236857c8e4f1b7c37487268e3f02c426c84f7093226a450645b18f3a282a0a2c1451316045c08a8290893328241d6809507110a46503864107f1051650381450dbe1c7a0a2c117022a281c3a880b10382281c26c84f309f213dc3748995140a04c40a28499012a0a4224cca070dd228142308a090b620bd417086390931051608b8115140e19043a4859d0a8e1d4c43e80fb10d618940a2863513fe1d5c09b87368eaf0ed4503874905ea283426a86ed0f1204f40dd81c505c20ebc501475381320e3415d84d48ea319043a485868e8f28241d6838c8e3f045c08a871f140d1cf64e684e1141d1ce60978a028e6f04bc50143af80ba0f1a04cca09075e29b43128099070d1cce2fe886685230eb41c783890522135626a8a0c8d3b0ed4449869d13fd12663748a05025e280a098c11506f2282a058ca07016228243fa849902620df43e886a48c730cac50685950aee0a444b584ee826312640588a090fea0704503853710fa219c43585110e6204c41da8a070c8e0a0431c872a8263113c0db81310b0e1d22398c18b14051cae4ff8a0300be061a394c281076a017e501805509660cdc02f837e81ef014c07b472788c22812392c89308ea27fa38cca070e321c8630a8a02838f071c50d471f8e8619042c3471d90d60a3c22547198dbe26bc4d044d58b2a2a8c2ba44cd8dd227344d0449d89ba15f224cc7cf016228243fa887d10cd10fe17a843e88c304cc1208414816302c42598a0288b71e742cb43fd85b20a4a1bcc28d111e02d63e5849c816302d41bc854d0a9e136427984e709f20bd40584397940a08e4522823486ef01744ff41d99406076451b81da84db04dc132821883f3220c433418780ba101a085c3ad0c99041e3928316816302c43a48a06816302c40c38137020e15f2058ca0b140e280c0c586ad020e161c2a380b10afa1ba414081330472076c506810f021612640dc81f904d903b643285ff01d909b61c88a1a8217017c0228719062e0ddc18c410780fa281c35685870dd228140978a0281db1f3c1be40b784da086205ac3790a9a153c26c84f309ce13e4231846108b60ff42be8a0b100204cc05b80b5141902de50588010afa02dc50186bd03b6138c01681b9072e0e4422940b793fe1aa44498865016e0e74085810f08661c7411a40b781da114c50380eb072206e43a48a0300aa09d40838336816b281c0588647050215f409984d5016a22c438f40b5940e268432389ab0502076c05b80b5043902c636f86e9140a133411f80b104391c760518226820f18743e287cb06f903b6076810714351af6503828104f21af432343fd8382281c03e83fd14161c8450643fd8436086408780a50e9a02cc1fe89ff0e3a114c07680eb07220e5450581b90e02280c505815f00a20f1c5078451911e114238eca07132a0cfc355858687fb0ff4502812f14051c664008351076a223c44983370e3227fc029871c8e4b00f40dc472382a6280a30ac07d025e057c30a472180fa26ac50386df10021c044d088b1141e057c501437988ca0de238fca030502283c26e86f503b610ac016871d81a606e238dc27904e91c66225835086f30de44418a0b10021efc4334701939e272c380471791621c564e589a08e03283c3808a048e2700b40ed437989e613e417a837886f70f24140830886f30de41bd831d008e038c0dc8a070e261ba45028133025e280a389ca070e92161c22c8a030266054c2be436d93960db44d0464b94221bfc50588010ac50f9e32583e68e23220c434470f843202a410e410585660c72081c103020a286a0aac13302aa15f2386ca0d0d0a25ac360470b8d0a1a564ae86c08d0f1f242d64313862629dc18d45d38a460e122d6c89710c912ee2fe83b510dd0a861508686877b0ef42e942cf8d2a0ef416742db89760b6a1e6c3bd07990f0e15085ac853319a414c42b98cd20ae20ebc2a103ae0f0c65742bd8cd20af22e2c6690b890936150824c845f0a8411742a583ae0a84152422d854208b21e0c2a103ae0f02258c1d7054212c2252c2a103ae129215bc2a103ae0ada0e7c2a103ae073a2dcc00b0b71168e25d85a287a712ec1e945ab897616aa16ec4bb05b912f625d84bc8baf1a542eb45d58d2a1752169c3bd05a50b5e1de8dd705ad1c2634a8e0e8e071a54708470182c215f237fc14314151bf650786fb82c608e237cc24719391bd6256815f04e91bb63648aa30d851b8e0ea8a5f03b91b664a285868bcb21f42f246d5991e097464846d1868e00f418d46cd94221ba44e7856a8d7b1ba450246b79772194c5db46af8c6622c41ec46a9940e1ba450383fd0ebe2aa439746a79c9a393c20c8e2d1c69) (ReplayFast.packedGroup 6 0xae469d8d4f1b3235cc1508c5f18e2321c1838cb1053a0af469f85b90b7a09dc2e28d550b8e0f3c2e783bd0bae3a546b28d7b1b1a368c6dc8dcd079a1c2471285f1941a385470f8e3b0be2168c0e58693078a169c35384bc89c3138450346d78f92225c43244e189ea135c36b8a0509c21ab4336457d80de15f2377c75f13fd1b5e26b84f50912008400c84e5084e087c3ac8a070d5a179235dc9bb0ae519b6503874d0c7f151c55885868c73281c2c485470dce190231ac7c910c90d7e6ad835f1ab9189e23587850b2d0d6e6ae835b1ab5170e6ad8a7b1ab90b3e2e182ce8c2f219430ac8051415180650d84a903ce0c222f2ca070a8e161c1408ab1046d16de0fc84018f8210022d8ca070b120a043af8a0313fe017407a45a180ba280a2bec0770435156622781b70f9e2192283c5db0dae0ffa279c0e30371138610c8071043d137e5028c790a4e13766418c98893b1c0c1698dd11b7a369c6c886991af912664d785e488670bac33644278482109a215c42b01aa10ca188ca050bee1bbc188444f8ffe200c0db44398f9e1ffc43343ff900617dc2ad436d89ba13821b5c363055a0bcc3454307993e141c63c8c82859b2004449835084f7272c21c41ed8b3a07ea0c3c7f502e321f4433416f8bfa220c18940b5816a21920a3c2cd06d504c618c8a6d062d02c61838714812f025c4354099817602f40da4047941a011c4008a0a808f22dc27b84f909ce13cc26c80b1008e05c40a3818704f607b41b68099140e07b41b681c102620cac46c82bb040216dc1be816e8133281c0e0813101320df40b7436d941e0cac03e82f50cee282c05584b505c206e401e836d05761b442fe886b076a1c921b6c2f50876119449c8733062d09ee0f68a071596113c2668acb089e07b40e08a0704f604c41b6857d06fa185c100436d86da282a13dc3ff05ea01f41cb80a905c2280c5028279096601745058231078e0ce440089cb01460ed413d856e87ff0ffc3fa8a09075a02541c443ff959627fc1ff8a0a889f1fd450483ad012a0e22207c5fd10d50ffe50381ed1396224c07689a0869b1c0c711418789ee13640588171008e281c27c84f3140607b4097844f140a283c56584cd0fea28241d680950711051e0b880b109b213dc0a3818703da0cac506896908760d3424c4187830e1fd450483ad012a0e220c3c3ff09ee136405881710382103c5038351028e13dc27984d9016205c42d084f91416224c4ff849d135626a430080b70b0e16245018281030e116430a84b309bd127624e8a0f089e280a207c1b70f82103c433449d822a07041b68a0a828f0ffc27b84e709e6136450380b102e2168402381c109f226444c685b10f8206dc0a3849d1419051e03e8a0d1162283c33b84ab141602ac25a842b03720b3400185590bd60fcc0a3855a8b63264427b84d9016205c42078866893b22c424e8a0e87ff13dc26c80b102e2103c1ff45a1932a1354207c8790c02103a26ac3ff10ce1f041be4499857608020f6c9a9093105c602380b109b213cc27384f909ee07b426a898b141a16c4195895d026e281c3a4807f087616840b845b189e613e426a8a070dd228140978a028b431aac2ce86c08afb1684098837c8a2329b41c444e382c219da26aca070e92161c356409790ce0a3c1da8096896b111c48f8a0e83db281c4c981ed0e6201f43a48589141a280c14088b1141e12b437a843303b6111c05584b4808f281c27984e709f2011c4c9873103da01f43a4858914060a0450688b1141e12b437a84330856076c05580d5096b00b40dc41ed941a1cc445881ed141d12762278a0283db13742be41879406062c2be8165025e281450381ed06a2191c4ff83b505021274051855b0456103c433828f0fa61ca40c3449d876a27fc02e847b81e6292407a446d814615ba227c18b0c7d103e2fe887907110f6605183f2867f0cac2b3416f940601f403f8a07141e12b4219842b015603540dc864705021c4c2714153939e26820a2c4b50956283c4e5859081331f142cb87991415011e05884d909ee051402380990e6205c204cc0470382051419f80b109b213cc27c84f708f6011c0a280b109b213cc27384f909ee054c503874900fa13544c586470b0e0a0450689a9134e268c195857912ca1aec04c83890456084c312862d047221dc0b787611439054e3988a070e9215f424e81650e420f64507857d02ca070419f8a070b1e282c3ce837d036e280c0978153140a17dc2ad844f0456103c2fe886b0a2211b223dc7310b621c0443e886710d611ec0e0833f10fa144450387490c4e18e450346278b0e18d4313832b0d760d82380ca0703820cfc2d8838d070e17f4115886710d614443a486290c7218d20b8ca070e92070419f82bb0b6228340b882bb04561c041c3417185ea05c4503887d0f0a21ac38c862882e30e342fe886710d618a40b8871986fa18d2380c5dd0f0a06da31cc7cf06f918d61da83c9050218d4395447b88f61c0450545b1851e14dc25bc5fd071911ee2be8a0708f605940e0833f09ba280c507858f025e2814505879d096e06da23dc6e908f512de2fb855b089e08ac1c3447b8e722812236c3b502ca0f2414084dd1406017c2c784b30372036425b40478e3e011c15d84d4812f1f4c02f40858f8a16b2023c71f0382051419f80b1140e15342a784d909e6)))) (q (q (ReplayFast.packedGroup 6 0x1b6c36e81b684ab0b8412a869e856f0adc0e786b71749157e3a4854687530ea455c855e86af356c1ab8d5c8d230a6c64c8cac8ce302b40dc449989322822039c38500e60e3214dc72505350a663928298853b1c9414e45c18e4a170213bc72504ed14661d68a0882a7144c28c870c80cf20040a9406580ca019c1184527942220042b54307993a0c1c2938670896b12d434881b88acf159c565874c8a3730f43678c3e82d704ec0b586c6839b146c0e64567903620642b3474d9036206421d4593941e162c56585928e9726a438b47478d922a64363473d8eb2189239bc73f0e962872380c5fd0629140600281ba89db0df438b4417811e1c020bdc17b141d0f4617083a684df091411f8a1a818f282c06387c9051903e604f80f8818f282c13784ed0a020d8c50480c5018e21f41e889ff05ca280c5028279082d0f4600b801107a1105e02e84ff083e105a332c7d10d41056e502824102b60e5a1a5c33d14720ce2137c3631412282c39b89cf100a1cf43e8866513420d2c137473d86c6061c504473989720174199473786c628244d48a0c8e531ca45074731898211744a7472b8f920a2a394c4b9061d1c9e506895c8e4b32ec3ac8cb8845b08b46158c328e47159c565843a81670864059821a8e430254132821914c6085a38fc457116e283238cc5f902691c5606780d307151c4e07380e107150b1616282a68cb71d0c385430f941e14ec187418994220b9c32d4035831200d2386c1e703c6286a107c8b706fa26820b0c5dd0ab5004e505856f1582160a007c013001e283c304853b02c2083a384c1b9084e024c381c077093a139405c46fd92a22aac4a4417183a205c237acdb91b7614946cd85528273169409c46e3812a0862370c80b141504e609c86ec88ab045c22a46a19002224c43244558996115234eca090716290c1c646658f9e1f441ba45bf92ba19922ddc5bf0b76323c6488c8718f629a463c46698fa2252a0ccc43b033215e22ebc4530d41165650683b7143a26dc2ca43bd911e1a7216bc3bd0bad0ae616b85d685370a6c15c424d849a312a116c22d1899175e38185d6857b1c0c712427d857a19a413e8d448d5f0af46a046a7857a34fa169cdd305a513062608a028a7f282c4ee853f14091a8e37086ad0e86161a203c05f080d10ce01084328a8b1abc507411982321512325c53b0c951a66248870c8287273c50289cb02861bf230fc6a3142100d605e80348c07062c37a45df8dba177c2ad42fb85f6180a278ca0f0a7613c217ec2fd0c3d0dae1ef836a8cb3200c32c46958dc6280a323c647140d10b650780d101ca10b2261c3c309850d2e2ee85f70695194e43e886a8c931f4431cc7cf036d18ae4e585648c4f273c2b142e9939e272c1748a0e8c47272c507461f87ba1a2a308cdd105a517c650587ef0bea0c2a2eac49f039916862ce870a8af7230c5084545822e1fac3ce862685c721f4171435f877a17521adc35b06be286a27ac6a714161494504406180c2280a1e8c61505ce282c5048893032721f4435414f829e064a07cc9ff01f228e41e844e580d201ac10e40d781ae281c27a84e50af61d2425144e1915e25cc30d44d79b720f363848dcd0799128e50380210032151c2c38281156210dc04f8a0486e71d2431f40d78af6281c27080210032139426b84f513fe035c5278373140e1d7c3a4854686e7281421384a3043a08ac047806905420dcc30885e481af18542bd8c1513fe035c4ff8a070c2a1d7c15885a110ca224c50540d798f632942f8886b01ae151450445f19126282a2d0c7d10f9e036a2bdc6ad140d151643e886a89ff008400c8a05084e027c3244409987a102461f410d821a194c4ff44a18c92281224ec07300f6087203bc06f00ee0872150c629152a18aa0d8c5a107f505de2fb83ff102a0c2a06dc6e70dca06da06bc6150c2e138427284d709ea035c72a8947128624e42508699140e12842fe832b0386008400c887d0e920e0c2a3858705760a045588579140a10dc25180a3036205dc134813b02d5035e27a84d70942151424e80d7171e1a9c1b183650c2a0d44699861709c2371427b8e8309ca036c5038b8f0c46139427a807b00da1ab42f240db941a21f42508d850c32188430f86230fa60cac01080191d2a314c06d8e15140e36645058c650b721b542de854504ee17141178b7d1ae60a84503875f0f9e18e2150cba5039e0a8426184ff18be31746388c6d190e0c1c6418cb119320a7465682bd053634fc15c8d3b1aaa171c1e785cf077a17542f887c50c722ac41ff829081b7281421384a30e0202e40d880cd01b6028c2ae85550502280c11c806102ba06d42bd84590d291a66503807b00da08743a685e482d705ac0dd40d7971e01dc06b821c8be338546a386990a56353c6be8d651b2235ec6d38d8d1b7a368c6e88db905a6373438183cd1c461c242f847018042007c00c87008a8b1514503449d8d261a9c24e887d1b091c0621384328d4f36bc1cf8db08d272ee45db810d0d6e27fa24ecd990c2a0d44699822f16fa1b546328d7309ea314c6e282b70542130c27f8c5f18ba31c46368c87060e320c6588c99053a32b415e829b1a7e0ae469d8d55093a185c34987c91a8d1a4e6e2861506a213d427284f71d0614ac69986d518ca314c1178b7d056e130c27f8c5d18da320c64c8cad0536) (ReplayFast.packedGroup 6 0x181c0ef4035806a06d20a0ca0b10a621f450587e9140a080c25981c30bc60a840a0884186160ed41bb888f0ea60b840a383f30606107a12bca0d0d0224741b0425384ae094a2bbc28104e914ce13c853282ab055416381b882d705ac2bb483f8c92186a047c427011e06e241ec7490b0d189e50886e90c4d20ee213811f04dd20e640581b500b60c7a41ac1ef037120be140882e888b015419b4443888a110c50d4833876a21aa0f5c1eb143509ee50887ed04f520c6121821a842f02ac10b482f8e92167a416c2490d3d20ae36f874a905309e418f40ff813203fa145c7610515209e4498350904b224c2c381670db619222a5c6d30ebe152a405c18d1015096e0b28274816f1d0c05b425784b6095c0dc4821940a09e440841fd83fa07a43de481d83de1a5209ec5a501f604f437646458c8a106c2f182a090371fa43248866903314d422946e58e921ab43c2873b0dca1922381ca0d0d0224742bc40d9819e036419c408f811e1c0a003c261000d13863e484e08c87047c03a41998332190a409c1470f420ce2408ca050a76058c11846fb940a14ec37d44dd8e861c942c3448f98da13743d444838922120a0e6c48f039907f626181fd0e5d05264ae8649127e1f441f88148885f19ec21d400783d6001a203c75f085d0a261da840681ff27fc04e828881f327fc07f80f8901f033c06c834a901b28140b18239063e0154213480b831606d2404c6df0e86161a403c7450b0d1ff664c829c8f831a9c3e047fb9ad2173218cc2f70631098e4d48a0c8397072c13144df840a1b7c28144cd8d5e354a106c87909bd020e1068082881b26a426642d5977210345db40fd841a03f215ac2b505a91fe654385048fef073c25747c19aa61e366b487308f1736642a947878ca62e92306c523012a087226fc4d50e95133645884cc898b319463684c509bd161610682ec86b3224c435435390a6161212ac26f06b20d4a129c25504a61a7a176ca0504f20bb22e0c2050c1909f62e0827c84ef09dc13e45c58b82171215fc2770b89072e0e582be856b072c15a45cd8f0e17323c0c7871b251cc63c38d90849b09343c6422d845a1e3214eccb305391cbe624878a89db200427647218f82281a347c2050b0d159e3978a0688ab1f045034377911e0ed44498377066d10ce2b38a0c822b045422a43e9803e10ca138c75904e102f61f183e8806302f401843a98752283a301c7270e610f5e3018a02852f1b9445a868f07ad052e195814a8203018414b403b807604040f2805100e903de4ff810101ed082629187208113082404482188293283c1d4814906c10b0e16182a685130bac14446bb91121aea3a0c74f0e820eda086c9ff021a1e023f9c7c912911fc6118806b04711fae37986488fcf17ac0dd47e1993213221a9c353084d1db66cc8da28b1b0c04319858d03750a6e1be874a83af075c14d4287850e1db23edc2210a461c2231ac88f0c691e9e1f784c48f2f049c3d3476990fa1da23c7c2e106351e263938731115e283208cc7cf023116363cb87890b1914266b3878e8533142414c40f384f203ca18cc03906311cbe3af872e8fb30af471c45098a6214223ebcd331a8e14ac2a044df89be091c64c47cd89f2136410c47c790f21efc43347c599620a7225ace41096a390a3e0c6d30e8a16223decc470f151eee4a68acd12911ee61a081048f6f35943c7435386a609ba3dac207041206d23d9c21b149e08723d8c3ef18dd14c61f784c6878b14c41e247af9a7a353a3d6c3cd1a7636e46a78da30ef735943c78d8c89bf31bc26f4683869a3a0c34144df98f2137c641877a8f57368c26b47a9995a0a6a178c1b905c20bc234bc03f068e0c62341ce391c9a12f434b44a58d061e3a18ec31d146a0c6a1d9c4a505310bee02b80bd05f500c601b8030839b09ac1d981cc8bbf17d42ef4541855e15023d3c12314160c042f7822688f711ec4ff47a58f7e254a3d1c09f03711e7e32481868f3719ec3244799850208e20b0c6e702c11e5650386ad0b0d186e457861a8f2308142c346839a8e34cc295868282c317dc0b0476b85ba1a5a3a5c7ed0e95002644f800884b3323c12c8c908ed3192444988708b4f169c1e246538fd2224c32946f98eb2161a160c6f916fa0b022a0c7690a81075e5be86f903ad17363b485cc879f1da41e742a596fa0a921e0cb7d0df20f02258cb7d096112965be86f90949073e5be81ce87df1be41f745b98df216e2005c6f90016318463b41cb8ed6072a1e2c76b07891e3e3b48d7a8f1b1be462f478b8df231723c3c7691af91436508850d14ce14123c2c87d10cd1e0604f80f48d2f1dac2d586968efb091c63c460d84061834158477b99363194263477992ba1ab44a5477793520254504460594221fd430247758f9221a2264c4c905351dce393894a855306e417082a906351dc64ad88b712951dbe05781b889e701e402584f28b87170c6a3476b94161dac5078e9513b63a5a3b5ce950a7e3a5a3b4cd710c2a35ca12ec2810b11096612e825903711be6629820518a91bae5028c7b190e1be2102ca070dd608145024767807e0d1c098443f807e10fa3b2c34d1c711d863e287cb036d1d6e2d483148eaf142414c4033806604c21f9ca0b07e62b1c2c14597836e113c2cb475389660bd41994751884e08ea15bcb7d056d1d363538d528e4b)) (q (ReplayFast.packedGroup 6 0x139c27c8a890182030c0ce8017002a0bfc34582c300d201bc5058801141e281c36f8a030306181c0d48a030966272c50386df03b201740b283f506fe0a042c483110b321bdc05841a993fe1a844a38806825b26ac096406f940e1b7c35a880680d3282c00a801705fe1a2c50789cb10020b2c50386df141201a4037839f00f216041f689ff140e1d140d8406f80e617f4034840b140e1b7c1c3806f0e8a21ac50183b50b6212820cec0c1055a28220a2c3e90496093c50d412d90021c5a061c0c114120ab450380c11412030c04980170002005427b84d909ce13e42a6854f1512283417f868b05960a9c1618a0b141e272c09685fd11061a7418e82e1064e0c941298491027e0c5410f820d0eb206a40ce869f06f60e74379821507e6028c2f2412d941e22c44008a07012a024c115886710d62244449888d13fe04b426a8717134e051420d87410c51051650789cb028a163c50181650306181c0ec412d940e0254049822b09221d9c0dc825f0dd20df4502812d0e7a088212fc093140e280c0c18607096601743a4837a8187030427b84d909f215342a780c3055a2822061c3850bfa1ecc00b801505fe282c40082530185040e50181830966096a061c86b051e0ed4505889313fe0ebc50140c189b213e42a6854f0fea040c15d80c101860ab450689a904be040c15d87f5055a126212fc87d087a08ac501825f0fea14dc43584b30895097e12987b2841b097c10f410385f22a2427b82a7028e281c26c8a0b0a660bf44e587f50002139c27c849104c6283445881030e9608342768511140a1a940968697058621f44358653084e223444889ff06020e5c11581650c4a1d042c7453389ee0bf4507420d820628143fa8017002a0834415849105de0b0c34b852784ca109c047813f0829144600b80150fea083450782ff0d1504de26c84f9008e04dc0498830847708ec50844d3940612cc02e8532836306c42c444c994ea0cd2262cad1129510be50687d10c9211ac2174473941214441c34433941201ec288840a83fb0f0c5018c2b186607f2183cc6d0dd63224183440d8f7e1c42034c06900da0e1a205c07b00e20e1a1f7c25714050f6636e855a878325744a540f393fe0284079436d866a29e419d434f869e07221a4cc3d187e280c2f988348667026c05381d886070b840984301840a1b7c3d942a194222004239427b9422272c293425b83ca01541fa41d7856e0f0c61987bd095e0fbc2628c650782075c3be84c8800f0bd4003425785ea001a11dc53b065107363f48a0a81a303441d741778cea0c220b4c33701a3034419941618286282a0aac7490b0d0526140825a8283055c40e4007941a001c50881410ca6282a0a0c9ff00ba21f43fa828f10661af41d78753068e0d04505805d142226a413d8627141e28140b182c9084e050445f8149040a0df411d81bd0142027c0da880b07c605520a4ca110ac618bc2014141942215842b28205028504f61be8560821b03ac2294007800e282a084ca0d12ba22bc12b41038fea103207dc3cf0b9d00be317813c800f03ec2a6854f0966001c3f4887d10d60ddc129834906860d14448865313fe0174147886705ca2a245068749021a040c5028109005e080c13c82e10c8a1bec0a081c50b1a21f43a48a0d0b4a102c0a4413d8aee191a086c9670d75042650289ff04f2080c27f809f0a6a03d40848a1a81f703ec50587e90a6d03ee0818a0b000e1d24506887d039a27fc17283af068e0d241a0813d12ba0f8c50289ff04f2017410184270df6283c0a08a0b0fd221f450682570b1a169407d86510c4a198c086822b01ea06e4051841f02ee134c1808432827b040c50281cd13fe09e41018a0b000e21f417283af06820d1c21386fb141e01743a9814706921fa43a48a0d0d5a2574241813d02c2071412b816905c2167408682a10c790c06195821a8543177415041cd8ca6282a0b0ca050406109c37d8a0f14160c042c681c30372107c186830307b1040e50587490d5a040c558858682071fa40b086e481ff08142c34007839a210c07f800706da27fc50283b50fba017413c847b075e027c081436d85c6282a0e6c54d0399040e50282790406040a14bca05040614d414b4007908627fc07f8a0504f2080c02e8a0b09660db423d809f0b22153c2a6816706ee0d141708255083e14d40034591940a09e410184b3039a059c1bb8103868a0d1c1a082e1084e107c29a8539000f1a7c081800686db0ed40b34297848a08da0bbca050406282c259884081ff03fc0bb884313fe20344318a0d14160db402e888f076a1d4c0a3888d1122276414b85f707e6214440d88af127e1b9c2c88795122e1cda2fbc80d141a282c1b682970bee192207fc84313fe12cc02e8177076a282c1bb8341141a0db44478753059203fc14b880d0dce192207fc647108a116407f480d94161fa443e886682ef283450587e906da0a5c0b3886b02ee1b9c3244177941a282c3f4829702ee19221b6c84313fe12cc50783db06da1ab44228ab10e92151a1b6ca0504060c3c13c853b02c60bb416382c91016203207fc9ff05020db407f48478802219a129c341068e094a422c7490b0d210e3298a0a8b0717bc2c1433182ae06e2017ca0504f2080c02e84b3141e0c3c16482c702c60bb437d880b084e077c01781f506620ee413745e38306) (q (ReplayFast.packedGroup 6 0x104c23a83b904de175c2298045069d02d644288770e5a263c05a8147069612cc50140b5941e1d242c785931232245c48e84c1034228740b686c9140616941bb836681531ab42a3405985021bcc3748a05131e028c05082ef14160de405a82ef06d6056c25581b505c20d2c02c814701520cda05aca0f016a15bc1da8079140502d63ce837d037a06d415682ca81530ed42b740a58c92219a03cc41f05c20eba037ca070d5a0552033ca0d012610cc239821b00da26ac50582e91341017e50387490f2901465078281140612cc04e814905c2204c2c7403f84f203e2017c06f09b2139c27c8a07041e282c017809b0152029c1cb8a0d0dd2019c4d58a0300a2017419981d510161164140808d007e15a2028c4b31405012e00183f6805f03bc107806f005e281c3a486e90f2900be0258a05005e281c01c853d0e920294037806909ee136427384f906a221ac2fe84730d3a084c046809305760acc02382e1037200cc249843b13160974501804d0419012e505888f076a281429e806909ce13e450184d30d7a12cc02e84ff009606e417a80d0805f281c3a480ef041e01bc0a88079007214f403484e709f2006400e804714061af4028804b076a21943e9804d005e0284074805e805f280c1e884b3016a280c503816310221ba401740b585260b440a6814a80f3280c03c8a0b00d2139c54480a30142027c02381b9036a038c07380d30732015c208830b076a02d203cc05d0d7a01a427384f9140e050c21b81b9084e1ba403c839f02fa191c507870707f60c2a0a8ca050dd21e520a1ca0b00d2139c54480e301ce034c1cc8411139603d417a83a681eb114450540b5911e0db202fc1b510161a32026c04d037e02d2025ca0300a2282c02f81bf01420de407a804b05ea0eba02fca031416202c17a805f111e0132019c2ef006606d2090c28f051221aa077c0691416224c43585fd05ea00e43548a05041e029403784f709b2139c27c8a0304f213fc20f804702860074028814b02a20b640778a0b0d42224c3548069010a0482077c3d109660d1c149833701de20420a1c41f141607e40dc8213056612840a1838d01460e642b8420f814a01bc03484f709b2139c27c8a0713fe1aa41078085112e16b414787cb0bfa0df432382811406107c505812103f208ac125420f940e27fc3548a0500de01a427384f905ea1d2450184b3041e084c04680930942202c02380a3036a016c1fa80a705c20f441e38147076a282c2b7898f0c3a050a107c03913fe280c50386a9014a01bc03484f709b2139c27c854d0a9e11cc11e84f709b2029423980391406281c354806f00d2139c27c8211094201b4023820f0bfa21ac4498a0a841f0e1406f820e847b08f44498a0a847b21ac2fe8385047a127402382f5140a037c10780a904a6109c0a5805502a20f1c1d1821e8497196414841f988e60e1406f81f90371048650387cb06fa191c1408069140a139c27c8019008e01340df8290809b000c5058a03101606d4026831f0806283c50687a10ade04842468544847b281c3568808843f03ac1df420f841a1ab4417420d85ea107c37d81b905c2052c02a83a707fa05420fcc01900da10da0d4c13507ed04de0ad8474814b0fbc503406f80de281c12b8a0280df01bc4c58a070d5a0554503406f940e1d2401c806909ee136427384f90a9a153c5448a03055a000400a89a107920a4405283850bfa219c3e9806e814b08ac2ad821301461c14250406f8d16188c5054015940e280c00b8001002a263c37986e906fa1904502859d0b3e1b0414082ef054e051c259806f1416059424682390ade07641bb406f802a005c17782a7028e1a2c49a858a80d32004505403f8eb2087201cca0d05ea04dc03784d909f215342a780390f6600fc3fa80c310fa21ac1da8253075e280a01fc4f909b201bc01c87b3007e04dc27b854d0a9e0e142fe80691002282a034c28f10d60ed412983af140500e6503822b007228243fa89a9030e21f42bf886b0a2e282c41b87d1041d00e623f813703521244034808d0126011c0da803902620d04049823d049500fe23f813700d200fc05282b31416282440081f8814b087c504808d0126011c0da80931406015c303837f0d7900fe03784d909f215342a787b304a6083401f84f909b201bc3d9847f026e13dc05284b31405029650180a5141610cc1bb82e2814b029440780df018611ca125ca051406015c303827906fd08f650386e904bd087e3fa81f9935221f41c041d9848207e2052ca030372181c05281d8841b04dc0d48491062e04c42fe8a090fea030c43583b5075e280a0fcc24304aa0d541ae81b88347056c0dc82e1058e0d2a09bc9ff026e12cc5014137841a06a410f8a07026e1bcc3788648826f12443e9876700de01a427c8a030306251c4a184950df2159c1408a05026e1f6c1a082b3047a0c640da81bf011a1f340d181f903b508f601080230f7e0c0a10fca090fea21f41ac8a0a841b1a8450542018922006400d843e83f31f441958165052a18e20d8c80f0402038c069834a83531efc0fc88011415067613286e282fb058c13c823c81871fd429b40c180e210ca01ac2ff006902c60ab85e280df01bc4008a0a80df281c36f874507920a045018183100e28344a389ab02fa219403789ff00ba100c505406f9126282a034c4f709b2) (ReplayFast.packedGroup 6 0xc66506868512ba05e4265816a8073113c01c429193560a42188c491008214520bcca0d0d0a25740bc4235814617e411a43098d3606e2182c9cb04e62abc2b54303879a0c063c58dba85fb0a0406142f994221fe424041df84f201740ef421f8a76087a174c5870b12280c140805d04ea116216dc53f141e276c50542d985760c52169c2470cde2812168c2f50eb509361268c3d045a08bc60a8a61187d064622c8190843f087c50840e981d2280a165c83914050b163f48768858720f450342b19052280a12dc25b140500fe01f89fe807322cc01c42ab9012281a0a0c141140505560aa8a06854f101c4ff4297900e281a14ac2f5090503f607e8a10852728441e58502852328442b68ac90ac1030e0618a06851f267c508408386ca020a144c63f140d0a1e3f785de82e705cc6d742738c562842138c01d00320d22131c023003e0d2212fca0503fe023212ec2810ebe08c2064c48513561ddc1364087819200a4043425785a636e46dd85251b0a154a12ac485070905360a68a0884a722c4315424b940e1ab426e424589ba281a11ec1c50a8508ce4da89bb143908ae260894e843f1bfc3258acf0ad5086e09a81ba827b04f4508421383b600b43384211867628ec19e420f940e190426e420d941202541c283890e1e037c04741f99c923a043b541d9941e10d452d843080a3283445b805082030c141438100837b1b3c361417d80f601b411941739b6213d4330415193fe0f9c0dd85ef0aa9041650482b3020a038c34e414d855a0e120a1c055061104863aa870a821b0aac16240f98372181c0fb826881df124409840eb940e1d14392858680df01bc50740e987ea076c02a8330805b076c016827481a3225c0b340c38a8e2ab415840b7898a253205ac149016729740ea40a9897201742648738814b22dc3bc40978d4201744ff408d8ea22812045ca111002189c56786cc810b14e440c40838116020a03cca0f0c1201be163872880d30b84129806781261eca02fc8030c6901664b987c90df9014624285230ad901361da844b14760cea025c48513561432024c09d061201240dc4047941e14ec27140398f06116a019c80f068213ba006c00d140500be2fd82da802b1b541a4400d940e00345048256801b00344c98a070e921e52006c015065601a427b84d909ce13e45038a89141a19ec3428749001a27fc0178033140e00bc17a800d13fe1d24034854d0a9e094c3ca8039076a03b201cc3af140500ce10d8093008e1e54503898f0de61ba401c83b510ca00cc3208a0302e611b42504039940e1ba45018a0505ea09e403c4033940e167c02c85e4805f281c02f8015141a19ec3798761051a282a006ca0709f2136400a832b141a1d2433d806909ee139c54486a9140a280c097800d00a21bcc32385870d7200bc11580950c5a18c42ad402f8e920144379861d112e030c501841f051e17f450281f9070a0ab4026400d940e1d2403380150656280c26c8a0d0d0a13dc27c8a0704ae003404984330afa121c24480b8801b00541958a031512281c12b82f50de6263c27c86a9140a136450686850d0219ec03484f70a9a153c01780150656280c02d8a070d5228140c681bd00220034544825705ea1bcc27c812f09b22834342867b00d213dc273854d0a9e16dc0198a0705ea1aa411580950072025c35685468073189409086b9105d00ce239821b0166091412081d9028606e4019810d078d00be01780390456023431b8001055a0b2c0db86410b3a167c505862d112618c42b74039940612cc01c8a0704ae0bd43548a0500d213dc26c84f90a9a153c239821b0f9a02cc0ec827104e60e8c025805d00aa02a2033c6ad0b0d01463b085ac8097090417a83d1078e051c0698a0b076a16040258426805f0bd41958095075a0a8c23980b3070a091412081d9056606e402a803d14160f1c16680eb0bad0056034803909ee136427384f9140e15342a78a89005e01bc4ff86a9140a0214501812f00ce1d245068093011a014405282ad002902960da880b037a016c5038a8909f2139c26c84f700d201bc4ff8085005e1aa45028a03025e019c3a48a0d0126023402886f3014a281c35480970d5a151a052c86b1126282a04bc2f5140612cc50282810ec61d740a4841f063e0f4450781471416193c1ea405185ea281c50182570d522814323861d0c5e1d8c3ae841f00a206e415982c3036a016c1e8812101a612da033c0a5010a00bc03789ff140612cc01c8a0704ae1aa4502806909ee136427384f90a9a153c17a847300ce1b7c10d87cd016607641388273074602a402a821f078d019e5038a0304ae28343a486a9140a191c30e862f0ec61d740338051016a17f404b40b590d6224c50540a9884e034c1c883bf0679025e20f81f880a30bd45018055012e282c18f8877110a100c50783b700a1029650386ad140e13e426c802f016e01bc4ff8a0304ae1aa427b84e70a9a153c2c3859f1012262c1408415083e0eb417a825303f20e1401e82bb141610ec1668493062d0216503806f13fe01a404285ad0f960df43a486ad0b0d01be5038749015201a4503803900de28343a484f709ce13e42a6854f15121cb425180471416281c29e87490e5a128c02c85e50de60de428e82f50dd20a0402c823102ca28140ec8241047e0a5c05285fd016a12ac1a581a3058e))))) (q (q (q (ReplayFast.packedGroup 6 0x1843248a0d07160cb421b45df941e0d9c39686dd0db6192405b8726820305b408045dd9b0a1e32299c7b70a65142644187bf0a11108621087388bb71efc27145d588fe0c7a032c3e100c916de26685b68a6f34ec29b41498292162a2e9c7ff042907c66d78db1047a0e741ca81f08b9b1ec43d345c982c612e419645378a3214da2e3c52b0f8110a61eb82ee86ff060c1bf4421884210a41964387870e282a0b0ca05084e058214cca0518f6091c14c45c38426387a2dbc52b0f1916c6123848e879b091c348430186020f322d6c4670629167e04a85d28b3b1a4c1a445998d66252a2cbc7d3076a21922c9c4b9140507963e985fd10cd01d60f2805500e9145669d8514878b020c0da4301878a0c02218ca0f099e2a1c218459193fe224c3af8718842f02bc10b408d940a1e8c04642438fee14c2033c24300cd14de3c685370b86353a2c7c3c1141916263db87e10cfd10fe5068685137a259c21f457f8d0a2832222c45908890b0e37982c2856f0adc3978c2b08a115f6303864303710cb61968a028aef1c4c38a84ce8aeb14d429c869e8ae71e9c34885110adb091c2a24213879a084c6dc44b193fe2e8c35b84b08ad31ef40f481ce8acf14c40f482c087bb1304259894e82f70f74164817a86a7282c2f783528ac31004271455d864e28122adc2bb087d152617486ef0b11132629d82030991151663c85308a7f281463d824719061ff20e7c1cf0e5e30ac3fb44558b7211521d8c8b107610a9617582a48a6f35ac39845339ad61e0228ecd6b0b99114e35784528a331abc6aa45178d4e114a28ac6a71aa90a7664d829c8a23326c3d4424d849a31c2116c22d18e1131e1168c72801708b400542c18582131a261c2c118dd0ade15b84c287870adc1e141cf839e130a287c287104910f621e81b6861f0c3c502406b80d6280a1bac375142112362468a10889b1134501425384a62842243c01f090d0c361868a0489ab135450340f180c20a0407885488a13224c22788708927181c1fa44558b76124c13b42eb839e0f0a0fecca5057e143c00582eb0a1216ec6388c6503fa281c3af845483fb2e940e781fc8a1f30ac126450d940a31ec123843a8a1331ec502800b048e16f2175c00b18e616ea06ec2eb01b9140e378879e89f3281c3af845489ef0934632800b18e216ea273c64912a5019603280270369138e44183a2816b280c140816501690a7e27f83d084db0254291826c84ff09fc1dd829e84db081c13640f393fe017407944dd92ae14ba26cc0af08290f162d786f4805f00bc1e244d58d5a0aaa059ca030972058c257827900ba02ca268c04300821b0211bc23714210c066c285af060113262918481890200341ed850e855f1edc28485c3055d125624a8a08898b282424a87b4829b14640a644b7840a0d9a257ca0300ba12e422244ab941e0b2439444a3940e1ab41b943fb911a0fea158c2b10d8901161fb8a0a805701140158694893b281c06d8566889b01741bf437386e6281a1f6c09508990dd64e783750ad50f9604183e487530b6c4e582928717130425687ba84d32574134432d816609d211bc3db07d901ee6a3852b0b9501ce19683a880e301cc03884d1046d01c603d80710715126609f833a892b0eb41e34493860e1f12246c7e9100a282429184808913281450783db061d12062408a890651121e00c80210e1105c635a817082b30564501448387c60b6c275828e88db1e742cb423d847a05ca235c59d0dd90c3e5018a0f09e20c3c06a806a88a7171c2e485c31aa5114615b84ae87df058c1f744459406058c38d444398661ef21d7c3af141904563e88114865b286c196891f0886283a21fc723141910f63c9877f0b2d10ee6438c9c886f168421ac46b078110ce1d1886b1006192220dc7bf0745104e33c821283c30784506441187ca0a521d9cc65048e0eca205c2ad0c99101e1d68a090bfa1fd443543b1876228744d189a0880725cc3e4895086e325741b843fd92b61e9212ec9ff0a921554051825c87f721dc435433f8fa60bd43dd41e186560cfc567857882b3055c0f081da80d728140b1802d0df620440358158846328140b1881104620b6c2b54305860a28421fcc80101d90fbe1f78a0287e71d24356873a82bf280c0af83ef897209d21f6ca110a760a4a1f4c52d0ba90e06324872507010f9e31983a8807306dc2008038835f30540d743d587c6117c3b943d185c212e4222830887970b841638338853f12fc14f43c99412127404980c101710d3e1a0834e878f282404a852302990efe4ac874f110a269c2b9436f9b5e13d42a1836f038a1e3a13dca110de209ea1dbca110de60a821d7c575154a15e21d1c869158e219a1cfc579027618ca004c9d30ec625c4004429185222842186c24106190e461a083470e110e364b987f2870f223c30b41dd92c207721c2c6150c6a282a0f8c1f11435026e053809b03b5050e50181e502850e062ed865881a31f24068437b850212521bcc62f140d0db624882f50ecd0d9e50386ad07f10d763df877086ab081450386ad02a90d3e159831a85632aa435f40579406063402b82b083bb1efc19941db9406076c51d81dc8677080c20a43338d5a02da198c6d70f8e351c699874c864f27fc2fc88930ebe1572192ca070d5a159a148c8b70521084e2a1800302e5056610981590371) (ReplayFast.packedGroup 6 0x2d650783df095502c614080c2806700cc2ed8a0a815f1d7c3234071940a058c2c2403380661ab2024ca0f0c1212ac0da403380661f3c3e880ea806700cc038803300922814505829102c614ec3a283a30f22188430c870b015e02cc50240af93fe224c12e838b0a8d01c650788af0781012635683728067282c1488033140a1ab436987430b0d00ce0198a0f07b6012400384ab1412020c40584ae8093282c1488033141e0f6c4ff8a0b095a012450284f100de01c4502853b02c6001c504836b075a1d0c17a818d08b2062c405820b05560b9c07e84810a9e153423185470a260a043f886fb07ca02bc0834071810a28143a18a0f07b612b42a3820305020c3a025ca0507de01ac02d820a8093077c4ff403585021222019c0350066012450286ad0e860a22024ca0b016a28440038a0906d6020c40584ae806b282c05a8a11006627fc01a81ab010a153c2a680c30ebe28140748742806b27fc50580b5142200cc17a84b30e861a140038a09075a00d40ef89fe806b2814058808512ba1a8c140803509a20d3c0354035941602d450883db000e282429d816306d60eb43428743115e0bd4259818d0316152c405820b05ce03f411d854f0a9a118c2a385130f720a043ae87630fe21bec1f2831709de00f402184d1057606e4376896712ca07bc12480af0b2a07240e34033809600cc502807103060522019c071141602d4508804b0066153c2a680351412001a01ac27900ba0bec02082f509660eb4085834f01de0bbc15683450686057401a85e30e1a02441cd81448067012c0388a0b016a2844121808314120a1c5058071016a28440258243010628243f480a101760a54079803f04f20174248818305ea12cc111804909761f2401940718096024c03840e993fe282c05a8a11010a224c020818305ea12cc287858714121b6c36e83ad069e03bc32483430c2e0abc1fa806100e1021644986b3128e1ad4227886480e3282c4ff800911260bd44578743000e1ab44ae80b10f2a28243ae86db0dba042c2198649107e156415d896d0b36063a025c08501d2012c3a186d30f29012e17d800714120eb4342874305ea282c05a8a11140a04044ae86ad09a21b1c1a78071115e282c05a8a110e861a144ae86ad0d8e09e402e8007141212cc269809d07ea0b9c0fb804b0372070c0b5407185ea28241d6834f140a020c13c805d05f612cc269809d07ea0b9c0da81f7055a01c2074c74301d21b4c3ca40e9810a001c5048a0b016a284422c83ad0d0a1d0c17a8a050106202c156895d09a216b2038ca0514120eb40dc8203013e01c2042c9ff03be281420889ff1416224c0038a09075a1a143a188af12ba1ab438580090d8e04ec04284650a8e1e54168875d0db61b7415d843309ce15640cb812b031d02160038a090d0a1d0c4ae86ad09a20eb450580b51422024c17a800714120d3c3a1895d0d0a1ab409d86c713fe00244578893096602c43ca82810eba1b6c36e843309ce19242ac81970c2e045c0c782bb062a0c4c22f83430096137c18c8085038607cc074418f93fe1a1421f8595075e063c2058632882327fc5058893000e28241d68743016a11642a584110b0e219436d844f08fe001c502818d141228440c582e708b21a1404981fb12ba11e4233804b0ab60b42208c4590e8610443a186db0f2910462c386dd0c91102e2f785548293282c50789d90da61d1414b87210a0e1b644a08215096601743ce814880c7281429d816304162044187806b0c12018c2bb412d8972015412d85c9050204b21c0c05b0b910b163e78380850f0a1c1eb82c484ff14e413f41ed8d5607b20efc6d30ebe191a01ac4b3030600d40ae81de85df020c1d682ef081606d2200c725052d0f9e3e7824a87cb20b417043118cfa146c18843d9915e126a1ebc6db0d660a5a03ac2e100ea06e21d3c02300420d5a1bfc01900360d5a148ca110dbe0a42188c50106910bb6504820705ce1312157ca090e1a054c303809107360e22145c5eb0bb20f62121c2fb0821088e0c1847708d20c4424941ab87b60a52086c10d190505e61f188b7052505ae50686ad12ba1a140bc816a834f305433e824283430abc6c64139986615a2096c185018500d60418034821b130c0f487b082030bec1f240b58dbe04b2058c6ad018502b605881b8812700ac35680c280570d9c36d86dd005610042718a0a805701841408367040a1b7c3698a050716024c508853b02c61fc434a86fb015a00ac18f818d030620441ed83d70e5a1b7436d87450ec202d450280011016147c43287ff141502d639285b513fe0bb450584290516282450682e7140a058c2da846b13fe07dc17680b5037100ae18f8163000e0b8417a8a09074e08dc1638463037200ac09840b5821a06d2049c36701261b7436d85611415024e05a809306ce1b7436d828b141502d6505838b01261f8c3ef87e506ce1cb436d874500c20e8c4328689089e16cc50484370966283c140810106fe02d430381c3141a22bc1f341018b422832049c38b000e0d9c3698a0b1412283c506828100c20e2c50282f50dbe284439686dd0db6081432483a30d120404248837f02061ee43038523084e024c0d381ab044504063a281390b4215fc41f855904d2068431d8100886f0bd43dc834f0b521a621c5c3670da628142ef81630e5a1b7436d82810e8a)) (q (ReplayFast.packedGroup 6 0x71c30882b904dd0b3650680a5940e14f41b387eb0149043605d810c84bf392412f41f59b3207d215ac35f0bce0ad2124c35f0c220922164c40b0f7e166428442c38eca092a0e8c95b0f8e1efc20581d084df1f642f6817b03960524177826e853f19ac0bd8611053e072a124c76503be05ac1258248857f19ac15ac17b0c220ad414fc76504960522133c3ab04ce0fa20f4c3c303d2280a09cca0305d604e2143ce4f07a509be727831884bf393c16e416b9c9a05aa125ce4d0631088e7108e34841734f428c417b9caa05ea0cbce55032d06de3fd81b683eb14740db41f1879e06da0f7c7fb0b9d068e3db8d8e826f1d642c340ff85021cd2031c0631405012e0258a0281d30a1c50340af87ca281a054c3ff1405021e1ed82c280e302bc50340578ace280a012c02d004a128c024ca05141e280c0388048804b283401284a3140a283c2578a0708b2029407983ae8093283c02b8a0309a60122012ca0d0152283c016836b140e00943a28a030972128c5028071095e02cc0b1880b081a0ba4356824b0dba1f3c21a4025805a281c0548a0f004a04dc1c2852b1a8e32945c783c318ca0e7450585db1a660afc2e58d991b8a18541b2822d1c5a280c61584b903d231b418387c50e9a1fec25187490d5a281463d80ff0a7612bc1238279190608dc149848b1c2a021c37d86911caa03a41de81931b0904de0548a0f004a00b429182f9040a0d9a012ca07004a283c50186ad00ba128c075829701fa281417e86dd0056175432481ed086a283202fca0700be18d42e982968223220c20d40e99a6612940f88413044500965058b8f078631941ce822d141a00b40548e2d141e280c61581e918da0c1c0748c1512ba11446e281ef1a8e14ac25c805d1b32128c5028c7b0a7e14ec13c8203095e058c2ea8c83140e329413e807b091613fc22c81d51caa176c3a483f71a6606f426684a50ff604dc502820304f214ec24584ff05c21bec03884b90c12021c01281a3053e04c40fa83b907760444137413780de03e434085430446361443e813683df00b4507838500be18d43e487ff099607bc2518a0483df148c101823b09920b0a074ca0f0166281425140a98946281c505802d141e281429d8a090e921fa443e8a0309720174222872b0f0a1e4417287d3053d00b65c783c3087e31941ce822d141a281c5058a111b8a022c4008a0518f6143412380a913fe2e8c35b82cd0ca6224c05d8d331b0a103c63685c5190614fc28b83cf05821f8429b840504be18d42528d8d038e07bc5078a031422200425c808b140a087c10581630ca6282435087d3059a021431780e90c1600b418f805b03fe0584215845f0f7107be72a81ef06061f5c652875684bf284440080ec81530d9c5058a11100218d450688b7140e022c5028a0f0de21bcc0768649076a164c50184af02c609e402e80a9088a0b2416383c110160bd402b80a107a2097a231ca11134627142b2429f82b60a7a0d3cb8f182a114463d8c65034d06f62d281bc8893133c0738382887f284426a440d8eaa1032215ca0f140a058c508820b043e10ac0b044378de6140a05dc0bb140510a63e9834a881b1ac42d0402f941a385420c802e8703280c507838100910b066158a0313fe1adc1ff42238a6e10146c6822284172844206856a83e7284445b856a83df184415c8e151c3e07bc0f982c10832065c716820a882309e4056428f9422272c45889a90fda0a3a206cacf0ac5088e3358da30c220ae426b87d90bda05ec0e58149097a088c70a440b8d6a1f0c4a543038b5e0c0a0e3c76d038d10166cc81b683a316640e842d393fe224c32e41d38daa0b4a0d3c75703a600140d343ff971e2e8c1ca856683a731945028c7b048e0ffa0d3cc15171e069c0e943ff86261d5a1e8c01900360f421e5c3cb03710fde34886d518ca15cc34882d385a60c421f7c89308190f963a486ad05110f5e10283668793204c2b7413787460b943e98136875f1d242028648873b08b40054395971e12c214ec7fd0ada0a72152c5891b19088e7268419054907ce0f982228583077c2f684191c59074e0e982c08717200431a40338066281a0fcce4d1c3e38d40fc420b9c6a072c727820a83f3077c0fc434d916e0f02182ca111002230c1824345831e072a0f4c1e9056d0c6672a84bc862b110c24741f19a6614dc0f843138a6216742b342ef9c2a19ca161c3e30b1d0af650781630a7613c4215876e855f25144a0858a855719242df41eb82e607d40f542a59c5a283c7268e4f1c82390c33c8e350892170a0f8c4a503e1088e0cb8222806700cc50641e983d2110a124c149039507c66c6824883d707c400181ea849306dc6d1835f038e0922148c7c9111e185a0e7c3ff0c9102ee0e781e9017509262f386110d05090e1fb85828393387c0e441eb9b5e36c40b9839d072a07aa111c1cb1c9a082e25e818e83e70af42f441ef857a38ea0efc34d0bd107261a68e3a838f36a46df41b79b4e17420d5c5b90b79002e00585ba832f3a042d1418f9d02169a0bdce830b4505ae74185aa82933a0c2d34145876a0a04290406380c6283a096c6011405012e25c804a825704b4501411788da06da085c549140d01de27280770791041e2cf8a088203172450140fd8abe281a079c2c3140d03be400848c81d70f5c50340e982f6283a05dc2a50f79) (q (ReplayFast.packedGroup 6 0x2834356857f004a22bc206812104d216a450186ad007200ac17e805d141601cc0e18057004a03ac057820f0c92113c502845b02820aec170816f0871021601c85e114162824429887d0fd21104506402b8252048c0938a0b05a600ac50589ff11260542039c803051500e601c8a0910fa282c1d1817108721f44200403982ee00e402f8a050416280c50580570bb603ac2a7854d030612cc24882f501261ad44a38941128a021422783a313fe21942fe8279089a12bc02e83770f72078c0f38a0d0c0e09d41a1869f0aea05940a9824f073601ca049c0571406282c2ed80eb03061d1417a80250a8e0a5c058802b0dba19241d185fd0126282c01588930ab20452049c9ff089a283445780570922282c01281ed035a0b6408b403982ee00e202fca0301d6015c259874505ea282c01289d90a0e1b4c144872109f20854085805f0d6a0a044ff879d02ca156402e82af076a108201cca030d5a02c402b8183141a0a541f182f50922024c505802506ce03ac36e824503da00e408b82bb0492282c4498558849327fc22683a3035a1c020bbca030d5a02c402b84b30afe0c8c505836705ba03ac36e802b0c9207b412489ff00ba0e8c2fe8a0d004a282c32483f1022e0aec356874500ae196c4ae843d0b4a0b440dd846702ed0926505844f0c92224c432420b94160c14012416b82d619cc10542458fa21f3c122420b84be05240e541f98f5e14ac3bd41d189ae14c40e840338066280a05cc78d017100d629981f5016a00d20fbc9430d41077e3f4835882571fa43cb411b9b8a172c2db81f10cd60d7c09540b983ea1dec0e38034812302441c9811b017107263c387f6837b3054117866b016a36bc6d884f50cfe217c1888314834717f43dc41739c561f645068e15083207e20b8c0570d66251c0b8405780ae128a086c87d0fd221aa031c5cd079a15142884059874e0dfc12c4057804a283450580570176281a02bc1c9141a00946158b8f03be305422883c318ca08b4286839d140a091c63d81e90cbe1ff413e895d1416280c02b8279115e080c295805d140e077427086ad0e9234cc6a3807b04561d346cc80590036098c0ab82410a62075437d87e1037a38ac33f823d0a6607d405a8ca5014a0a643eb81a30572043202cca0300ae00945068a0709c2257419987d3115e1ab41158d990fa20dc40ee805d0a56281410181df141609e40318ca500b238ac41081630df6240c48280a3013e07541de856f079607dc227867b04d1018e50680a480b30724502824718ca31ec5c78a0d004a30ac0f4865f0d220f0c116850d0ffa22bc02c8d47099a0e7413e84531b8a077c60a84511416280c699867f0a6607d405a861105ae09bc0318d850ef60c0c6d1817280c7351c502824718ca31ec5c781e90cbe1a44699867f1b8a149432984d7174a368c0d3806282e7135c2a0817304e20a620efcb8f07860724632822d0a1a0e74502824718f628340128c2b03d2197c3fe827d1416015c20c81df1a8e01ec0598e2b140e0774699874d1b8a366410580a51419082e105867f194a1a42105c52b01fe38520efc8af00b107461528da2817725744578333076e09ec3e782aa80af27fc5058a07039231945c78c7b17461adc0e88057140a091c1e1822d0a1a02ec32f87fd073a09f40128a0d115e0b2469985170fc214540ef84e11a8e19fc0128a0d09c22814123820b194a1d5a105c52b0a66194c6c2877b038e07d46e286110572009450688af059210643eb83031c2a04020fdcd990345077e01289ff1416281c0048a0d115e0efc400895d06661ab433487cf09ba0df41f9875d07f60ec205ac66b038e149405a41a38346071c6d18256834318440d041d198560e520e4ca0d004a22bc50381c90db61b7432487788393281c14b86ac83430ae4137410183be07240804197883a38aa095c5e70c2204aa01ac35f0c2200d20c2ca0d1c2a10640ef812b8eca04060bd824b0292072a07fc533036e030c1af8d850bce149414f40638fae068a01ac76503be065c1258344805b351c33f402580c600b405780ff004a27fc5038a0b0e92283c50184ad140e11fc04285470d1e00d207fc0ff141e00b403180af140a00944ff8a071416224c3a4879504060fe411b40ff804a27fc5048653141503a63a6867f0a6606dc074835f1b0a179c29282be81d31dec0fa81c70569030e299877b03ea071c12440b59b0a1dea054c6ad105d018e5058a0d0152281c351802513fe02a40318a0701d6224c30a86170bfe0b12031ca07015200944ff874501d6224c031828101fe030c36e86b50ab1018e50780af140a00944ff80a901d2281c05a812b140612e40758163005a14ec11c87f1057a0f8403140b5940e103405a86ad1172091205aca07081a0f9c3bc406393fe224c21985fd140a280c05a8a0f0972058c29d81010702018402d81bf04ba018c2ac86490c2606140fd40a98152282a086cdc50c2209bc26b8da30ef6068c6c281d10fad02a601289ff05ca02bc502802d140600944ff8b8f17461adc63d8c2b072a04341e180bb098e1bac12387fd18ca02a43f08ca50eae082c50382cd001609f42298203141a283c29181a1070a08ec1f1849a834314ac01289ff1c5a351c3d7853303410b963298a088593256c16442dd940e1ab407e41a19b8a176c3298d330fae36140d0830303ea) (ReplayFast.packedGroup 6 0x1f3c1ba80ed140a045422b8355090d01a650582f5003e12cc4ff805d00d2022c5064069940a027c20b80f3142100ee501811700fa03a410280a501fa0cbc3248a0510ce17f40348a0300fa03a405280fd0c92219c2fe80ed076a0cbc502820501ea282401d8a0a80d30094505805700d204cc07f857b04e6078c04b84b30922080450487b9090a27fc03384108077045c5068265044201040f1809713fe09e423d80ff013e0284170803b03720d3c059832100e2283a07ac1e701d31ab40aa40c99412283c15982c70891023e50483ad011e06e40ff817d055a0e0a040c0250542282a03ec1211415013e50587c9022101365048a051416148c0b580950e1e0e44306832b075a25740278043007a010401b808f041a0b9c00282b30c2a0704040807d00fe0e0c501818907520e640698a0702c2089407a82b10c92076c02686cf0d961f9c2b8404f94120eb4027834f03ba281a027ca0902d6148c502848714120eb42118a050a460254008816b0e1e1c2400183910c1a14ac1a4804f0a5628245028d991416091c63d8419075a02540088d8500fa01440b58ba318ca18345018c2b05d608a45038163088600540ac84e103ba38ac32f836f1a8e34cc3fe8e15194a07f4064404f81f208945028d991416091c63d8419115e02542918137039602040da8dc51c2a0144027816b174631945018c2b00660bac5038443002a138435681dd194a197c1ee8d471a661f140bd86910672065c07440f9865606e44578a03140e015435683dd01f207520b0c42306650326348811a80bf3194117822d0a1a282c2928d991b8a28141238c7b0392017c22180c90a62068432f874d00b219aa093c87f03bd048e3d581a08183282429180d70181005e2928a0a8023004400b812681ff220c42340018a4a00040914035806a000407f40c3837a282a05cc0b90002030a075c0eb02c100be00d802e83a3148c38f8a10816b02d450540ad815a09ea0e5c3650002183a099c2f500ad02ae08b80aa825704ac505412f822e04cc0978461090a0742064cc65019105ee22a807a80d301a401241498bce1e340bd866b039618441618148841730ac08b84f6806730ac08b8c65049900ae019802a831f00cc0154149831e00040a44039800200e2075c0eb142107de0fb8a108237000408d41ed869a28420d0c001034105ee000817a81d300040744101800204020c2c0010309079e21b8a1082c3058450841e38d4228420f0c001046d074e0f08a1083a3120c50841ad86ba28420d4c4071421069e1df8a108347000417c4097812e28420c4c0010525061e000823a83071ddc50841778cca28420b9c001031103b60768a1082df1af4508415980020e920a2c4fb142105061b48a10826f00042854111851a2842082c9c9142103f63798a1081bf22dc50840dd80021412063c001065102b64668a10814b1bc4508406994160a3c506405f845e110c32f8dc51416366429281c903a100060008a0d0149014604c80dc805f006400e84748003000450284a2801b037c1c44001940e031c5078a0d1416000450484370e9500065058051001a281c09b8a0300be12cc0b585231416200417a820313fe09e402e827f02220004081818304ce019c248829502b201a407e80ac800337140008daf1b3232940b58c65026e2e3c1e1822d185607a418387c5140e031c5078a0300be361412384a318f6197c3488a0b1c56283420c8ba5022234cc29b866b0c2214ac1c58d470cfe1dec6d184d70fb2115422980fb0572179c0d387d70aa60b3c111825f1c920a1c0e5802e81fb13f41bb840f02090006505800100a3224c503880101da0d9a000c001018e283c50184b3141620044e582f513fe017402880f39002281c16e836701da0ddc279814480a30174051809f05c20ddc1e44001801a281c0638a0f140612cc505880104062834120805102ae05bc27582950d5a0554079853d0e9203f44c58281061a000432486a0800327fc02e80a1013a0504405846b000213b20b7c1c5083e12841cb8281014627fc11388930351017e0c387d100bd04de5058a07026e224c40086ad01da1d242c341539406134c17d83c4826f054c5048a0313fe134c04183ad05f604da0a9ca03140e001a09bc153036904661018347068204da063c16f1412132406386e106ca281c356815502e6281c08c80ec82e727fc0b8ca0309a609e4165416f940e001c501416b806600aa0b2c9ff14161e5c44985f5043504d62c887990269054e06383c682a30df45084137884e099424c808e825305cc507412794120b9c24a410f941214a410e810f0711037e06f8106824737143fe851701f60d7c2f3817b0396052412587650c2219ac3c6874d0e56351a090c8011421016629b878d00b21f8208cc893141503262e680aa80e32844064825280a3280c37480eb00e2015c04a8051022e045438784b6822f00cc0154071896601c44ff805d0dd20de435e809c822b1ab409b40718dd201c2085c2850aad03ae4e78a0a816334cc29581fd0b95005611683070876005422140ab98ca1ff40e9829c8127281c3a48794810b02ac26c4073812a09ac296821c80bf2834505802502320a6a015c02b140d00e63b2816a8057021402b80931416176c1b68039140600ac02e84b3092201cc0e182f501d6017c3248a05074609e40d180ac8127)))) (q (q (ReplayFast.packedGroup 6 0x140148a0a800b01641da802b1412282c023803f0f7e0d0401b80210046002c0b586ad140601a400f81270012004c60a800504ca010418e815d05520c5c15d80cf0e4e1e240d9833900b606d40df8071011100160958a0b0fd21efc1a08005182a010418e8317141a042415d80cf0e4e1e240d7819f115e06ec1a580d903b6137414080f102ca195432b8233085d004e02c801f0016080c0158a09006e00fc3df804714161fa41da8a0300d2005c3568a0b06820084011853b058e12e40b1834b079627fc030800904ba283450588af06e2137448289030b02004c42688510c621cdc2a340179c5630ac00b8d831a8e02c46cc80fb004204ac1888a0b00121ab41da87e90f7e34cc3e787d1074e002c0b5886b00be21cc43d80db13b21d7c2fc873b0ae21cfc428881509b6199c0e788c70a5d01c6242842e803f007c50140698042008c507806f0a760b1c25c816307c60f2c2678a0d00b6111c4ae807906c206fc3cd4063845e110c65287cf0fa21a44031865f0fee31ec24e8ba480b3011c01f87bf068200dc0158d831412351c010802300b2011c0348a73141e1c9c356822b115e2832034c341006e08445014059867a0c240b48147019e38ac501834100c2005c0588d9901f6282c3f48d33074e00841bb805d054e27fc0938353063a0c4460a800b02d630ac02f404f994a1a42023c02b1412001c501403f8056282401f87e9141500fe43e8866806f00ac50487d30f0a1fa4505402b8016148c04a83ad001e00fc01580d501ce0384072838f0c2a282c01b87d30b2e059c19a889313fe01745014037801618543e38365069e112c1a5871d006e059c4ff881705ce070432485f100f2280a015c00f0056001c501402b8016008c1d6800f007e011c1a082b314161ab4010804f00161f4c17b82f302ce224c4ff8083036a00ac3bc8a0c809f0d3c3dc8037009e01a400583ad0a46025450587e905660d0416380d3141e0e3c17381c10c92280c00f837700b20d62034c2f108960d2c12889ff00e2282c2f8806880e3283c2188163140501a639387e90e3a208c40f842e80b3205c2f8404f8e4e0f5405b8a0f058e0762023c1cd0f8d00fe007800b075a148c10184c1007e002c1d687d30f7e1ee4356860307c62834457806f140500fe01f86150f0900fe02386ad007e11a423780dc808f130402780590d5900ae1f18047115e2832007c00b075a0254291800d0c2a0d8c1b28a0b05660e0c07180e704a2034c03483b50b2e21941a8831b006e06d435681c1001e192418585f513fe00ac501406980160eb404a852305660e0c06980e300d21f4c1088a0280d3002c1d680950a46003450586171126007c50140598f762832027c45d08e21ee201fc961129900a600587c9111e1cac3ba8617141217f429180950019007e4ff800100161ab400f84b3000e28240418029007e1384506401f8d5a282c4ff80010016013c3568a0b000227fc005872b068201640008341003d0166507806f058e12e42148086809f28242918095010600a41d682b3001a0e0c14880d300561f4c50688af0ef100fe2698a0901060bfc29181b106c6054a015c34106961c9c1ee88af141900a6507806f00f214ec1638163095e12e40438029085a1f241a5401f94161fa43568a0d115e25743bc83dd0fa60ddc0c9400180161ab4506802b141e22bc0278d3303fa14ac70a8ba51406282c4ff805d04f238ac4ae83dd0002027c01f847b076a007c0ae809900221fa40c9401f93fe280c02e827900162e940158a0f1c56283470a804f1a6614ac0fe86ad115e25741ee8001003e080c057808c800310640b58c6505d608b46158139060e36645058a03084e091c1a481b902ae0cb40ea8c15014e1fdc19d85cd0a4628246c180070001013e0158a0f141a22bc50586ad00161efc4ad83fd12e20e8c01dc16b084e080c43c888110ea2824291860d0546149c3ac87470a8e1b040b687d5033100ae501800b084e27fc10182790df602ba012c0d70371002e501802b0016015c012806100ba28ec02d805513fe282c090889301da06a415381150076013c3028a0c809f28141508a0f02c6048402b8a09012a074450681f3043e0324075808f03fe085c0a680cb0289009650583d700760484005805700561ab40278a0d01be06b40f6895d06e2022c23180bb004a1f4c3e887cf0456283c1da81a9027a0544118886b090a060c08a81f3014613943878219020a0b841e583390da2051c15d814103a605fc0ca87370b0d00ee09086ad02de0dec4ff889301d9009609086ad01be07b44ae80bb0fa61f443e7822b141e05a40a883d101d607ca005c03b182a08bc0158c65045a002c6e2804f1a8e12cc0038d85004a013c0038069141604840498205014a03f419780ed0c92224c04b873313fe05bc0384025971e00945058a0d0102176c0d382b70a560bd42bd83b7015a20fc090808b08c608140768d33060e0ddc3248c2b12e225b41fd8a0518f610241da88930b8a0d041a3809708a20b54054865f0ea62e942e5842701560c4c1d981d70e9a01643d781f90fae07d40e3830303f60ae40948a0502c6109411c4071940a0ed4449847b0a3e27fc0908a09012a12cc17a875305f60ddc0b4834705c203ac20f812f141a06d430f82ad018a0952034c007141200ac505812100d2078c0fb889302ee) (q (ReplayFast.packedGroup 6 0x15c00c84a3140a00040018653141500865058d990041008e01287e90b2e2834011833f0d59009617a8002804700f40298023004a0d1c2608027066e282c35680290e92002c144804880531cac001402785ea000c01e802314161fa43c24025868e22bc30d84c112e60cdc17a87788047014c1a3801d003600643e987bf0f920cdc18b84750982117450788af06e100060028000804307bc0db85250bb9007e6c28d9903e1004e5028c7b0b61003632f804e80072834001800b140d000e0018a070d5a0dca001cca50416045c019850d0f8a09dc5048021140e281400f807b1a8e091c63d8c65185636146e2802d1b8a32941058a03022e00cc28687c504ee28240108a07140a007c03d8d47048e080c63d852318ca30ac356895d1b0a12e4001841903ba0ccc69987d314163664295874d0f1a030c0f88611057200ac02a83470672385420e81010052061a001ca031412281c50284b902c614ec652852300ae025435680131c5a281450181630a7637141058117006614343e2827714120084503800d003e01ec6a38247040631ec2918c651856305411780571b0a0f8c01181790cee01bc30a8a0b1b32021406b8357069206e422180030cbe1a442db81f1004e185c1a883ad0fa634cc01e867f01860dbc3bd812280271de41d680c9002636145048021140e045c502801f0f7e14ac019850d194a1f146a38d330e9a1e347168dc5041609dc03d824718f6319461586ad182a006c13880631416366470a867f018607c43bd8025017100b65078e2b03ba34cc6cc852b0e9a1e3406181f10c220ae40c2402b80ae0014009c1170406015c21380010c1a004c3ac854680531efc2958a0900ae0eb469987d31b8a045c6328c2b004230546c2800304e200f4031836f0f59009e1da889301ed007e1ec849b141e0f8c3e4852304060e1c0c3400d940e1ab44ae8ca5001a283c45781dd080634cc6a3852b1b8a02c401387c50e9a38545078021140e1ab44ae88af129e25c408b8d991416077469984dd066638ac6328c2b182a361400f878d03e20d7c0c286110cd636bc6d884f510ba216412883490e6e018c14482471409009e01983730a190036015805714120eb450481170a46015c04a8a0700422574006836314161854013821906561ab416e874905021b04014862106b227fa015c203140a081c1028057064a27fc00880988053280c04c805d00fe057a013c0cd00ad003650184b9140e28242918057012a1ab400680270eb219b42a38a050502061c29d816300d60f7c0324027822e015c50480950a46003450380210e1e086401380570d5a004401482810e92151a014c04b0e920a22013c07f004e052c0a78190804b19e46d182130341008e1f188af0045008650580210f7e138a011c187141d0086010800b140d00860108057031e099450480950a46009409f80230e1e08241028a0500ae00c419289fe804b015c010802504060bb45038a05006227fc2e086b3141627fc02b8893064e18642194025940e063c504852300ae06741958a0d140609b40088265012a0eb40208025020e0e24006810f00ee0aec0dc800312ba00a406e81a307c602f4507857907d6247416f804500ea047c1d0402980ae28240c7809504ca00441368041075a148c012800d00a201dc08780210372280c0c78057141a0994306804100ea047408f80bf0052127c3b386ad067e130412d855d141500a60148a0300aa286c09684a904b60a0c08585508053280c25f8113028500960c78a090a46015c0ce82650c1a280c1368021075a01041b282e71416185401289ff00520d6406082e10642016c098834f092e127c0d2861900ea0c9c502883b097e0fd2014c18f1412099c30a8a0b00ae09b41738365141a148c0ce82650c1a280c01083ad008227fc1ac832100b60d3c30c8327140a01343ed811900ce0fb411f8a0f04b615f425340258062015a010c0211405008e50480950a460bb43874021940e060402b818f1412002c29182ed033a066a00fca0f1c5610641c6802d0069005e25080a3038a055c0dd8397026900567158009000a0004505889305c500260048d47000a002c0b58427048e080c6328a091b0a148c30680730a4e105415187590d5a19b41308c15194a151c63d8a031856082c1178281002a1f145058d9904fa008400f85390a6a13a41ad802307c628240e183ad002e041a011c3490372110c04d80850cbe283470a84791c821a444ae813b047a046a010c00b02d6080c00284271412183435685230eb2151c1408a030cda0084005800502d6080c2138a090c1a1ab429180950eb2151c14080011416224c5068527054625743608043027622bc3b18261082a01cc29c85350046002c0b58203000a109c504860d0d5a148c3ac800114160a8c293895d0d82185431083588047037401182db12ba22bc50588931412025429187d30f7e15d41d68473062e0c6c23282bb06e215e438188fb048618ca011c3c108fe11f4434809b0bfa00ec0dc83890bae01b40484021826e031c20f8024803f0f8c0b58203084e282429180950c1a1d642a382810a4e19b415185e5083e06e41d681c300da0e0c00bc2bb141a25741cf401385021d7c37d4009941a005c0028001112e1f2400580130012282200bca0f09c1004e10185230c2e061c3568086801300140688000800b) (ReplayFast.packedGroup 4 0x7c1af85e71a6614ac50184b31b3215342a7847f194a004c33f80050ef618446d1803909ae0c042a08757058209e402e844d013a07aa00ac0071412281c0008a051416080c50181e1099214ec30a836506c605c440589ff11260054432886b0fa617f44a384650f72012c3a482810a8d005e0038a09140e000450282031406005c50783db095a132430a836506c6202c18782790d0e27fa008c0071412281c000801102a5005e5038a0d09c1001e5038a030002001a002cd99000900366328a0518f6091c0064015800203bc41340058a5602d2001cd330b8d000650684a314060004502800500aa0054457802505c2000c356895d09360ccc11587d3066e0ed40868a0a802b283c0008a050006015c0028a0b0fd21cac00a80030ca6282a00ac9ff002a079401140158fd2009c0c940018a56002c0b58a05048e319463d81ab04060094001801b0d5a12d40158a0502ae002c120801b0406000c02b80011416005409587e9112614ec0148017046a05d2015ca0f1c5a14ec0ad8e1513fe2e8c06882eb194a00ac1168d830a1a1f1413e807b1b8a000c5058d990a4a1fa407d833106be0522014c057140a00040e28a030016080c0018a0b002a04ac2c6853b024a005a00aca05002a015a013c3b5112600bc4ff4005804a015c00281b8804b))) (q (ReplayFast.packedGroup 3 0x547158a0f140a001c0048a068027000c00a8e2b141e28140038a0700320022001ca050406001c5048a070002280c00d8003031a062c23c81728007282c2ed8ca5002a38ac5068a0f083238546e28007041605ac019850d140a091c63d8c6518562e3c0f4865f0ffa09f400b807b1b0a351c001801f06be179c699852b1412281c0008d991406004c33f80050ef618446d1803909ae0c046d78db109ea15041cc875706920b0414c8279089a11443038c14803700547158a0d141e106470a8dc5000e082c0b580330a1a28141238c7b18ca30ac5c781e90cbe1ff413e801700f636146a38a071412000450585db0006) (q (ReplayFast.packedGroup 2 0x38ac5068a0f083238546e2800906fe001c503800102d6281410580330a1a091c63d8c651856004c1a480170206305411784430cbe1ff413e807b1a8e00145028011000500165d187f7001a1334010835f0bce36142db801914160a643d781f9000a184401c830107de1f5a00cca05000600444ff40098006) (ReplayFast.packedGroup 1 0x503800b0002281c0018a070d59000e3a482888003001c5048a07140a005c0018001003a003a000cca5002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000600024000000000000100440a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000600024000000000000100440a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000600024000000000000100440a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 90, 100, 154, 157, 173, 174, 219, 235, 250] 0x4000800080000000000600024000000000000100440a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
