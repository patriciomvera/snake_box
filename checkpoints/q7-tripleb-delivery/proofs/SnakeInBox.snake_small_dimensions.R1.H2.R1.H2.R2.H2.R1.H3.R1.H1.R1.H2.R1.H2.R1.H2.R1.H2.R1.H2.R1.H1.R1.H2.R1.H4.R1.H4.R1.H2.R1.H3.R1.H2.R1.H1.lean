import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee39c6b877)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xeddd43a6)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x139842)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1328b4)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd5da4346)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x79072)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfc5f13e0)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc7d8830e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12fe5827a)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2844f897) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1358ba)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x145e84286)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 17 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf55e3258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc0d7a2f2)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13b8c6)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2744d895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdcdb224a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1428d4)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1025fd3f8)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x122814)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13666527e)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63cc6d8d3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11862926c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe75c7250)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x110a1f) (leaf 0x14be9028a)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbcd722e2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a8c4)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde1ac2784b)) (.fork (leaf 0x17627c4d893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ae0e264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a815) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f73ec)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xcbd9031e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13365f4bc)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba354668c5)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11562326a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe45c124e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x20220438841) (leaf 0x148689510)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x7)) (.fork (leaf 0x12e25449883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf95eb25a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc4581300)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12be50278)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110619268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdf5b736c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xea1941a825)) (.fork (leaf 0x1422644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1318b2)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x123816)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1386694d0)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11a804)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11c63126e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14685c)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148860))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b826)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12263d272)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd7da8248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141852)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfe5f525e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc9d8c240)) (leaf 0x15e2ac4582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13e84c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1722dc5a8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11462126a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x144858)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf75e725a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xc2d7e23c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x129e4c276)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744681d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10e615428)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12681c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1035ff3fc)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1376674cc)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x129822)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14ce9228a)) (leaf 0x3e83f07c0f51c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 6 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12c8a8)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11d88a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x125e44274)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10c611266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13ee764ea)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x130830)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcdd94242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe65c5250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14968b514)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 40 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x5b036)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xc658523e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12de54278)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11161b268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe05b9370)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x144e82286)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b22844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x106605262)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd4da2342)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d280)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb5d64234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12a8a4)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee5d53a8)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb8d6a236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12163b272)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e2744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x124818)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x120810)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x130e5a27a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1622bc568ab)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x113e2026a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x146685286)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12d82a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11e80c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128e4a276)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2844e895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdd5b324a)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14167b284)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe3fa)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd0d9a244)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x136e664ca)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb0d5a2b2)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13783e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe7dc8250)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14c69128a)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e27c4788b) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf25dd256)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbdd742e6)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643274)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x133836)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12589a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13e6754e8)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf83ee)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x121892)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x133e604be)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c668cb)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13683c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1288a0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x4e01c)) (.fork (leaf 0x16625449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11f80e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x110e1a268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdfdb836e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x143856)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x105e04262)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd45a1246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1408d0)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4d62234)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14f69728c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf05d9256)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbbd702de)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x12363f272)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10a60d264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf63ea)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xcad8e240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x132e5e27c)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e2226a)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe3dc024e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x147e88288)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 32 7 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x5)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf85e925a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xc357f2fc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13c848)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1348b8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14267d284)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x150870))) (.fork (.fork (leaf 0xe214426811) (leaf 0x103e003fe)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x137e684ce)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb2d5e2ba)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11b62f26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe95cb252)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14d69328a)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf45e1258)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbfd782ee)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x126e46274)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ce12422)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13f6774ec)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x101dfc260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xced96242)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x134e624c2)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11762744c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe6dc6250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x149e8c516)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfbdf03de)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc758723e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13d8ca)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c5d89b)) (.fork (leaf 0x14227c4d897) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x111e1c268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x145683286)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x107607262)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd55a3344)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb6d66234)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11f637270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xed5d3254)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14785e)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x107147) (leaf 0xee5d5254)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb8569236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1398c2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x108e0a264)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd65a5348)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc8589310)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c578a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11361f26a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84506)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1a224447889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf5de4258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xc157b2f4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x128649276)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2744d895) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10de14266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb2362)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x140e7a284)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x102dfe260)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x122894)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x136e6627e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe75c738c)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14be9051e)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbd5732e4)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124e42274)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xba16c2a853)) (.fork (leaf 0x1b627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12581a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13e675282)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xffdf825e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x121812)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x133e6027c)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x128820)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x20220430841) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x87)) (.fork (leaf 0x13625449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12e82c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc4d82302)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110619430)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdfdb824c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x142e7e4fa)) (leaf 0x1f63d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee19c1b827)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105603262)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x123896)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x140850)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb4561234)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x138840)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xeadce252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19623445883) (leaf 0x1468dc)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12b8a6)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba56d236)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x122e3e272)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd85a9248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1418d2)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfedf625e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xca58d240)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e8cc)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x114621440)) (leaf 0x1ea35462895))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe35bf37c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf7de825a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc357f23c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a64d276)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2844e81d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x134838)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12689c)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x141e7c4f6)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1422741081d)) (.fork (leaf 0x1422644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x103e00260)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd1d9c336)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x137e6827e)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb255d2b8)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11ae2e26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1298a2)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce92522)) (leaf 0x10f1f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x11018f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf3de0258)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbf57723a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126645274)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d81b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10ce12266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13f677282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15222414809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1308b0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xce595242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11762726c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe65c5388)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x149e8c288)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x6604c)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde14427847) (leaf 0xfbdf025c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc6d8623e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13d84a)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11161b434)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe0dba24c)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x144e82502)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22e44c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x106e06262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd55a3246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6565234)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11ee36270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x150e9a28c)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb956b236)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x121e3c272)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x124898)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12f82e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x120890)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13165b27a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17a2ec568ab)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2043e)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x146685508)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d8aa)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11e88c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12964b276)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ba2844e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10e615266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdd5b3364)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1035ff260)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13766727e)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb155b2b4)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe7dc838e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c691520)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e27c4780f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12c828)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x11d80a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125643484)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1338b6)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1005f93f0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13466127c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8d3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe5dc4250)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14968b288)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x4f01e)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfb5ef25c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11f88e)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12d653278)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110e1a432)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x106a0b) (leaf 0x144681286)) (leaf 0x1ea3cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722844c889) (leaf 0x151872))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105e04406)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd4da2246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139e6c280)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb5563234)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14fe9828c)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2444788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbc5712e0)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13a844)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xde19c27847)) (.fork (leaf 0x1b62744d81b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xff5f725e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e22442)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xe3dc037e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x20220438861) (leaf 0x148689288)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x85)) (.fork (leaf 0x340580a012223846010) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf8dea25a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc3d802fe)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13c8c8)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10fe18268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdf5b724c)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14267d4f8)) (leaf 0x1ee3d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x131832)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13866927e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb355f2bc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11be3026e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe9dcc252)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d693524)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf4de2258)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc05792f0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13b846)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c440871)) (.fork (leaf 0x1422744d895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10d613266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdc5b1360)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x142854)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xba1340e80d)) (.fork (leaf 0x16e27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1025fd260)) (leaf 0x3943a8670cc1963084504a))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xcf597242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13f8ce)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe6dc638a)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14585a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 23 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6a054)) (.fork (leaf 0x13a2644a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfc5f125c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc758730c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f65727a)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x111e1c436)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683504)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x720dc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10760740c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11b806)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11fe38270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xeddd4254)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1478de)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc13a8dec9d230db41a44e8f8d421cd2746c24d04a637c2745ccb3198538ee71d8b0c9d1338ec5854e879c762c22742ce3b160d3a0e71d8b049c5338a45114e819c52288273fce29143d39f67148a1c9cf738a450d4e199c32285273cce19142539de70c8a109ceb38645074e739c32283270ece1d13e939c670e89f29cdf38744f84e6d9c3a27ba735ce1d13d939a671989e49ccf387c4c74e659c3e2632731ce1f1315398670f89889cbf38b44c04e5d9c5625aa72dce2b12d1389671289589cb338944ab4e279c4e252a70dce27129138be49d8e2f1c3624b272bce2f1251395641984189ca720c41004e51906203aa727c83100fd393641880509c9720b40244e49842a0d22723c499103617c2722c36d1c87144c2b64e418ae214242ab4e3f89ca139c4264e3d963e190c5904e3b960237ec5814e398b9617342e785d11be638de34b869b109938d603680649abf044c2ac4e17907608bc67682369c23155c45385549c2725844b18e2188a201e441f4e1d93d237e44f54e199412147c5054e1593ee21bc4fc4e23944a14f45134e29942e380450c4d5d93aa274c4d4886b135538ce71989bf13a138ce7198d5d1c3e264471689831c5225bc712895f1c46385470c8e1d1c42384c7088cc1197e23ba708ce1111f9384e709890a9c43388448a4e1d9c3a248a70cce191265385670a89429c47388c4a84d5d9c3e38b47158e251c4e26944d38995131e25fc4c0897312d625644a58d5d1c36385c495892d124e246c6af89189abb24ec6ae89369c67387c7168e2b137626f44d489ab1c6226844c7898112d2258443189629c6326ac4d4899310d22652717ce2f122e37d448c4e2f9c2e246a6aec4c3106d387e4c28dff130d38b67158e2912d938ae7158e2d1c3e386c70b893d127e24dc495892d124e246c6ae89189c5b389c4a64e2b9c4a256a714ce291c4e388c4a74e299c4a2572713c9451bfa251a712c9531bee2552711ce151c3e250270ace191c2a24c270cce1d1c32248270ece211c3a244a710ce211c4632fc65e88ec9c47384447d4e219c26242270fce151c3624ba70ace191c2a247a70cce1d1c32244270ece1d1c3e32f465d88ea9c3f384447c4e1d9c26241a70dce151c2e247270ace191c2a243a70cce191c3632ec65c88e89c37384447b4e199c26241270bce15121a385c70c8cb7196a239270cce1111e5385e70989009c2b385470b8cb9196e239a70bce1111e938564818e13906223fa708c82d11e1383e00488a50015383600488a30015382e00488a100153826004889f0015381e00488970015381600488890015380e002885d000d3806002885b000d37fe0028859000d37f60028857000d37ee0008855000537e60008853000537de0008851000537d6000884f000537ce419882f109137c6418882d108d37be4178833108937b64168831108537ae414800a9bd3209c0054de79046002a6f2c8210015378e40f800a9bc3202c0054ddf9012002a6eec8070015376e3b3800a9bb3195c0034dd78caa001a6eac653000d374e32880069ba3193c0034dcf8c9a001a6e6c64b000d372e32480069b93191c0034dc78c8a001a6e2c62f0005370e31680029b8318ac0014dbf8c52000a6dec627000536ee31280029b73188c0014db78c3e002a6dac533000d36ce29880069b6314bc0034daf8a5a001a6d6c52b000d36ae29480069b53149c0034da78a4a001a6d2c523000d368e29080069b4313fc0014d9f89fa000a6cec4fb0005366e27c80029b3313dc0014d9788f6001a6cac479000d364e23b80069b2311d40034d8f88e6001a6c6c471000d362e23780069b1311b40034d8788d6001a6c2c469000d360e21d80029b0310e40014d7f886e000a6bec435000535ee21980029af310c40014d77885a001a6bac42b000d35ce21480069ae3109c0034d6f884a001a6b6c423000d35ae21080069ad3107c0034d67883a001a6b2c3f70005358e1fa80029ac30fcc0014d5f87e2000a6aec3ef0005356e00383ed0009356600383eb0009355e00383e90009355600383e70009354e00383e50009354600383e30009353e00183df0001353600183dd0001352e00183db0001352600183d90001351e00183d70001351600183d50001350e00483d30015350600483d1001534fe00483cf001534f600483cd001534ee1e480089a730f1c0044d37878a002269ac3bd001134ce1dd80089a630ee40044d2f85ba0022696c2db001134ae16c80089a53083c0024d27841a0012692c20b0009348e10480049a43081c0024d1f840a001268ec1db0001346e0ec80009a33075c0004d1783aa000268ac1d30001344e0e880009a23073c0044d0f839a0022686c1cb0011342e07a80049a1303cc0024d0781e20012682c0ef0009340e06780009a0302540024cff8126001267ec091000933ee047800499f302340024cf78116001267ac089000933ce031800099e301840004cef80be0002676c05d000933ae02d800499d301640024ce780ae0012672c0310001338e017800099c300b40004cdf8056000266ec0290001336e0028027000d33660028025000d335e0028023000d33560028021000d334e002801f000d3346002801d000d333e00080170005333600080150005332e00080130005332600080110005331e000800f00053316000800d0005) (ReplayFast.packedGroup 6 0x1e3476387991bde35ec6be84b30f96136426d881510993dbe6fe883708ce3d3401c883b1dde338c6708f0b10821ae47a04f6d890612ca729c5370a323b3a77ec2d310953d8e40a882a9e870b8c7a14eef9e9a20dc2338eef006e00d441a80390076338466f8dfd1bea3d8c4208f6b1eae3da477e8eff1b5636b429c8f6102520ba41c9838102c220e440185be9dfb37f401d8039006a20d441b84671e9a3c7c7ab8efd1eba37cc6c6848309653bf601d8037006a20dc7a68df51bfa337c6708039107a338c7778f6310823bf41b282f5067d3bf677e803b006e00d441a883708ce3d347ab8eff1ed237d46fe8cdf19c200e478f8ef91dde3d8c4208e5308ce20d4224844b107e03847b08129072e050c0a78f6d0dbd394e6f98f671ca53dae30b86110c3a3c4c41c4e53907a3d3441b846719da338c66e8cd519a237d46648cc51c9e3b140428d7f1b8a006c3c582030f56394a7b6c7ff10713bf601d8039006a20d441b84671e9a3c7c6fe80371ebe36346f98f671eba3d5c29c85531e563bfc7b48df519be338441e8ef919c63bbc7b188410dca35fc6e2878b06ca0bd419f4dc59b8a3bf27b1c8351ec63db43088f6a9edb119c78f883b1eae3da477f8dab1b5a140c284850b0a723c3c7b0811d029e050c1d2883f088a37bc31b865b0d0d3d8e41a84671e3e3be47b18ef69ed718747b04f5b9eb6133a7b4cf211eae3d927b3c83b1ba6375c3424f658ab6158c2a94e478bf214e43088f3f1c8e1b0c7944f63906a119c78f883b1eba37cc6c68d8f0892112c21f883f1ebe3d8430e8f571dfe3d8c6f78db91b7e1a1a7b1c0e11b323c3c08e814f074a050a7b0c19f1102066a7afc8350bf212042594f5d9076371c6e486849e3f128c2538f1f1eb722b42684f598f2e1e3a7abc4a1094a133a7aac2e1067d3d4e40b87f10c2a20aa6d5c5531b5615427a8c78711c61e2a77ccd911df136c66d88dad0a9d3c7e25184a7099d3be677c8df29e9b20dc01c883b006a00ec6708cdf1e8a210441b84670eca00e441d8035106a00ec6708cdf1bfa37d47a6861d1db63c7c01a803910761d2441a4f1f9e3e3c1a7a7c83d06ca091a792cf2510713d167a288349e3f181c0ce812b02b63b4441c85170a221fe478f85c29e9b20d476d819f0c0e1d247834f4b88fa10f27a4cdb31b5e153a7a3c83d06d6091a7a2c7491e323c347834ef990763be46ea86849e8721041d88eec9e831fd47628ed31b2237ca79fc48d10361cd2775cf3115a22b345718ae115e22bbc57f8afd1c763a2458e8b1b16562ca459c8b37168e2b245a28b5b15be2d5c5628b6f15da2dac56d8b8515f62e045758e87173a2be458c8bb11d0a2c9c5e28b15166a2f6c5928b4317da2ccc5a98bfb16822d9c6038b4f16fa304c5b18b99183e2de45d68c2d172a2f0461d8ba917ae312c5de8be918aa2f4c5fc8c6117ca30146358bf7182231d46018c1d181e30a460d8c37184a311c61a8c531886317c6288c6918ba31cc6338c8118e2322463e8eea9df3364477c4f3d8ae2140c2ac4f3b8ae615b279cc5730aee213279bcc3f065e310279acc83074e3212799c6fd10993cc66498e0b19293cbe32d86c30c6618c2796c51d0f093c8679088369b47368c6d2854e9e5720dc2b0855f1e413ca62d185a11bdd3c9e75b87ca9ddf20dc2338035106a388401c883b007637f46708cdf1dde1d2476d84830ec23c1c25b86071e1a13540ce8841023a04ac41c86191e453c963fb851d0b793c7e7888ed31e3e1b8a788c6c11e213bbe41b8035106a388401c883b0076338466f87491db63bbc7834e539ca6091a791c8390d723b443fc8ed30b86369c6f94f21899222dc2654f1f9b2e37ca78ec59f0b3a37ba775cc91190e3baa78dcc590f4a316a783cf0710693c6641a85f9090212c278bc48909613c5600c80809e2704d40cd4f118d7e37ba787c8390b8e23342df4f0d8c0e04a40ce4f0b8f4a0ba41a04f098aca23142b34f07896222dc2574f059dc23b94729c6431ca53c0e3038ec89b2b36546f94f0190763bfc28285091bde37cc32d86330d0d3bfe2a888c50a9d3bf66ce8dee9df71fbc3f9884c9db31e9476c889d06813bb642081231dd93be66e88df29def1b9446f86de9deb37646f94ef3955605e45564ef181d20d9c08c4edb906a17e476d4ed98f4a3b62777c607033d3a9e753883e9ddb0e4c1c04eeb9932323c6508c971952327c6588ca7195e3a2a774c6c50b3e122421e4ee78d8637ba772c83d1dc2223c1224ee3907a1eac1224ee1849220f276fce0b077d3b7631b86869db720d43a4848d09613b6617083449daf0c4c18d8d07065637c2750c21d1d413b5620385750ab13b4e36e8dcb0dc53b4641c87f90b793b3e6fc85930a0a1402766c57d0b023a92765c1af02520682764c11d03493b1e32086dc9d8b1b9446986e29d8714dc74f4ec1901e1f743d188249d7f17f4301884c9d7b1f7c3f1828c9d7721043e988e10f9d3ae641a8075035e02e275bc76b0eda37ba75ac7f510813ace25a88349d630ec41bd4eaf8eae1d644264ead8766201441c4ea58dda3a92755c7410e7a2132754c27b04fa37b2753ce970da63a963788df29d4712e441a4ea1843237b274fc5190eda140274ec56f118615a274dc7e70fbe0e0274cc83902da21cc0b44e97907e1b3c6e886d29d2b09cc1378dec9d27)) (q (ReplayFast.packedGroup 6 0x3b8277dccdf19ba3e146718035106a00e441d803719c200ec6768f03107a3b8477282450f56190c77d85131ea23d243d2834105de1fd43c24efb99c63e146768cdd1dc23b94321883d048a1eac01a803b19be20dc41a803910761d246708f031e0e37f46fa8efb0f4a0d0417786b90fea1e3c7a98d911b0a3b627a9cdf31ea6376445a8ed89df7338c7c28ced19ba00d401d8cdf106e20d401c883b0e9233847818f071bfa3bea7b1c75f1ec534ee52f8a749ddf2aac0bb8aac9ed318e46f94efb9df21fd435c8ed9116a361477d86e69db31fd437086431dc13dae3fa86bf1b6319047b9c6e7116a1b827c2c037007220ec01a8835007637f46708ce319be37d47c288411e163c3477f8f731b4636c46d585090a1614e47b0839302520ba41c08ead106e3d147b58e210286054441c84650b7d3dce7b988371076210478588350e923d1477c8f6b0eca20e47868eff08ca3b6477c8dbd1d893b666758ed91ed2171c2de8eef100a37cc7ae86e507260b8c35e83829db333ac41c851d0ffe16f46c28d791db237ca7b9c83d106e1d944208cd51e2537066e0883a9df73d746f94cd585ea0d9419f4f139076210478588350e923d1477c8e211e1a3bfc6bf8f13107621047858ef91afe3bfc41a8f5f09aa37cc76c883b0c66196c3434f139e2604d466a8ef9107636f47628d851be618cc32d868699ab37bc28285071b3a37cc1c98d850896050c762883f02a209e41bf4f1b8dae20fa76ccd9d1bdd35fe2308d7f1d89367628c8d9d1db23c7a72fc7ab1c8d33ae6be8d9b1bdd3bb61748eec9b8336f432d87369b7b20ec6de8dc10d0d34b641c861708be167c7924e5d89121b1439b4d398ae214dc28185549db31eac7234f859f0a20e441b84650c2e1d946fa88390ff23c942ce8f1d1e223b1a774c43f1dd13bbe41a8d931b1e12ba7c4c33510953cae79588349f0b3e1466f8f89106e1d9441e8ce1006a20d401b8f03007220ec01d8ce31bea3bbc3d187a51e163b641a0834305de34e41b683630fea39746ab8d5b0ae2144c3c687850f3236bc32085590a6e3c446f7847d1af2110c2228d7d1d8a20fc3e78f61023a0e943f481bf038a06743f584cf03620f8426d870f0e1a34b46754e5d99c200e441d8eef107a338c3d283431db20db41a082ef1f0a20dc3b28dfd1bea3d4c6f98d850d723d027b1c61b1ec533ae14f884a9ddf3d647b88bb5006a20d47c28e2119be33746748eef1f1220dc3b28bff15822d7c41e8ce1006e3c0c56b8ceb14b228cc51289d31cd238744c989351c5e389c7128e5d1cbe399c4d089a9136e384c4b3897d1cca26744d989cf13c239c45038e191c5228c4521803b124e395c49c8e1b1cb225944bc8e63133226bc4e589dd1cde281473c8e81145e28fc52b8a6b12e225d47308997135a271c4ec8e6d140239dc73f8a2d147629545338a7f193600e441d8f1b169233b45b98cd5165a338c59d8df51dfe3bec7a48da30a1236b42858c4118422a0455689f7189e3d547b98f61023a2a444fe8c311a7607040df81c514de067473a8e3d0fea32ac4df8a4715e62b9c53d81b11cfa32344e18a4f151a328c51589d714c62aa451b8e6b14f22af452589fb1512297c7398aa514ea39ec55c8a8514522a8451a8ab5149229745398a83153a2ac4723836d18ca1e347c382ef1d6e0b4c6958d2d182a11145ef8bf1179220fc5d08eeb074a37141454f879c4220f47a8878d0c863adc123844506c620fc42583a51f0d3bee01d8cdf19c200d441a8f031f0a20dc3b28039107637f43a484830d723be42598d8d1be63d743fa86e69f0f05d40a14f2b897e130c2594dc583ea2c427c2ccdf106e338401a88351e0600ec01c883b0e923c1a723c33f11320d0a7aac3651ea93e2641e8cdf19c200d441a80371e0633ac66e803b007220ec6768dfd19c637d429c8f89106e1d943088e4705aa3e142b88dab0f4a39141a14f858c2220d42408f85107a20ec6f98dc50f4a3b641a0834305de0db47a94dc58c2220d42408f851be614e441e8f031076154c3a48dc51eba3d9c795855d1af23e1c1b88f549b8b20d478185390aa615dc2b98eff0c2220ec6f98dc50e923d7c77c8f5d09b63bdc6bc84bf1df63c446cc856503823bc277dc4811df63e0c3734f89806a00ec01c8edb107539161b58e449ea71fd431f8f530f0a14647884f878fea3adc3c44f859b0a36342674f839c1a204441287af0be137167a987f50c7e35fc7888dc51b321e127accc6d1c1231ba7a9c7f50c7e3b4c37384611dea3adc3c74efb9df620f47a98f59109a1be437381ff1e9d3d6640b882a9ea73bec75b8f530c7e3d644264f038bf2181c7c08f029c8f1d247234f819106067277acd8b1de93dfe61f8c410f3a1e7c6f94eef9eee3bba786c5f91e193df66f986390dad3dee3ad8ec49ef31f3c46787d49eef119c41b4f7597362ec27b9cc83075232127b8cc091c0e302a7a6cc8f1e993d5e44a83809edf0ba41be4f059e92368c3c54eef9dde33b46718cdd19aa33446648cc51c9e3c14042837304053c7e7ae8f670f153cc67988c989e9b3cc464b4eef906e1d9441b8ce119be3bbc308861d1ec13bbe01c883b1dde338c67087a506863b643d58f0b06820bbc3d187a1006a20d441b84671e9a3c7c01d8df5107a0dac7b785710a2615b429b883508ce3d5c42087f51e22) (ReplayFast.packedGroup 6 0x67443b81a0a14f0aec70683590785394e3b68e52a14b37fc04b50a387022102850c37b1081427e1c18840a13b171441c509b8b8220e284cc5c31071425e2df8838a12b38143105093851a20fa848cdfb0c61382670487ac9c17382c406508f9c061962846ce0d0785422e05c8834a11312c441a5087895e20d2842c4b31069420e36a883ea1031b4441f4e518a3e394283fcf77106201f2727cf771c9d41f66fd81dca0f71b4c41f50799bfa10ba83bce070ed141d6347883aa0e71a3441d50719bf20342837c28b107d41b6147883ea0d70a4441f5069852620fa833ce0705bd41967008534a0c737dc0325061816e20d282fc22f107541766fa8032a0b7380c10850599bf2140282bc167107141560b58838a0a7090c41e5051846e20ea827c23510754136118883aa0971a1441d50498d0e20ea823ce0d10494116345883aa087092c41e5041848220f281fc7cf108140f6707882aa0771f2c42050398faa210281bc7d1108140d63e68840a0670df44205031899e20da817cdf7087940b62698836a057132441b5029899620da813c4cd106d409670783ca9fc315dc3d085549c4b011c206883a9cdf39bc71289dd13be357441b89bf138a26bc7f09023932612744ca4e25937e389266ecbc919ba2f2a810c221044e37b27afc83508123d7a80fc72f11aa1cd280eca590af2296a80dc2ed1bd9406670783ca9c8715c47214da59d3a36942ba8df2a02f1c0c384884c9fbb3f7449c4e259c4a272279acf351911405679a8c869c27384c4b24fcb9f9625d27cec17302e220ec6f881ed1f3a08da809c68910753f2605281271f9140460a288710291403e5b9825516e93f266fb82731f91403655585d31559402e5e486f3179540263ad8836a00f1d2478687310cba37ba802c83b045e347c11850039f1e088c398500195ce38bc5724fff95722aec5558aad153e221c54b4ffd8b7a20e27fdc23310753fe63a2873f107608541174ff786da20f27fac83b046e217c1194ff383e20a327f8cea907093fbe0f883a506253fb637786eb10993ac635286a91d6221027f5c8350176217c05c4fe983e20e441894fe7820606b40d14fe5907211947684fe386d603ec1a54e2f838a20e430c88369cd306cc0ce4e3188ca132270fc51d0ac938b6081819c9c5703847a94d6f907635bc6ba86849c670a74379883e9ccb091c41e4e6785d20d4c1894e1d9bea0fe270cc6af0d5637ba714cb7304ca2dd270ac73311b21cba7efcfdf1c2a38a470c8e71140e38747338e651c6638ac7168e1f13ca279c7188e69132a264c4ea89d312c2258c056849f106939a64b489811cd226544ea8973097a20da734c98f12f626344d189b7137e2732732ce65133a39a46ae89b29ccf39a46ae8e67136e273c71989e69c2b388c5184fdf948a290c7ef8e1514653f7e7388a031cf23a04713ce23145d39c67388e271c4a273c7ef8e671371389e4f18e25137e2722712cfdf136a26cc7188fe19cc626627efce631cca267a731ce631fbe3f847128e271fba38ba7f0ce1312cd3f7e7e589769fbb20dc49b841712693f6e5798e0515e93f665968e03165d3f5e59d8f8f16793f565ff875d17f93f4e62c835718b53cd679a8c85072a320a79acf351081396e6518e0d19493f466558e0f1959399e73289a31cce3f2c716897e9ccb39947e88e131cb53f467e5897a9c272584709883500ee258a7e7c173028a01cc038883f0e8620d27e6c16510713f2e4b88f7712e53f2603780649f8f37fc6f84fc5880615627e1c5130ad53efe6fd82171f7d3f060f3828c9f7f07940ee4fbd889216da7ddcc3f066631027dcc47f07fa0fe27dbc6b5088a10f27dac47d08fe37ba6d2c5651b4a15a27d9c83f0d6a35f43db86ce9f6321043e588db0fa53ebe0b688389c930d947244fad86fe21027d5c61109913e3641b84cd1f1a3ea626b8df29f3b20ec0b7817102ea37c41338f9d10953e9e08f81211bd9349e41d82371c2e0c6c1898d271a0e37c27d2c4b710693e8e43281469f4305c406d81489f3f0e740ba81449f3b20ec1a78269046d3e6e1aa82eb06253e66195832d1be13e5e04c809d1bd93e5617f82fd1bd93e4e41e824b0eca20da7c8c6950d3e37ca7c7c22910793e3641b84cd1b0e13227c5ce8d04613e0e367883e9de30e4417483849b8b1b9c77a86dc9dd705cc6f84d2b80ea02da7c3c7070e1637ca76cc737117a1ce27a9c14310c2051a78fc34711220d02789c2ef06813d9e41c837906ee05926cecaab02fe2ab27a8c44509613c162c1858110993b9e3628ee69b47196c6f74efb907234b428e87f71d6e1e12786c6c31e193b9628c8dee9b7b20ec6de8f0d8cb61cc279acc83190a3cd43f0883e9dc715b47c2c8ad0ad5337638086fb1be5338e1d2828c99c31e443cb884c99db00dc01c883b006a20d4676803b1bfa33846718cdd19be37d47c288371dc621047858f0d107a3b8477282450f56190c77d8da31e923c143c38301072604a47a84efb906a20ec3a488411e1a3d1477d8f0b1dfe37cc6ce8f670a3a20e43ad8f129ecf3d9c4208f1f1ea620ec78f86331b861a1a7a9c7871bde111441f8129072e0c047a8c3810766200c41c4efb906a135424184b29dc733747c28ce319da3b947c28ced19c633747718df51df633747c288371a5a3adc41c851d0fee33b467187850c86))) (q (q (ReplayFast.packedGroup 6 0x461e193884aa30b173c6f951838a6e14ec6f7518195122a7a822d01311a241126bac447205d365641b84650dc63b4c6ca9030a2c320d441d8405202645846ba88af1f4936a620390131aee154a6dacdb51b5242726b8d0491ae241d27bec83f1d4e3a942268f7ca2ff101426b8fa4a2fb3a946f98639210545ee081917986aa3c7a8bbc83709aa116c8185175908204a48b9c39720653f8e1aa8fe2a2e31184817516f86c60d2a8b6c8350e9e10248b5c835089e1804844516982120cfa8b3c10906d60cfa8b2c1ab037e06828b1c8390a3a11943ff8ffca2af17e48ab51619aea35c4842515f8136027c6f6515d90760d6c022905ea2b737bc8a68e1ca2b317d48abc5390be145567fb8342a2770e4489d515385de452a8a8c0cd0196212a8a7c3ff1c3945362a285431bdd452e2a38340a29303fc6f651478382069a8a2c5410a7e37ba8a1c4011c39413e826888d209d450641a844b09aa3aca89fc499106a1d0c22584d50bf23aca895c0a1225544f60d780a1023a069a710ce21106944ee1d39034a2730d0443c8348a0370bac80d4d2b906a06e4695513783c641f289ac03d013e03e482e5133907e0e5c0379092a26317c409a860f107144be4208393025a40ca896c075212544ae0e081b301ee069a894c3531e25449e248902ea24b0b3c3a8883e9b87370c3a282cb107d370e3a5883a9b7f36fc6e18784a24707cc31d883aa243079c0f4911f907e1cfc7c14e4986a60b84724511d8d2a3b0612a883a9c1b1d1c70686031d81446e1a98215068944666118c329c2730645fa8e12a22f2f3c5f05115974a2efa889cba51771388e5bc8b8e9faf3f5c5b150c7969e2d8a7eccb4f16d13f6e7ed8fd8a19f2ac45624e8395622b2a73fd0c515353a165428a9aa0032a145504e6b9cd629d273dce7b14a1434e51b8a50a1af39ec52550d9946e292a86ad0d521b22f8a86ad0d521ae2f4286ad0d121aa2eea868d0d121a62e9a868ce3d21a22e4271ece3d20022dea71ecfd71c7a2d927ebcfd71d0a39fc7418b169faf3f5c5a84e85a19a3a148678adca19b432c8668ac6a19743248658ab2a19343148648a9ca18b43148638a86a18b39ac8628a769cd739cc7358a609ce739ec7398a4c9c6b37dc6658e931c6939ee73d8e2314713d2e36084431bee16542308f4a9dd337dc22a8ee8a223180c706874d0f461f94412510f903a106a79ac2d7010d396e1db80ec9fa70edc0414e638782014a738ce711cc53f2e73889c51f963f4c4ed4e7b9ce239ec72d89c69eb33d6479a4fd59faa3cd286ecf5921b944367ea90dca21730f4626510998763132883cc3d1895441661d8c4aa207307c6175101983e30b287fcbed1c3543f65e38bdca1f72f145ee50f9978e2f6a87bcbc517b543d65cd8bb2a1e72dbc5c250f196e22e1a877ce6d16b538ee5688e3aa1db2b4c71d50eb95522af2874caa71579439e5548abea1cb29f45484fdf9fbe29b2871cfdf14d5398e4e28e7a9ce339c4731899a9ce3265c4d84e8b993a3a2a737cc9b1d1539e664e8ca09d03326c65050e1a1c22952713d0e114a53f7e8708fdf14ad39f673e8a3aa1c343847138e811cf239bc7388a04a1c339f452050df9cfa28f2745cc9f1d153cc66488f309e6b320479a50dd98fe3cd280acc7d2029436e63d90149eb3315c7ac4fd598aa3d627eecc531fb9395e6288e569c372fec70d4e5997f239627b8cbf71ee23f546014f719ee2303a86ccbcd21af2edc86acba321a72e34868cb7720032d8471ecfd7169939b658e8e6c9ceb2c6c73a4e77963239da7eccb151cfd3f5e7418fd71fb22c4c71e8b229fb33f645984fd79fae2cfa71dcae31c753a265708e889d0f2b7c7434fdb95b63a12741d0cf1d063f6c56c900115d13f6e7ed8af6a19f2b0c866caaf21972a64864ca83218f29cc862ca5d1cd72924739ce23146939ee4ec8fca9c473f4c7118e7b1ce627ec4eb8e6a9c47388c5144fd39386396e4cb89ac9cc3249c7304fd1924a3982745ce8b1fa2396c6544fd19fa232c2745ce8b1fa6396c6534fd39fa232ba7accf5918d63f4c6304f599eb231d27eecfdd18d23f4c62f4fdd9eb231ca72bce5718ce3f4c62e4e579eb231c270dce1b1faa301a70dcf711825396672c8fd5180939667b88c109c27384c7ea8c009c273dc46064e6d9cda384c71e8b2a9c273f6459c4e6d9fae2d1a73ace751cda38f45944e6d9fb22cda73acfd7168939de73b8e751c7a2c9a73acfd9166939de7eb8b429cff39fc73b8e3d164939de7ec8b329cff3f5c5a04e3b9c7639fc8008af09cff3f6c57f4e899d1239fc8008aee9cff3f6c57e4e879d0e39fc8008aec9cff3f6c57d4e859d0a39fc8008aea9cff3f6c57c4e7d9cfa39fc73789ff1ced39f67118a2c9f973f2c73e8e751cda27f27e5ce23145539867308fcb1c26396470d8e571fb9430e2058e25106943066318ff718c942fe5f98bf1217e2fc41658bf2a17f1d1441f50bd8eca20da85dcdf9020e039406850b9835a037c0a350b7820639a27e1c5711f8542d66fb806b00c93f162ba8fc49f6f37dc7db4f639bee11f47db4fa382e2036c7d18fa09f7337d47dc4f51906a121c7a84e0f9c1e3d8a797cdfb1e5d42ce6fb8f4aa163085441e50af9c5e071a764c1af1d913a7e6fc8e9e9d8737e476150ad906a12cc4588ea2a1571cc445d8738a153) (ReplayFast.packedGroup 6 0x3ab464552b5907235a46d38d949da320e4231859f1da14ace35d8463205d4ac601f905ea55f126495551e786a2479a7ffcabb1ffe2a5454f4d77a026373c6bb8df29e1b1cfc35692391e1a37ba956c1a310ce066a955c6b925531d6c80f4f5b9eb620da953c8350c024a9291bc6ad246d41766f68f9720b9387629d83fd1c394a9641a8749081242127dcc53b1f713e2661f8c411f763e22929caab24a62ab2951c83b1ff6222c82652799d6e49e2950c83b06a63e2a7cecf9d06a620ea7f9cdc30e921d0c41d8ff3107d4a1619b8df10f3a4a1294fc2c510954a766e18734a537498461452999e1a1cc432e8f28a52f112c6f9529586d6446a949c0751c42447a948c5791d394a3e10a883ca51b183c7fe4f9d9f3a20ea945c78f11861e22710c0771c413e7682780411f394a26703884a9f1720ec10a8f8aa50f03640a052859bfa37ca941c83b03e2349a940c641212149fe0dc8140a4fb20ec02082c924e549ee6f78eb70c82196c8484edb906a102476d52798fea1f5a93bc49d106d45c62499170a4eb1fdc81d51e38c16478a8b7c34d22dd3ea626a8fa89d7b07c475e5273907607c41a9905e9a0b05046828144a4e320ec0f59050a4df34a46f8526d8c2245627b7c84107223dba935ce2f206149a61a98fee9e4f21043fb8f26a4cf0e4c7334e13937e39c287fc39323d946261cb9092a41f20fc3ef920ea41720fc9059080a18343048c44fd5a1823f52914d22921fd46de8db92291c25395e8608e569ee348a47b850df9fa2437a7edd1b51fb539de8da8e76a1973f4473090cb159539d68da8e74a1df46d48774e279fa2389a73ecfd11cf939ee7308fd11cf543867e890e0a1a339848da8fd121a22ee27ebce611fa246d47eb4e7f9fa2398473f50c99fa239848644e3d9cc23f448da8e3d171d435e7308fd121ad43367e88e61219949967308fd121962b12735cfd11cc239aa738cfd11cc239c2862cfd11cc2431455050e5a1c64392886d0c122193d668608f58a1bb430486e4fdda1823f72881d1b7220544068db91009cb348a472c4e1ba4522fbc70d5263a36e306a930d1b71839448e89181f5107d497e0739070a4bb124c362872ea4b737c47cc81ef0629493e41f8def249e18dc7c15259821a043c6f652579dde2ae292ac8371aaa104c7c652538bba176c6f95251a102234483d524f8d661ad46f74d219a4237c2926c36b02160cfa906c7432419492e41f8075074a41ba924c1af2151491e41c87f70a3a4272922c9d509ba274a921c109248307040d14d878de2361c371523f8c021542739ce611fa239cc80e8d3aa47b093c128884aa47701d403b8f82a473197491bc73f0e6148d620783fb1c3948ce0388173029148c606f92309a5720d402282c91a5547161d291c4a46301141b08114a45f07040d2522d96be20f45c08b832457403c5b3912596922d4a7efcb7d16fe403c5a490c6a44f425c4648ffca17f02840d790a8a1c73f4487190bf148e474c9138fdea17f389c7ef51d3a3a628ca8dbcc1505de305a7e8c9f701c227e2730ce6121863f428dad1b5236e20fa914cbf317e248a485f9125107548a69008834a44f39f4870517da2fa20fa912c49308be40ba911c10324430d941a55143892e10548a14ced809a33b482e521f85860b34425521d9b860ae4855521b892e105470e52198c6618f484851fda3fa1e3290bc493092e37ba8d4c83f235220ea6e8cdd11b8e1b9a6eacdd51b921b9a90ac03d20b935a68188d692055484e41a84d7080a45fc4579084a423136426d884ca2ff45fc41a520f907e448c906c44f1f05482e4588f1aa41320dc26a8459206142ce22f90b2a40f20d430084091e0d48160f392029b9f404c6e79048a40707ec83e5201a4021d54165883aa4031d4c41f4f21906e119479051ff8ae2144c2b351fd9b9a1e128fdc387070947e627084df109947de08191f586aa0d0283ac5710a2215ba8d3d1a720e947ce3fa91d0a3e311942e451ef84b637c28f6c3b1070947ae2b885091c8222ac2ac519d80f646728f4c14f0289479e1a6884aa32f07048cb50299b12364c81451e58ae237ca8f1c5730ad147863fc91df88ca1b728eecc4718923cdc6188c34a3b718d484851c580ea47127e5c51f213935761af839f211939c67388d5d1f954766712840920c1475e5be91d596a62d9a674d08b19d241828e9ca590236296a8d9d1b3107147467528f731d8a18fc22d8df2a39f144c3c68db30ad94736378845b0dc5472e6128c34a3933a047374d6b9c3e14746b551c795022a228e2c0df0281470e1c983849f0f2f247c38bcaa383362c6c2907aa37f037c18c4da7a132369c7fe4d919e3636447c151bd824a049c6f651bb97422ea28dcca590af6296a8dbcb0f03ea2c42892cbf1224a2fca8dacb0f22462c428d9c45d0dc6365c84c51878652461a8d8c6e71b161b728d7c1b50356212a8d6c50320b146ae3fc84651fca369c84c4d6b9ad615b28d1c5cb234546a631c90751baa3c6a8d3c8ab20e536de6db8de5109946964ea89d3018603246f851a38ba221328d0cbc117ad467e36d907a9aef35dc6b6856ea33b019c831519b97ae2fa28ccc22322cd465e084819aa32b0d941a45135809e44d28c9c1fd20f9464645f8552a31f15d42a9518d986e311a8c5ce331be146268868fdd1e62436c7408f4d1cdd)) (q (ReplayFast.packedGroup 6 0x19c496381a09cbb4e2c2ba856b0a3237bc72e844527054e3e13a883f0d7a4de485e87f51ac23f0c1bb83791a2a346c7fd938f218633246668dfd0aea392c2b5804b0a3e147478a8e4f1f994e3e8e88836a70719b47c1519f8f6a1eec80f80e11d3e485c41b4fb7902a36da93ccccf1a3a33347504d619f8638bc74e857523a220da9c4c83d199e34746668ea10fea42f47fb937906ee0de46678cc91d521af413a883f1a2a346c68e8ccd0a920cec9c488350e86122c74787370f6a1f0432e8d631ac24e047fd8fc3271635446aa8dfd26fe3694725851f0a3a38bc0258fcd1e2a393a7b1cd551aa236947178e6701c23f1499381a0a71720fc753844b266d4a5e94b8ea6a71320fc7fa873f0cba1cdc24b8836a71b20f41ba8275107e345468e8e6706a60c6c9c687df0f6a4de468e8d1b06a633346678ea10a7a0d247fb837506f21af46fd938925d220da9c6ce4926f2347468d8353199a333c750853d06ea332475486bd04ea20fc6fd938d27164dec7b19279091237bc0708e9ea4f320fc3a192790fea0d247fb853d1bfe1f049bf878d23fa1e7c6f98413106d49e674792791f6e11148cf538d9a3a346c1a48ff726f214f41ba83790d7a09d441f8dfb2712394c9c683491fee14f49c18836a71b4dec6f79171106d4e2e13a883f199e347468d835306923fdc9bc8ccd1d4214f441b93838fea37fc1bb83790d7a1d6c20a8e1f1f864cdc6aa85751b4a15ac7179382a71320d48a081af107233e47f59329270a20dc78e9387882a387a9c2d14126b720e441b875b0c2e4d6a9c1c51f20aa33dc7b3537b86ea37ec3e28f1d26e64dea9c0c35b02063c7a7b1c5190a3a37bc41c883708c245c47b1914110694dfe1a491951fee47f48f2856aa6fb15c42aa537b9072450441a92e9106d4de668d8d1d22ce20f29bbc81b255d4dd60ba816f10954ba66678cc909064ba29b9c5930b2a37ba9b8cb731f222dd29b7ce2f0c1a3b2a94fc2d1253d4db628d9058a28305cc03892f4a66320d499888a722814dae27784f31efd438656b932715a9440e88190e126d2293a870d0e114cd4da652c8a5b10fa291a9b3cc3f250a31029b2c44b1d4d499e06f92669ae735cc6f9536389c613a46f953619fee0cfa6cfcd831b3e37ba9afc87f027d4d767fb83650f194d6e41b88390ff24d6623292b4a6af11946b45355855e0afc15a884aa2e721047499172a32b0bd48ca4eed9dda21029a9c491092a37ba9a8c6dd11ae1b7a9a7cdf11dd601cc9a6ccf925ba4b94852534b90760adc0f88e16a69302840d98f819f02067a9a3c83f0e8a41ea9a2c7fd2079424631b8e192121451e08e9146a6871afc7635341a5c24cfe8058bd2a67b06bc7cb819c9e671bd47994d09828e33ec6848e8ca677105c41b533980ea050299bcea51be618fc37353358576212a999c1af01420672998d3311069387e30b8e1ea663112c26a8fa4a65f0bdc17c93009cdb051c4328148a1ab1ae43ad872ea1cf2aac0c08aaca1d743ac8738aab155a2a8c54b888715293f4639f86ad0e7536368428d8d211139860d78129034d48be084922e9cef20dc4df90231ce149865b98b75201e1a7441d5229a452498270dce1b24c1440670d91009d0f3a1c73b4e279c4e299a881d0e114d149869309102a36b49846154f719ee22f3c5f351b7a36e46d47308fd121a939d673a91b51cda2d72996ce7516b1498e73a8b569ee33dc49314e5997d63962980c0a52601357e8618d5ea657121441b5329893a20da993c1bd0c0e20d2992c49b106d4ba675492e8a533233c94c5275908204ac93a5323835e02840849146a2e31a842239170a40b087c1379204a25b20fc1d2912c9e5f1dac31f8f2ea28714ec8a152559aa64952918c1b9246146ae8d58838a643163c22391269d7320d415c8eb89c6b331471a4fb9882a3ee298fc6bb22e14a1619c9284a4a3494441f5045a08a20ea6aec2c71ab9413e827883aa1a7437c869531d8e86120c39a5227a44e20e298dc7f520714c662048eff06ae4c5e80d8f1ea62b1f7c81b531390823e5481953119f2a41f2987c48d0c1a166c8ab530d8e6e3b640cf848f014620d2750cea126170d4c1a0530997d23962983c6a708c23b12982c1b10352212a981c6a50ff21b8a980c0a71bd94bfe20490c320bd4bf63528840a5f747f46f9523da47a414297cc50d23594bde18a831b01c20d5c2a851ed826a47b297ac12925e706bc0a252f185e20bcc6f652ef814a418a747c7431d1d4bb69149100a5d74b44967884aa5af4b5c805883ea5d31af4749883f0eb64b9e3a18734a5cb33d467b81449fd720d40388feaa5c72f4c970d26317ca3dc296fc215257a400a96eccfd1a02051267cccf919fe051296dc8351d66229c7d251e58aea479296cc5990b2e37ba96bcbc905422f2a96accd919ae469441a9245106d4b4e5e0919ba3363962967cb73259e2dd2968cb7516e6097c41e52cf84c620f288bd117236d4b3635e872e9b4719746d1509ba132230484d5277a4ee265470952b38912110c2c492b2a59703f40808deca30f461c06080c71f314b263e087c721554b1e20486070aa133ee0a08cfb028d4b1641c8a95201a4b0e54f8ab4a47f102491f52c1874a01d40a552bf988e3f7295ec73f10754aee39c88b90e5d48363ef920c9dd705c477552b98ae214442b652b7991a) (ReplayFast.packedGroup 6 0x2ea45de8bd325c246d461b910b1d0a433c7ed90c71c46444c88b8c27186a4aea6b7c6170a3a172295dcc491fba3d6479891c91e9a405472b8e55988a308488c507b9c4206bc0a092f3107a20ec8ca907b0f8a0c2c72a88372556125c9948f1d1d96053441c507b86ae038483d92bb0f7a0c2c72a851f10761cfc41b875b242e47346f3935b08c235fc0bb8ed31eb64d4436391e51ade1ddc83291d0a57720ec41b8d99a42e4aaa957cccf19923aa493c883b10364abc41b507b81c23b0a9b3cc3f18821e7c9b351ef96e62dd471491ee9b3f465443a8cd4a46f0dd468a923701be3e6a91bd279107609d46678cc91d5237ec35e93791ec648dc40d92af106d48de41f873f246e367c3da87c50f82203c40a907b1d2e1bac37786f123ca20dc3ad931f1bce3a7c97c8d9922fa104c2b7856b0c164aea6cfd2371b3e4ba441b52bb8f4e21326f3d2171bde197439b53658ab2493e4558556a5d320fc39f875b25564ca490b92e91aae354492791cca5d320fc39f92e9107e1cfc9b28e9ea49f1ec475352e98ae2398c8f253658a0636648be8ecb082638bc2b74d9f907e1cfc3dd8f8320f63a5c37891e5106e4aac85592170cd619a46cd8554a46f14ec8c192370f8a367c9558836a46f4c7c41b4f639bf6347468a8ccf19923aa413a86bd06f20dd493c88351ec648dc9b288350f6a4ba441b5365a6ca1f149748836a6cb4d948c1931f106d4d9641f883b0e7e20d474b936520f61bbc3758f830812493c0708fe11c2215646f386690bfe3abc42688152575493e41d8835081220fc39f831306ae20dc3ad8483263e1cdc8bf865d1d4e34e49274e639aaa35648be52379076102441f873f1c421114227844b230648dc3d887b50fb21f6c3dd86c91cc63a7c070831327120d5c8cf937f23c948de41f844f1c42102439f9237107e113c71084090e7e1bbc3769365271203847088fe10ab2379c2ff84a11d5e3fb440a8e8ea46f3c6c31c9365271203847088fe10ab2379c3348357264e17fc25092370636051439b87bd1d5e1e6c705537f9eba1b9a731cdef09163c32705ce0b02ee175c41c5389862605041ab93889ec70dd468a80df1f353b96717902aa71b17cc2fd884ca4cf370c39f915ca52f4a5c41f53658ae220fc2ba936523c949e693c883524ce1ed49748836a4cf347468d9379107a0d4c6b08d1524ce4e3499d83491fee3f0c1ba8ccd199e09d46648ea924f220d41bc86bd1dca206c97488369dcb3b946fe8f632652393473180a89dcb1fd441f874327161d6c41b519f8ae615dc7574e639cc602aa8a0c81b0b2249b27f5ccf91fd549e69c6933b107a4de468d8d1d24f20d4c1a48d611fee3f0a93cc83d1a3a4e049c6883d06ea333c6648ea90d7a345468d8d1d1bf649e48a08e6706a60d2411f8ff5233e1d6c41b5141a4f24e3499d93791a3634741a983491fee450470f8836a28309d46678cc91d521af493c8d1b1a2a0d4c41e938d1a3a0d2411f8ff5107e1cfc1ba8e6701c2450477287c1215620da772cdfb04ea1af49c6933b24f2346c68a8353107a34741a4823f1fea20e49bc883f0e7e0dd41bc91951dca4dfc41f873f0de247047bd8836a6ff0c6c3fa837726fe147c82a8173250a4a2c31f91e5221d450641f86710cda19cc78d85550aea3a92772c7f5107e14643b6937f0de247047bd8836a21f20e49bc9279271a4cec74e8e2f221e3b943fa883d06ea333c66486bd04ea20fc68a8d19199a450441b8e8d0eb647446fe8e4d1be2015472d8fd31c9e3d9c28f8e510ad61e0c19086e70de6416a887d279271a20f49bc837706ea0de435e82751a2a346c68e8dfb06a6394c41f8e9b0fea4cec1a4910f1fee08fc7fa873f1efa399c2ba81390ad6147c82a510f8a3a4cec41f83491ac23fdc11f856b1fea1cfc2ba8f7c9dcb0dd468a8d1d1dc949e629e9278a71b4e341ba8d151a3a0d4c7a78e669af739f45278a6314f22a2c69d8e7721b139561b28324a0af3a9499b845d1d89415682a90571c5e20dc7bb875b242e35a48e84ee59cce0d4c7a7538382e2051a7a7cd070635358629e8f1ea7134c9c2a9538d999e34746668ea1107a4e347468d191a36399477093891ac242f47fb9379199e332475486bd04ea345419d853d1e9e3fd49c18413106d4e0e9c18e43115a20da9c1c83f0e7e1fd499b8ea50dc647046c287b5210619b439c4f4fa6f2347468d8d19107a4e347468e65067614f47a78ee12712358485e8ff706ea333c6648ea90d7a09d441f8d151bf620d49c09383106a3b9472a87b50f76399c6bd901e9cab102441f87430fea4e2c28985711cce0c6c070879f0aaa1e3433887c10e714e0e9c18e55082620da72ac83f0e861fd49c585131c8622b418d8e550f3e443c3c686610f82197c39c53838e861ed43dd8e670e6a35ee07084891d3e37ba772c413106d35863fa90bd1fee4de41ba8379199e332475486bd04ea20fc68a8d1b1a3a37ec93c833b0a7a358429e8ff5020620fc39f8e670636467c77287c11d6e407c39c8d7b27053b9641f873f0fea3b947e1883f0e7e1fd437586ef0de21bb4752937f250a479420385191bde382439f8d7b0e6e19c407085549c133e0c336867f0cee1ce470485531f6e41e2772c6e320f647046bc8ee526fd358641a874327023f0c6b0938f1cba399c3a18f3f0f6a407c39c80e12652)))) (q (q (q (ReplayFast.packedGroup 6 0x22b47e150ad8806135c85651db8c7a476a9fbc3fd1b194fd62ce93f38a2e41626d2ce431be6104c6d253f18f3a1e1a9f7c63f1ee54fb62b885090ab1467e289879f233d4fae2ba84030aa5423e3ce908ea7d3120c41b53dd948e4f729f3c12b0b3606b40ce51d796be20f441d8b4b201e475a9f2c74321114f7686b93dc9afb35f46f753e3837e069a9f0c46126a14f7e08e9242a3933d6480a91c8a7bb407469d4fdf96be20f45aa8b671fbd4f6e3b1903ca7b3111485953bd81c64ef2759d071029a051a9d7caab275e2ab2816cfa924aa104c45a902ca79b1d6c39d53b3a7664f3475951fb875647ea868c7950f3621328e4cf311e9a472272acc31186a395286dd0db1e9943063a186a1275946de42083870756428a9d6c48320471d6c39b531d8d421d6c98e53b7a76e408c9d691b69ce74eb48118e72a7734ee48604e23a76e388a865d023275a432a87ad3b721e93dd69db8f749cf7408c73d50e1a76e408c9d690e121a13f5e81193ad1fad39fe81193ad1cfd432681193ad2191435e81190d6a19b408c9d690cca4cb408c9d692649cd7408c9d68e6a9ce3408c7384d3ba75a34ea862d3ad20464312872d3ad21c9438e9d690e314fa2a4a798d3b91e613d369dc8f4ca7af4edc5c953d5a75a29ea9e9d3ad14f14f469db8b96a13f210484f888520654f3e2408fa9097548f611d9050a66b4cd491e51858b9a46129e6d20120bd4f2e06f839306254f2607190709a670c4c6998316a2bb20ec15e915c9c7b4eb49db902316be38f29e3ceef15294f168918ff4a7872adc5408e84a78340847aa4e839d063a1a9dfc0d91a3534a66948d0b1be14ef60699070a62b21043569314a777037c68d53b99916200464653b797121af45c553b5954a3ffa8a6d14d0c2217c289dc39110820ea489d88e3206d4ece75988a91d454ec62e9817d10714ebe0c181811be14eb6537812b14e1495e41c8a971546495a9d5c841072209c48194d6185de35829d4c84104e23dba7d6c8411f5a42829d3c31b10e20c5a9d2ceeb20214ba661a8bd325d14e8e021825325454e860218f8aa73f1c843898f1aa73b4a6c61b539ba186417a9ccceab1e354ac616492b09c9716a47254fcd85923f32733c1f11ccd45260829148a72f1d0c36c5395a19e3f6a670cdcb0c7e4a2c373875719c14a8641d8df100824a829c9c1f107220c6a9c8c1f120a13f3602082389baf406c92c83409b9337246eb928a9e2b2aac0bd8aac9c972a047778a892585376606f92c6a37f0ba41c991be9b97372c6ec928aa58f06e49194e5d8c7e4a2c6ec8f72a71f27544e984ed09d6213285dc0d92175374e7c791671079384e7099023a04620da68eca8b153e34726e3cdc71ba64a2a7dbd26316d538261c882e91ede221484f505b8d7a3dba748c3571d2146fe1aa91be9ca317ac5604f679c4205027d6c89b1f5947068e0863f2515396e06e81429b9b406c1a451c1a3821ae46e68dd91ee620da887c2e922f547066e68dd923823dcc41b5055907e1cfc78d51c190820ba435e8393025640ca8a1c65d2285382e1a982e906913a3e081937f86b60d0a8a3c109228d467e3c588d30f19458e41c861722c5483689181f124194cd615993349daf37c40f78ed6a29f122c8a753899d0e2ad456452e9a5c23092906d20d107d33f68498cfd20d13a1e8708e86a36f43848db4fdba1c23f6a744d0e11d1143b687090ec9c77438471d4fd7a1c23f5a71ed0e11c794e1641f87df1f054d6e24187490e754aee0508834a21720ec1ab84091b9d35ee39988e10e6d4dee41a874f0812422273bc8410fbe1a9481f52b784464bce1b58e46a0f72db49164d1981be06b48de806f0281463e420881b0d7240ea7cdc4810bee17c29bcc0dd065a0c628e3cab91ffe40348e34d1b874a050293cc35b02060d028cbd24310ce465a68eceef15693d8e1c7908ca46f48dc13a883f1ec6111c68e837706f23a6c6678cc91d5249e441d873f06ea1af468a8d1b1bf6460c9bc85b101c2141428483131f3637bc7be83570802463a9bcc83f088e460c74d873f23ee4de476a85a7106e3a7c9575379907e111c8c18f7d23d616bc2b891831ca6144c6f7906508021e7c2aa835706354abe3ad8de69ec70dd491b8e2106f23d8c95781af028203845af883d24f22d2441d937906ee333c6648ea90d7a09d441f8d191a3634746fd901d20f64bcc87087c51bf6347468d8d19199e33247548275107e1af41bc837506ee4de493c8f63246e4abc83d8c3116922b045378a8121ca291c80e8e2714f62a348758e3b21de38840d78d0516be20f441d8c4f17164adc8058bb5173e2f7c41b8e772556125c9948f1d26f642dc41c8a9723de28cc6bd8eef15462a7c87990d91ffe2ad47ba8d3b159a2b2487b8e851d123a1c867926316a63f6c5b58b67218e2e045be8e23172e2e4c8898bad1752445c5e08bbd17ae2f4c98492e11c3646d46138c37186a442c95d52f39d8643843fa8ac114de2a048728a471c4e29ec54690eb1c7643bc71081af1a0a4bcc41f873f189e2e2c95b900b176a2e7c5ef88371cee1d6c90b90df1bce4d6c9c28a4f08c23bbc0bb91ef14c643cc53c8f75151243dc5528fff159a3a249318b6b17022e5c5d68bc117ae4c2470d8d6f152e4ba469d90d923ee28ca974d0e11862400455a8ac91d0e2d4c5b38b7d1726) (ReplayFast.packedGroup 6 0x3fb2a65d4cb106d3d1e6278fdc9e0b3c142a954bb825e42d2a65d4cb297620d47a386b11a2a12042fc90ad227e3454174822304fa533289fd13f0e860e4c174912306d61d6c8608f8f1fc6391ca6683490a7a04bc1ab888d214620ec7568409209636ac6ea8df29e8f0e4c1748129206553662328ea50c7e1ffc374534d80e24d32a5dc2e92975536e91a8deea9774664a5d54d788c21b72a5dc6a105d252eca6b8e2f09321d6ca6d846529b208547a354dba9ae070441c54bb85d220ec39f91671f1e1d6c76c54d78d42535a68bc4650ffe3b1c6f754d7a9ae345c17f94baa9b34cec815537f81f64dfaa6bc49922ce3e3c10a883b0e7e1d6c39b4f4786d60d2411684651e8e190c3ff86dc9ccb190c73254d58e7e368c39b52c395124b0ca124f6386b23d8aa69d0d3203a512aa65c2e9299552ee08494baa997532c41b54d19d6e4a02a67c0dd1ea6342c18c54c782e2531a8d6c50f235953361b5924d29920cfaa40d481187d532e40d86ad09324b7c8b354c9820e37b2a63c0dd1ea553161748348a06b40dc4719034a9872ad4744549ba4c6526aa60c835080a135c84254bf99f637c284cc465213152f696e8df0a9773e5c73054b997024f42a5bd395201a5232702d2611c0a4baa6dad10f1079362617491789ffb3ff484e8d891b6952d68f78dff26e15286a508bd6a9670e4c0949032a52f1194371520ba4164a5aa2ac83d16be403ca2a50f5843e43d2905c639241551c694d8c25186e30d48ee94709b6b1e348fe8db51be552c611582eb06813a2e10d9278a81b0e84a064f319e623a2a88fc637223d516e5d48c37177a516aa57d2d7222d41ce1d487df213d359e6b39072a8d33a0ca3490caa95b3a248764e1f9ac6359470f502d9aa640b2a55cbd31cb14d260819348a9534cb45b554a797aa3962a35d46b26e14d1640c875f2689529632d8f28a9473e44825548f96be20f45aa948f16ce2d248079446a2bb20ec10d915c9cdf14748fe4e819d0239baa50d4991781527e15f80b128914d8e4ea936313a5527673890d8a9372daca4ccb8127a9525e5da9112a48303dc9205495872e01d40a2515193aa45444e9541997864454a0c4f9b8b0a3e6aa49cb49291d514688a9340a0032a04544900128a152465e18bd6a91f3f649eb8b5f218d523654090c9272a4f1c93250558e7e4154a45c8b3210551069ba826b28813f6e6ab8d51252d34a62098568a7873e5c41b931d106943d613d9202a16735346a290b29a3333346628d18a123196c6a790909ceb04a499950eda1da39d271dce3b1ce943be87690ee9cf338ec8774f319e6239e2740cf311d014f469e890f4a5ef4f445d753d5a7a22eb2713ce2727a9440e88193d49d132b3c74453d394ca4f4aa36d46d25ed51eea3d8840a26304ac89850ada15a20d2a05d40b10814e8e9d1883aa5634ac441d4e099c122102731cd5b1cc5442e1a9910aa28312648a05323823a4c8aa1cc6af2871453e32e914ea5f314dc97c4d5f81c2357a902c2e5240950b6a1693c29a0334046944d1d9a3a4f0a867d0cf1fb54bc6978947aa8332f5c5e99418a91304bc0358140a8cf27544e99467234943468688c40a51b20e4232928ca90f0e4c819548597ae2ed45e0548383ee41f26bac4631ae949969328fdaa82f505c61f54818f2a3102a3fc5850be140f63fd903ca8fb2ad4741519b9786466aa16d42d1a395106a208eea9d0f2ed45de502d906e355481650cba1963a1aa3dc3911d26427aa3cc39325e240caa3ace2f28e951de244848b1bdd51d60d6812903454f6e30d93daa8e734ec80054039aae500a867ce7f1dde433aa38cc4323933f7472b91c8a8df11847ad522790721ffc23286170a3a489a9ebcb7f27ad50b6a348ab4a8b72f4ca2d51d7a3ae50b2a22c9d513a651148d2546d863621b418a546b9c0247baa34d00d152d517ea2f8fda9f8f30fc6208f7f06720cdc7e354679c064d8a965d2cb0339519619b831aa8c746d461b5461a1864222a2fcf4d219d51765a5883b107a2d7c8079408a8b7396494d54598f264842a2bc79f250939a67cb8e68a8ab2d9ca23545393aa03344e95451a7863bbc55a544f818a461aa26cacd1d11512e53193d2a4e309349385449a6ea0512a1cc4472871511e5be93d6a88b38049b1544390821fdc78e8fb0a883099c9ba543fa1b234eaa1ec12d025e37b2a1dc73f215550e62c49224a86f1c2c9b35417a82e3102a1acd3b151550ce08e90b89e9b34ec742526196e62dd493086991099405680a8f4ca8632d545b3542f96fa50b69eb8ba8a8572dcc12d8b749fbf3f7c9eb54299ad6473a9e1ca8b152a4b1454f93c2a84f2ef4971542595923a1aa11cd3b15162a7aa10c3a11095393699d8e4ca66b20ec1099334a83f475c9eb541da5e2470aa0dc39301be0d849788312a19b43347ed51cfa39e4beaa0cd1011cb24636882929b231a4ee2a0bc337067237c2a0ac45b1d89504e2238e969ec706ec1688f62a64311849904e239fae38f47119411a01e2d22a07d17d11663df2a06c2bf2119502e1d5838b214550268638e22a80f18dc94054058b0e16246f754039aa23a9422d8f7aa80320ec15e905ea7ff21041388e08a7632aac9d88aac9a1b066c686819ca7e318fc9f8503d8c2640f2859cf1d21654ff63f69038a4eb04a408e927510714fee06c9070a7f3)) (q (ReplayFast.packedGroup 6 0x1ca43919361108240d4aa6883d014a029c15682a51f1e48f432e865b1afa1fd481c5275825604a4789d03510814d86aa68fc1107a20dc0508835014a029c394871b055a1c8c1528f8f07524d84789844524ea04ac08e812910723c9c32e923ca4eb0ea4819876d2a1e48f29b0c2a51c420ea41569361212620fcaa68fc10e461ca493a8d79070a4bec41e4f139c421c6c7c7883f20d6424c8ba876d03ce48f492c8f13237a368c723916f06a20c3c696836902864dd414c8d7ea5f70ab48198837014a029c1528f8f03ce48f498092591bf203649fd8da3028605546965361855a0ea4aa68fc10e461ca493a90331af21ec43dd883d106e028441a80a5014e388438d82a51f1e4ca4222844b247a543c28c92f91d8603840a09327030e42b49b08f5525f535e615683a92a9a3f04391872924ea40cc0508835106e20f405280a71c421c6c38a82a9054a3e3c6bc844508961b2c364919923ee48f432e865b0812543ca2191831bf2146441c930123fa37e47c791f71c920d4c3388ea103ca0d2469c818723264e9c7fb90110f1605cc94251fdaaa6344ca518ff706ca1fd48fe91e51f0935e61528e2107520ab4849906b107e3f04391872924ea553441e8837014a3e3c67181e710764c0492c8df9277e0364723916f1b46050c1b48d791a6a55449824f859f0a3692a51d13f208634e4a515553a3263efe3fa86e6a47b20ec1a983491bae079491e8fbeaaa30a647bd554f9f1e54e2aa6c0a7014a406a7e0c83d014220d47108443089e3f0405280a720353f0641f80a5055a0a947c78fc11f1e37ec32d9301107604341a983409f833f0432e883b06a60d241a0954d24b13f0615682a51bde37e4980883f1ca621041c88fc0aa9b078c91e913699c720fc0f88ce29afb36846be554b906a33a4a855549a64e17e40d0535f81be0e949af93baa3172f2c96b918aa74706b49d1934e9f5720dc20a84951f55551e41f81f12259513e0f19092a30f461ca2780bf1f31551628b93f30a9615b2aa1c505247d544617082232a21550641f82b900da424aa9fc073028554f641a84090c0a42127d0c12b0b3616447d08838a6234c446f6539190760d4c9c8553b842a20f27d1c11d035a3e8a760cd511aa63e44760553986ae0d02a9bd01d289554d629e8340a87f291c519901d287d54ce8108cd4a67306bc1cb8129267136be09483971a0936ce6d98daf1c2154c637b86ff10994fb630093ecaa5f35246a28d47255d54b67fb8e0aa44b167c912552ba286394c6f75213906a1d249095529825604d475d55279082162c3fb8ebaa08320f41b281fb208154968058ba0a85b50b48005523aa265092a90ce2100ea3b6aa8fd503107954765ea92e09e7f370c79f551b9b1a4792a8cc75b1d8d51060b88173288209a41368df0a74320ec1ad8cd119a64e82a8bc25726e954567108d04a4f71ae493d53999fda4e6271ccff706ca14643c251a3a3461a4471c4fa79512495c55291c6aa27384c86f8a4f28962a2c862942d2195478629c91ea9ff321041c982e3206536166c28d8b24a151a68649468a4cb2a5c93250d1a1a230fa927c2ef05d240fa93fc06b24fd4e3641a874f1ea13b8622b902ea0a720f482988911dc153a679c853929d24e3492754e98a723ce4a745419a7aa43e4a0c54cb998a3a4c0379062a52f1d6c94b54e790760adc93952df90821fd48c753c78fee11642e450e1950220e454b8eef21c13f5e5408839152e3bbc7eb50cb9c26437c527944b21b234ec8008a812192432c9e38e82aa230d549115467a17a45da873d0e728cd468e8d186931c7153ae24c947eaa07540ca7595110d424b7aa88c499106d540ea8188412a2253ac35294e6a10f20d43a78409210d544641b94eb2a2250ac98e94cb106a1264a8188410d5a1d6c39a883b06a63fd4129824d1ff200fc8f08eeb2a260bac80d8fa700d606bc8085513aa2253aca15883b06a60dac1a45511a33222641b581090685543e6d1935aaa1b11149bd550ba98e4d328abc61122ad50361a881bb281949fe06f927e9f63210475b8fb0aa1336ac6f955078e7e368c8555505a8ba444a9e6c6a12799540e17491669e9f3d3c189536d9d6e4db280cc2d5075e4062a80c1f9064953fe7699184a8ff183ca3f54fd8eb653c2853c3a3214d53ee7d492daa9f33dd487b54f7869e53d61288ff4a9e750f48b954f19ad23652714ceeb04ba4dd2a15c6a12999411e2fd9046a9d7206c42082e929d53bde350875b29a936a66d4883aa9d753ac77b86a1257a1d6c41b548fa88e523ca158e29275e4e5277bc36b22d14af67c78215257a3b627aecf5d1ded53be2ba85549dbf0eb476f54eba9d6206c42054ed8fbe3df2a75c2e9233153a69c685589ae7373c6b94f058dde3c126eac35706914fbe75293ef1be54b6641c92d92519532ea658dd51f1e088c10a883b1082206c356873f215620daa73c8410b221f7c81a534d9dd64d346f854e5861e0c347a94fb18fea3ec285dc11f2175538e0ae81591ea553867bb9342a08f1d3482354df89321d6ca6f4f058dd63a942038f04a9bf368c7e854dd82ae40426eac36b0212391a823c8110fb6411a7f1c84b26ea06dc0a251e1908220e43fc859b231e1a943ad928d0efa4782a66c75b0932407a89fc3570691522e7be8ea52915532608594c8a34f469c41d4d158afe) (ReplayFast.packedGroup 6 0x33cc1648ebca0874b84a4bd49717a9367e177917aa32b04ac2c891c4a1eb4dac8684f83a28a1542a68c8010ffe3bb441c524d844e49327b4c835090245b26c2c2f9067d3c6e41f8f1b1b0a3da2a73c83b0436539a84bd0c31d4547160dc91c49b171104229902ea46704740d79232aa7f0e94a9f5487a90e21026cbcd971b16425a9a3d3472246417aa89c48108961d3c26a84090bf212ea9d1c83709061d6c7ad515b9bde10548ad539b907608549cd4eada3623ab27d1cfa32745389e7138a59220639f4519887b14b54e669cc883ea93f0ad4a4f4eb391063acaa34d4692195482e41f874f2415522ea45883ea7674ecc41a50ff824643fa735ce6b2a254db66a3936caa4739aca91548fa91e20f26a6cd4d29a1532e09794caa9ef0854a7b52bd84464af28abc48122ad35d63538d74a68b18549a2503d8f5240f27cdc60f1f353f6e6ac8fdaa7874c049e154078d46501a988c2fb026e497a7abc8411eae428284dd09b10713de67bc8840a44b1b1491250478f46411a85dc2ed217544d61129134a6431a9c99050919a9242428c5d18b17914c6e98d8840a8f3147c08b856aa0ab415441f5385a2464e12820c0df20813b8621f8ee0a0830d847f75035867e21d41a44e919fee0d22aa6c2ad0e2a0a947c793292a9a028405380a5106a4b6c41b8e91206a3e54820883d247a1974a3c8f952332333c6fd84d50e361c8c7c793110e521c6c38a8723224607940f38f831076420c3dd87b10f72372c7d492f9263e543a988d3110c861fd436e84611d6e3ab2a3cc12928f13ab636e8e5d08c2130425f8eaca08340d474880a1106a20dc38a954d26524b6c26a82a91f1e02940538f95106e028441a883d20820d9487a81fb19aa46546cf9123208614f40c3819306ae08b46738d1f1076481c204904b223a3e448f28e011c2237c4070830d19f540d674880a1106a20dc38a954d26524b6c26a80a5014e0ab439182a91f1e210481a8d1324ee4cbc19f8349031a061c0c992032166528a901c839107a410490181fb208608b46738d1f1076393490380551fa63bac74c8e4f19ea4042a51cf8f107a480c0fd94a2a4ef028441a883710823a446fd954d0e521c6c39192772166185caa98d631e4149de0508835106e1c54aa6932925b6135c26a8f7f186249dc86f9103135226fc9228e7b1a2654dc547901d148e435c69d8a8b154a3ffc87190eb206a31dc7488c4f1f1e20e454b8d1d1d1243b461082eb1c8e47dc1a4819914660d4c56090cf10762d245af942516aa10249318fd916d641ec8788eef27a22ed478c5553aaa62102772c3531c2d3f5e1a98348a14f06c48534d13a06a3e3c0848e46aaa73c747935035a06a0dac41e503581423a44aa69329014a029c15682a9054a3fdc4208dfb106e20d438a92db09b6135438d87231f1e0bac81a83a9107a0d8c1b4923d0cba481c2049089264e1814aa9912303c2344c0f39083107e3f5c99d88ad20a63b948c195351a5a0d44187811d1c52051a772c6ed1b493f5e41b8fd70222460c696811d1dca4c7a7ebc4d509ae3f0c8be5035a06a20f278cca97106a49144d48f1921122b043008a811fae38f49eb8bab25ee2f0c5de90fd17b2440488293b9188e30dc94d8e599cb22f4c5ea900b1742444aaa9cdfb2326554c6ee87f51c1e1b7479c8461098212fc8c18e9ca06b1ca43918841206a0bac38d8f8f247a197489091930fea40e436e8d811d6d3a4693b90df014226a44df8835106e491473d910321c61c54aa6932925b6135426b80a5014e313c394871b055a1c8c7c7930124b237e474883a918420bb47238f7f1bae35f41a991f7148e50fc41d8b49146620f45af901d2a6e2a2c76d92072a1e0d945478aa51ffe2b0454090cb186243ac877944d291a0e4c1d2912f265a2d4c7ef8c77107e2e7c9288d2d244a2dac83d8ba91dde2a5c8788e3d27a250643798bc89dcb3ca46c08ee503453a4605380a5055a3a44095930124b2028441a88370e2a553499482a51f1e4c4c41e82ed247a3b6c9038409211203649938eb303453ab68c191e51d394c4e156954d0142029c052883726023a4441a812b262637e43918f8f107242cc6d18ceb107548463d387a924213a469808df9014a496441b954d014220d405387290e361c8c7c78e911f2a0d041a9883b263e543a748c83d1d223e3c3918729014a21049808df9106e028441a80a72a9a0ab415290b31b463ab43fb903a9d23029c8de8f8f0e461ca40529259107a028441a88372652455caa682ad0e2a0a947488839014e46f47c787230e52029441e9301106e0284aa682ad0e2a0a94a0e903b05de036491e92071d653a460d1932721121024756941d207533ae1a98dd69d5b0bbc91e541d8fea21026bed2b71079513ea27883ea5f7437ca6995371466293c523836b26fd3ace0c2818d1d6537466e88df2a3bf1ffc8ef5275a67e39629b0ce0119b9528e891883d1f1e0d9419f83492086040c116883b0812528c6d14fc1a4b20cfaaa6d54d1f8220f47108729055a1c8c152936124ea4bec391872926c249d405280a7055a35f4a3c8d7d014220d422584450e461ca49b092752a9a20f441b80a5014e0ab41528f8f072650748fb923d1d5a466432e865b1b463adc8c185190fae3c74675883923da39748f28e111d223e1297dc83f074a424c97d91c31afb))) (q (q (ReplayFast.packedGroup 6 0x342e6858f52a67f445499f55798246470a745c2e91d1555de034807b04e604cc9775025876a4092abaccd919a206bc7758071023a4042ab9d37322e155c64208e9322e9353622d91e49b631a8c6d84f119a9e3c446a6556f8eb63b62ab6d1e50a7217d48f58df3080e3b54ab5c55301c20d5c189556988ca1d6c36e556781ba3bac96055659dde4e52a4bcba1222a525a94cc5e92531558e41a84091b19558603a8d1aaabf4ca4246819aa7bf206c9ef53f39bde14149f950c7872e0bd41c253d7a7ae2d7c863544fa89e20faaa3c83f0592551aaaec10f19a9556e41f86a5241d3f9641c86170a2e3f92aacc8370eb638c2a0dcccd03ca506a9ecc59f27b13fee10a81091ff5555e80d9178a8df51bc41b55559d6e2102aa8c0751f3d34d699385f50341358e40087f51ead35966b28d631d393b3e28b8ecea50b17540bb88389d432d7c41e90f121e65044931544f8592513a8fec2592a2d42d68de90b49aff104c83c50998ff24262893c5a3224d401641d804506b60af410d90049cdf1fdc7374d7982063e027c2ca47203a40e2a0ecfa72899546ea8d8552a59706b49654d8b8d8a362a989ccd119b24d3aa0ccf2922ad35c66dc8d70a25f02845ef53dda7ba3a129b0d361231554c6a988bc8a26720fc13b91329afb0e4c17190a2a1e343c45af8b6a9b030dac67d50d99c26436281cca4f289544861818c3e9bbb16b42da902ea0fb086483e4f3b8c163cea9dcc3a5298d3c6641d821d256141ee03690629ae715c474e550985c647b29f2d3e510693db641a8fa91ed936f60df81c310953a3e7fb8e8e9f0704740d781a09dcb3b9441d5221842a488269dc57520f14c665518ab89db7210409a92729c6320dc30b8e30a7572a0477790cc9fff0b2441f8dc30d5a1cd29bfc36b042a4dfa842c2151d1d4b9e35692e6a82b3a94a0a8df2a767206c86a53258cba486a70ac6a11c2a20fa673cce7108148b65af932d16d643c49168f7527aa2f0487e92ed220a2f5c984929b186e311c7ee8f591d02405472b8c43186a30949708bd3264a2ef270ac6b90d7a45d2a7ec8370c1e1194a7e535986ca4d62769c4650eb63b4a8efc75b23bd4d66111833ea61b37cc8c2845d0b91369e41c860f08ca369a966d00b2375535e35d94d6a3e3183c8f8527390820ec47ab4cdf856e49c47d1548383be520a7cdcbc905322f2aa27c83f00ea0e5ca274ce3907a2d7c8f790f299df21042d092dea64b2d4c9924e838e6623743984e7f9cfe3bbc7415325a8aa2ea2672cce5264a0ba44205531aa622f2a9e1c24d04a64d3a992d3252786026467880a519de20d441b881b0d721d6c9bb931d0e6a20ec6e18ce2a78733949e180a7203540068008d1d1f362a5a9e1c8370d72206c67293250eb64354a6687351f1e370c17582ed20364f0c66f9273107d4e0e06e9382a73f038468d4ce599ca20ec9cf8215107933969cf8ce5044620f276ec74f1db933969cf8ce51f1e06640cb8191264a062c41b93770eb62104966937720b54b3641a92cd0bd61794986883f1eae3dbc40086bd1d264d647ab80d920e20554960530d8e7e1a8498652cda59a38547b7883ea6b34d6441c505ba1821d2441f905b275948861a992209ff70d4c1b5834aa40341449008ffaa12f425c9d94ffb9ff6430c7fa9084a73f4e7c41f8199032e062c8fb930b10763ffc05380a501424eac41a88370bf23b6c41e91572632164407095211a35550e29f9542a51b3adc6734edb832e4e7c7ff883f10364eaa7ffd1f71ffe17d40cc930b107654e49928edb032e062c9cf883f03324c2c41d9521074a4a349cf883f03324c2c41d9539032e036469d8835013a45cc9bb8836a51b052c04e8837251a20dc8a08ffea51b3d5c8ba917310021af49fd94cd0a3e05542f5928c9db720d476d84090e9216cc22185511f0617b46de4dcf88864c7a8a2c83b0e9210242fa92a51db6363422191450cb636f46e791610bda54228a2c83b0e9210242fa8f83228a142428285531b4635ca7ffc199261620eca9c939f107e065c0c583a52a4205049df8d3b106a02748b99377106d34ee2fc840929454e7e9cf8836a6f70784a414d1590021fe48514f699ab235546ad87ff27dd3c8635286a9290d4e7e9cf8f210332065c992818b26163da2766cecd1a293da641a85f910763c2c2048f6926f638841c994a302814e7e41b884110361ab47909325106a1d0c3ad931d2a9a1cea790c199032e06440c580a1106e3c8472383531fee20ec350883d2a06184429c8e4324ee1cfca0193ef26ee50ac3ad8ea51b4a2004689930d0c723d5c1d4939e9e4306641a053c981aa4f2267acff72069497e06c925e9c9f14f419f546583de51929f9d18327e53a6610a883ca5e708549795253a762494a7e9c21b2989393608492b6a947038406f8efe9f5b20043fa8faca10f20d48b68601089e22dc84354c586a65312929d00d24a620e46fe8f151be1480e1d483a5072620fc3568f12a65f15d4208856aa4ef104c2ba8e9ca033070c1b490189a27210440087ff214604d441c4cfba0420cfaa8cc4650ffe546288ec841075e210409a90a2a17f04a485f504b8d72339a846c1b52119481e66e8dfd231536be03a8dae9a3f1dcc6184e3383de38cc8374eb990723c743fc92b4a5774aec75c529d856e4a72673c7f52636232c81d4cf380da) (ReplayFast.packedGroup 6 0x20f2a3fd46127a1454e41d8df11d1a413e15e904ea47f4074a4e8f4c9cb705c472d527fab0649fa800d01d1e99471e9ea946196be2d9a9d9c49927654a8e41d835327224a8c6e19460a297450441b559190760934ac851399fee0d228edce97088e368c8ed8dee9c7720ec20491431db9416e30885391b4944c699385f503394da6717861103353b7641d8da31dba37ba676c10f19d935ee24187491af54f4e3a493ac9faf0b841b282151fad510607083911ccd3e767ce9441107550861cd94209c27384ca2593d326d24362936d1cd1b49413e020904ea23f51cc9c494252a6f3bbca56513da0d633a469054eb906e26fc92290d69c97512c8e98e70a2b333940d350c59d26431a9bfd51704c23baa714d44d1d41545ea8b8e28a02f405c8f2542da2b6495a863c3b10246431a68ed0d91e994b169429064a95b2a547a65013907610243a49012ab2b0c644468314a4df4e4c7a7926ea87f20e454b8eef153e530a738ce7128964f4c9b4949ca1e356647c2541da1ca5072acece8522b643ac92b959c9cf7566473d53d597064f5297bcb8325ed4f465c193d0a65b4cb4878540fa65a2db2931d26321e1562e9318b6c9d132adc7445425956e5092713ce271519566e7138a8ea1c7389c8715103a2062a328add103151d3a1688190e29ce739cc74250d39ce62a2a709ce1321a5437e70990de9ce339c48694e7f86ae3fdc1a4549f816a527a8a2d145106939ae7358e7ea9bf206ca6f528da51a21029f9d40527e538ce719883ea6a74d4c8ad54699cd651a2987c81b261d3c4629c86090be617c2767c5371d9d4c4e66b93129b17124c6c54d7d9afa210276ecedd1075497e08f925ea4e349c441d4fff857a3ffa689c7f51a25412e8258840a1ff0b8c87f536d8b3a4db26a4cd491e2149e699d8e2f204d4f6635a93d8a8373324a0d54d78eb6535aa7bd4f7107535d62c48d74a9a7534c2f285ed0bc617ac93c959b24822d2c8f0883d2b16270491392792b364beca6985e50bda178c2f592411696478441e958b1382085442082e92616043c086927728f620fc39f86a12806503aac5ca331cfa440c7c2958b203a291c97d884124822d2c738943f2b2a2a2ca568129258a3474a168a971ec64dfc4d590c5042a210417494c5236e0d8c1b49150a6ff0854420874905d253149858eed290e3fdc087810d100235ac28e86bd1d263df49868e63116620faacdc10925e620f293cd2fb108249e410a883ca4f30ba493c54d3a9a6566c9bf883ca9a720dc70990df220628cca698a8f2b1617d4acd9241169645642c2858f0b1a179c2f48839152e495ca568e4b29d644f46d18e82a9d71a0c3408550a27b04240e0913ca2b3184424c9158ab37566ca7588370c2254dc6729241169645642c7858d1a5616ac2d68e19907e450c70c911f1bdd53ae24c8836aa6f384c86f9103148e293ca9b958b287e17d429c9595295a347454b94eb106d566e97d884124822d2c2fb959b091a20dc29c926d2262163c2c68da320b5566e10d92fb108249045a58837137e39c486f91032b3638ec1ab8f0b2272452c8e38f852b2a4004ac594ac9c77566c4df8e71106e086c97d924116960d4c71d93a9107e48fc2408e3b21be440c2fb915328fe20e4ac7912b151e495ca569001238e0d0291fc44f1082086c24083531c7610243a485f7247e14249e795a1021e04340888ea929d64284936883910020ec48e055a184360d0291fc21b247e0d028e3c103021250fa91fc103022248fa71dc1950681566e97d82e910813a6e74d8f7cab0f293c80e944aa5f726fc73890df22064becac38a95107220dcacd883d25f620e44df8e7121be440cac38a95106e45045608e3b289a471c9bf8f84ab3728cc8a094d31582566aa0ed0eb28394bee41e89bf1ce2437c881821525f6562cad0809d19ca02645608e3b289a5654acf81032aad567e08e9197137e39c4a1f55a1937e39c441b95a12b3e20dc9208b4b0366040c7c093771d16568aad0d1412b41568e40d904aab3f0bbc4df8e7121be440c41b883d042a45045608d9f22ce4beca1f959e9af306cc6bc55a19582437c8818a3329a6562c71d944d2b2a50fc0e081091d91567eaca958b2b3b513471d541da83a38eaacdce3b238e5132accce7121bd565e41f8e952a8d56565478a8b276944ae86f94d31f0a44ac519558990722a5c7779318a48320f492095891cfa440c4df8e7129a6562c54790ef1f4e4ed45408a8b2b2a565c0d789bf1ce233948a3910f287d565e73e9103137e39c4a69958b21de2a3c7d38a81106e4504420559590722a548069318ab2711943ff8d6eab2307b47fa5241ab1239f48818ac11cf2562ca6989bf1ce15626ac490df2206438c9209591107a4dfc51955919f0a2a3c87590ef24ae471c7d38a95150256448a08836ab2333944208a33020639840b18eecab1f2a5c41c90e31dde43a2ac6d1032b17438c54790eaa38f2a3c55191c6a483562486f910321c628cc5608e792b0e43ac5478f85023a06cc9205589937e39c2ac3ca951072438c87490eb201a2a045465585a49a51eaac1c3a907263de2a5bd40327dd432686494b6a5632264958901aa997332ca65546d881251b2ac0c7a3109955fe6ff9416a4cb048ca6354b7a96e4992958c83b03e24ac2abec499106d55ee7fb94c4a87b3334662943d24fd)) (q (ReplayFast.packedGroup 6 0x122475b562f9582570ca75911e9f1b2ef47c64ffda30645543208f2c9aef08546bb4edd9076102429d8edcaa1b20d4244950c9aef0ba430b851d0fee0d4ca9695352aa74e1c75b94289a9f20ec8a184090c2e14743a18e3b1a9e34e4aa987291aed52c630b851d0fee088c1aa8cc7020606b46cf8e5f29623c24980841327ce3e047fe4fa385c245ea847c63f1b92423a81ac2e106ca088c81a53fd8fb24ff2b04c14320224c9ca5151bb98622f2496b900b237658227a1cf4310813f962ce8fe49a3b291c68e53dd93524f7441a4e3d935220d441b89bf1c79337e08e883b074a337aa75c9a929d620d29afc11d074a06b49af8fa3051249c295fcc21107e2e7cae18ba921f62ef497695f72612441c9ce92e322122f245e592d72be61c2c95f8e809d1352e4a3f900f22494f7641b89bf248a4f72a9bd4c32a6e3a2268eca33203a3472b16c445263d36160868d84ac57043492f5437a1f630845de95f72c5258045e48bcb25ae50dab14d309184243e4971910123b9589e97c8dee9cab30c46108bb5201643ec72a5625aa3a4772905cea5241557e66108bb5201643dc8d08bbd25da4c2497195f8aa7f30fc9b3830502e654fa76ec5371db9588e13a827724b158862818deeac0f38bcaa44e3da48a38f2afdcc272bf53f76a2f94089f1b52acaff50a19ee2472a72ad11325da4b8c88b9109184a395485051ffa3fe3e32716c1ad1c5947766108c252bf647747ee90db2c0e3a02b0fc11d25a2359c982934ea59719c4a514d19874a047468c92caac3b2ed487d8bbd2bee5802b0dd0df1f095866acd9256a04b0b548124fcd84a63f32b0bd0db1d01585690b90d4a85b4e3ca91508d871a42329abc75b26ad53663ad86a129b1522e350948aa3a7474c7095611906e583cb089226ab0f561ca1655198d6e5462b09d19329ad34fe69f935585a64d52b08c135232d536e90b94daab0b512c74050bb852e0a6c42555fda2263dc2883cc21220d583eb07950310793b3676687a11fd9446e1c89282ac1f583c2c88ed7106e583c35c881b021220f41b5911b233220f288dd4cd223620eaa2dd45b2bf94ade87c94912c01583eb07883b10820ba408492951079583eb07883d106e210417492b7107e382435e94cd21765612b07d227106d474e8e99038ac1330845de95f7261258249ce8c2522124b8caf98bcb1d021c0495fd44b26ce4afab06cbbd2bbe50ba73dce7123a639ea95bc109256e20f2883cc252c11463687b91a125da4632afed1092bf93b3678285091d9a4d92afccc25236a57e48ee910d220d51c69849470ac17436c7405609984257e48ee8fdd28963a04b03cf592c0b442494d8f371861580e61295f8ac034bb498495ffa20a4e74afed10d188e441e7408fdd21b53dc65e98f70a233446462251b5a36a441aafdd1b518714a6e94d9106abf34a6c61c55f797862f6287dcbc121f543a65e08bd89d0b3a1487450e5a1ca43a2875ce8521d5438e87190eaabeb4394875510d98ee443286ecc7721b9436e63b90daabe731e488655f198f24372a25cc7921b540be710902ea6ff206c420558590365612ab3ccd32acd53cea798840ab8f571c41f4ed785d23b5a8c4d189107d47f68fe937ea4430b849104ced844e33b26c5c5951b15497e173925ea6db352c9b651558a7a4552ae1d5c31079434e70990d29ff304a47fc4e7b9cf6512aaf7cf7521f156a61b095a8abdb577ca23553199ba15f4a98556f8e7e55ba90fd21f21254daeaef9360a1eb43d4278936a9d1721041388e8a9e3320ec0f88f18abd70d441cf82cd211957a68918314a78f46149e35541aa82406aaf3cb4b23a940068009394a13b174c84e5461a8c24bdaaf1d5e3219d500610b804506c20794a0055e59eee41eaaf1d5dd2bc25112942caad250a2aaaaf0ccdb19b247baaefcd511aa64dc2aeecd591ab64dc26b3ccd119a647ba79acf35039135b66b68d66abb72d24a498fd925ed46369848c79231957664df90ceaacb43647a69564abaf0eac1c2556f8d4255baaeacea921fd47b617191ecaba721043fa8e76aba34f5c5d44e4b949e392aad5ca972b5620e2827c83b0426094c82755cfa86a50fa8f6c27123d957365d09498a3db0e448f651ad9d6e46b2ae5d44725ed53b641f86a529d957261ab8f1eaa6354c466e55c783e20e4467e55c5907e0b2403695b8ab8752a49ea55c197920a7c5e555bf96a6471aad5d4352b5556f6a1a9472ab773ccc7bd4e579e6641daa98c57f2a61471ea0791c6a937403ca4d51f585d247d280ad015189e395a834c83f03e20e4483455b9907e07c41c89092ab6f3394560545f90722a5c777945e9a93196c31b8d48ab6b18dc93d55b38726542aad8ce7f1b554dae9b58f7f09ea43429ead49924564f52ad7ceef258556b63d3856cab572a7c970ceef27114cfe99f92e09efb1a847be55a983e208e2ad3d45529253b5e17792dea1fb2d545af8fdf16ce2ea497b8bc321fa44048058bd6a6f34de476b5557a4ee4fba8c4c0752311331e6658cc701fe555aa76d4ed107d56961568bdeab4713740648834ab172d4cac54e8b8722427aacfc483255542868ee91c8a3c317d48f0549796aa3f629e5c35527953cb63fb8f2ca67f4cfca4b55a1906e1d6c24c860f26ad4f3ea04870128d544ae111958f86ca0d229b8d3711076403c41e51efa3de) (ReplayFast.packedGroup 6 0x1db46cf8c4f14664364a39953721da3d7c9ee8837107a088ca5881290f921ee43e088350ed61db47da87f5107e1a943a1875b279a58b46d1954d1d6e460c41d9607082a54b47e1938a9ebf2f7c98e90c10e861d6c40d87c10f7e3e3c560962d223e3adc8c18de7265a20ec7ba83531ebe0d24a2f8ff7270d52c641a883727ba1dac3fa883f0d4a52c430b93d91d6e460c9c3841524ee1de483a8ea51ee552c686f8a812206586c7d390eb203a291c41a8837107a4f746cf8a3321b22a24a39953721da1dac3b68fb5189e1fd441f86a5201630c45cf8c2110722a5c777811d1a3a51f49968f7529621d3c9988fb3106a1dac3b68fb50e9e4cc42048ac12b6e14e42fc8611271a4d4cb038eb727de15c46b24fb39c6e2d548a1940f238e3adc222931f1f6645fc3df8f7f279a3f7c87e866d175257fc5a4949127f252aaa58cb9f1502437c881961b1f4e40745238835106e20f49ee8d9f1466436454494732a6e43ac87688391dde2a5c68e947d265a3dd408e82230ed61db47da82ef0fea20fc352900b10762d2c1a995bf16a635841a490f91fee1d0c3ad93312962517c56095b70c22581c7219336a963313c61095a7175252448808bb5177a52ac8ee95051ee14f7641a8837107e402c5cf883d15024f749ec94b117be43043a1930f09063e3c6278ac126623cb441d8d771ff93cb67c786170a3a1fd4352952f1e5a196c6d192771e3a4be4a14d4d91be53ff686f91032c3650747d3944d1d423dd45af86170a3a1fd4618901d18422a24523883b1696403c1a98fb71ffa526493b94291efe3a3c95b8a331752436488f941ea96320dc9ee94b1107e1fd428e883527b220f41118f2d0c2e49dc352875b2286546482b8f1d2c4d3cb629e91831cbe36fca0354b1907a088c41b8835107e4f749ec861708ca147441d83531ffa52c46bb952d0de2112c26a8f2d1e1215b49c386411e3a37bc9fa95450a9a3a8c2639302a96320dc9ee8617107a088c41a883f27b220ec1a98ffd24ee2e7c86f8a812206586c7d390eb169643bc5af900f21e63dd48058c31203a30845448a47189e1d0c987848326622b04a588f7f289a28cc86c962f223e43e4a0f8ba929224404aff94ab176a2ef29eec835106e20fc352900b203a2e7c540961b1512437c8818fa721d620e454b943f1dde047454f90ed27ba56dc9959389265a3dd4a1b83931caa50dc5cf8a811352586c54490df22063e9ca1f90eb21da20e47778a97153e20f49ee95b727124cb47ba8835106e4cac922883f201630c480e8c21148e53ac4df8bb528be43dc5aa91c723424404b19953d189e443c8828a332b4e2ea45de94ab273a311c8e48c43186a30947b8911316be388ab19c83d27ba50dc05280a704460ba4b194e5597be4c7486087430eb61ed43e28e372c5a2d548e38e550cb653548c1851920b24be4070920b215a3d9c8bf4e55989e30c45cf883f1842569c5da8ba923422ef4984939d28ba39527b3d3271ecd50de5cf8a812c362a2486f91031f4e50fc87590ed10723bbc54b8a9f27ba56dc9c4932d1eea20fc618901d286e2e7c540961b1512437c8818fa7287e43ac87688391dde2a5c54f93dd2b6e4e249968f75106a20dc995883f201630c480e8c21148e53aca2f8b55238e43e48508c4f2b4e2ea4a48953d220257fca558bb5177942869ee80a7014a406c41e82232c6550de5ef8c4f1c6e2d548e38fdf17522ed4a1b4f5f969656fc5a995a717525244b14945d222938de5408a4729d6517aa9ec8350e9e4cc42048c3f18823dfc3cd857509ae104c856902d2a7a41e42ff861b1c6d58ce15682a524794fe671e9114a7bb20d441b8839023a20fc35293dd27f258cc41a93f908124f7417490df1502440cb0d8fa721d62a24a1f90ed152e2a7c41b8839023a3bbc3fa883f0d4a402c618901d173e308441e8a4704462ed472e8f5f158238b451994eb2712517c2419403265a2d5462789bf1eea471c87b91a12b4e44045d48bbd29564e7488490a10a7a14dc9858f452a72111471d50a1906a20dc41c811d1dde2a5c922883f201630c480e8b9f184220f45408a471352581c7bf8c4716be472471190a0ac674c74860875b09061ed43e2865b2c5a53548c192f92c0e482a850cc43222642827afc223106a102417485390bf21844a8991e51b4a443c73f8552a7f34f74174883d107608541a99535106a20dca968839023a1fd441f86a51cba120ca0196071b4a4fe49f753dd973e2a04b0d8a8921be440c7d3943f21d643b441c8eef152e2a7c41f86a50fea20dc9ee8f5f15824e249968f75106a04743a7900b186240746108a4729d6517c5aa91c721f2313c3ad84832662569c5d49491220258cc5cf883f0d4a1fd441b93dd1ebe2b0480e8a81148e20e4a75945f1dde586c5448a97153e4e245aa95a717522ed45de5633a95658cab03c835215a581c93b4f5f906a1d3c29c90470c22544c7bc8f5f1cba36943ec9210a7bb2e7c86f8a812206586c7d390eb151250fc8768b4b24c63dd441e883b201e2a5c54f8835106e20e408e8eef107e402c618901d1842291c3a1875b09064cc4a7593dd28fa56fc5a990f9189e58d441f88350bf2516c8568f7eac6b2b04716945f14663f6471e944717564454a4894ab220258ceaff8f7f24aa581c856545b98622e7c6108bb52342507c880945aac63))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291c11182eb05da4c0466f8a3321b251cca6190ed05d204746188c21106a20ec5a594e7269607c415b92632afe49c48288bb51dd61fd435c8837248a120c3ad8e5d137e432c5a9940f28fe569c29c85f90c2245dc8f28da51abe39b472f55a795824324ad3946121f655dc92c936924aa4d84a2e91a117563e32a52c6b929493e368808c4f1f1955de08e83a52aee01bc72d8e8c9cdb06247364cdf823a037c0d68cdf1a32548468d545596aa503ca3f91bb28aa524a91ec11d107a088c9ee83a5106a45ec91e84090e92455c95f932b014e029415682a52a9a20dc7dc86b91d5a4c046758dd724b2036475983570346412499391232112388436690929d5b20d43a48409107a37ec0f391930fea1d6ca6b8f732362460c75b8def1b963ab471c91e5254a3e9489f8555264e38849cf52bf823a0e9441e8835257e047441e8223074a20d46fd81e704de520c8c987f51c2a441c9938f0327064d3c29e8dfd106e450c3ad94d71ee646c475b8def1b964a2c71c8df3227e36ca883ce150fea20d488392a5106e450c3ad94d71d6e3ab295fd2bf264e3c0caa48fb524b14afe41a9157106e120c8a187490812047411183a529823c1c9528e2109ba396c95f827311260a9c92c833f2a723c7c8b78f611a1a0da4b04835102e64dd4a8b814d20ce4fec85d90351d294afe710811d04460e9470a875b257e1fd429e92591bee3f247bb93431e823cf46f752bf867e54e478f916f06d258241a892bf26e93ed603791e91f914afe16982b1055d441e2418836a2af20d470a8837294b206c8a1875b26b652948ab5629a9ae37baa9ecbb5106e30c461091bb187e3104a9e879f1742481c5d491a1177a58a27b4c11d074a3da287fc45b1eb53da6781954924b201bc7e4814f2c1146eea3092cca47b047411183a51076539c0f88353056e49a49d39535250603646ff957726264c9c6af87f523ca18fc3ce928b2252043c74a923ca91f2d9ca47918ca9e7210417483a5042a399c98580d9021e53ca8c6cc311842518487d918d25da46ea978c8411c1209dc17483a5042a399c98580d9021e4bc27a8d3871d6d4b3687d96012c3a4b348d0557faafe54fa9eec83d106a20fc9ee884107260ba441b8f5106ca3d0c41c8ff902521ac468a8fd723ba20ec860874f2ad23e3c72787831ed13d4641b93dd10820ba41c98b9f107e308441e8a812c362a2486f91031f4e291c6188129176a40cc80e900b1e42344c7a88ac1283a5134627917b1466436488f932d1eea43fc5a48b532b7e441c5af8b67257e119428e8617106a20ec204874f189e402c5da88410446477413e827b1fee4964784953908263da429b8fb526623dfc8c695a51dba11147a252bf97be500c8c692bf2bda3dfa883cc2127ba2ed441f900b173e437c54091032c363e9c41e8841106e0e4c174812920663c846898f5115825134a0e8a89203a291c8bd8a3321b2447c9968f7521ee43fc5a495bf234244045a98c4f10722a5c71b8eef29262ea45de94ab220e3dc471e91129f6b131c7638fb49ed3147430b8f0908263da495c8da520ae131c99850ff973e437c54091032c363e9c41e883f27ba210441b839305d204a48198f211a263d44560944d283a2a2480e8a4722f628cc86c911f265a3dd4627900b176a30c46108835042a0d4ca96930b2a6a043408790ff1d5238bc30b88ad17be20e471b8fc309061d6ca018b55266e471c6fe8575215a4634a0b9479264e05cc9728fae9ea30ba441a8539090218442fc927722f643fc41d874f0812544c7a893ef0ae23cf472291dd1ded43fe93b82152a5a390ca0193eea3bb088c13e827b1f814f668a49178a7bb20fc41e883527ba0b8441b8e491076120c9ec8835106e120c41e883f27ba4774724883b0e9e04a435282e106ca43fcaae9237275a4c747c787c10f6a1f146ea8fc11c9e58b471d8cf125f2581c90553d990724f647f28e3b1dee0d5c895555d844658acaae95d4a06b33b46f851dda7ba0b8441e8365107e20d48ee90350d5a1d0c41b8fa30c2e4f642419331275a3f5c7c7883b227e393c2048ef71a7249dca145035a3ba4f74170883d06ca20fc41a8223206a544441d874f227e20dc9ec86ad09063b749988d4eaa2320f472493dca3bb20d441e883f27ba4774a888fd7169220e47778a812c362a2454b8a9f05c245ec68e947d16a6437c8818fa7287e2e7cadf90eb21da498c7ba8a471466436441d8409189e2f7c79b901d2bf22ea4a49945f0eda2b042fc848d271a206c78651ddaa224f74170883d06ca20d411191dd1076102441b8e4f264a1fd43bf94d71d6d477641e8e4927b954465238a81107a2e7c80e93dd2c362a2486f91031f4e50fc41c8eef2a222f7c41a883f23ba392487590ed1692498c7ba82e1189e45ec5198a971a3a2a7ca3e8b532b7e43643a186ad1e6e57e45d4949328be2b0494c92dea3bb20f49ee8e491075544641e89a921be2a04881961b1f4e43ac544943f21da2a5c54f88391dde4f7480e8b9f107e30845238835106e4914a888a331a3a51f49968f750d5a402c3ad91dd1c9220f28eec83b16921024adf8b53189e43e45da91a1220226fc866949317522ef4a5591dd1ee2444c71e8ac10bf2206c677938d2a1d4f7680e8b9f107e20f4540961b1512437c8818fa721d6291c41a900b0d4a20dc9ee82ef0ed6) (ReplayFast.packedGroup 6 0x3c726b5ccdf107220dc30b8835090634b49ee883b06a607c441e82150a3a1fdc1d292692a6a44e47a780e1270e35ac721936d1df63adc8e78def0c7a37fc22c8dc525063c3c4538dc31b1d337e9a58bdf27ba0e9441e8a812c362a2486f91031f4e43ac52388351dde047480e8837248a120c66f82e929d651cca9b8f4d21da4cb496594a5189e2d7ca548e89254a4c9c9c189bf291a2d547ef94612a794a969a588351502586c5448eef107a4f745238cdf29d63d3496588370d724f4c32d84832556203c40a94a51582313c8a184090e92437c8818fa7203a51cca9b90eb21da4cb4174811d17be30c41d28c21254a3c1c26c90f51c42396c0b9960928aa19c48924e5b823a4f741d28835107a4d2c540961b15123bbc5238cdf29d63d3496584090e9220dc7838e211cb6120c9558815101e4a9487a95630d724f4c3fa90df22063e9c80e94732a6e43ac876932d16be52a474494a51582313c44c82e905de2f7c6188c2123de587441a87491e0e38847c783a503e219c4a5183111a36515c0d6928b0c7e3db48cf91551b5558765a48b5316ce511ca30961d17522eac5d094092a1a3cb471b548d9582047452389a91c6e5234519943302a63f9a7a6d01d28e6447ca3e8ac11e9a4c3e9878a96a59720d441e93dd269620dc66f8c4f0eb61ae486f8a812206586c7d390eb169643bc80e8a89148e53aca39953724c620ec10a889905d2120c08e8bdf18620e946108b53281e51fc96593270bf21814989938315823a34a0f939128c24a7440a953f137e20d4922901d107a2a0452389a917522eac5d0935f14664324a2e52cb906a20f49ee811d106e4d2c2418cdf113220ec10a92cb21be2a04881961b1f4e43ac5a590ef203a2a2452394eb28e654dc9318b53281e51fc62782e917be30c4610941f28c22ed4966553fac3a54fc87a845b27454b2e41d81f1187e3104a9f83390f3a1e7c6a88dc499bf20d49a58837090620f49ee901d023a2f7c61883a518422a04b0d8a8921be440c7d38a4719be1d248a194a5189e45ec5608b5f14665074a2690d91d42447ca548e890fea1ae43ad92ab27a62054407865b25964c9c2ff931323762ed435c93d30cb63e3c24192ab101e20543ad87f516be313c204874917be30c4610835324d219c4333953501c215547f085750ae254c48e890f717424f548d0960126ce43d472b90d0ac0358043e087c519c23a7c6f98ee11bcd46ee5a48b53237652049b3845b2b7546eea2a87c10f8a33848dd8e21094a346c0708ec328de379a965d34b19be291c41e93dd186220d480e88372286529456090df1502440cb0d8fa7289a2a248bd8a3321b2447ca0e8ea116be52a474486b927a6196c7c784832556203c40a875b0fea313c2048749023a2f7c1d28c2129824a94ab18f0709b243d47108e5b25962d245a98b67176a51543e087c519c237cc8f292f91bce54345d091c721f64bb4882926102ee05ccac991ef28be511ca048ba922262ef4a8e95f728e149860a1960901c20d5ca9a9364a37720d49e9865b0eb610243a484831f4a4c7c7d492f91bcd51565da8b5f16ce1ae43fa94a91d1251548dd945f288e147430b929708ca3c749308de10b914b2e965926899bf20d49a58837090620f49ee901d023a2f7c61883a518422a04b0d8a8921be440c7d390eb148e20ec5a5821520820d4c8778a3322724364a39953719be4c9c2fc88a70c0a4c4c6ae8ac12506447c6e182c10fea383c627834906d20d8c9ba90111c420a241438fa517422f2487a8bb52459337e9ee883b24d203840f88353274e0e947a7883d042a44e441a9535208220dc241811d1f8a337c3fa908f22520d240c3836906c64c4c9e18d5d25064a8c1608e212891337e41a93dd1076410493480e1107a08549a583532a6a3f1486f8a812206586c7d390eb169643bc80e8a89148e28cc86c94732a6e498c1d281f11e9e403c41b8483023a3bbc66f876b06920da41b186b90eb63ba454b8d1d28fa2d4ca07947f1e7e1ae441d9129021e313c06c83a5150206a40d8813b03122b04a2f8fd91d261f047f987349fb32d2c7ec9447176a20ec0f88bdf186230849fb91bb247a3b9279fd3132786357479f9283254606fc1608e211f3e212a79fc83b06a60e9498981a11e7e4a0a66fc83527ba20ec820926901c220f410a83532a6a3f140f893a7074a3d3c89c883709061fd4847d19f1b8a372e6e58dc7211d371641d8df31f5237fc74692009d5f30fc62094810f3e1e6c3b78eaf1b894fde6108bdf176a3f1c5a58c311fb2511c62791ba9dd314743fa83a5106a20ec1a99269274e44e407093f126da3f1477491e51be615b43cf85b920c93ba641a8dff1dd24a0c6f78dc309164fda91ec2c11f1158c62459630aad755ac9b2534ba7ba4d2c41a923d10721fdc28e88371a5a185ca8c86b919bd4d2e42081292751363e41a8fa91be6363c7d24cdf9fca3b4c94b8def1acb365c7dc91e51ac948f641e822327ba0e9441a811d247a0bbc17582ed11324c0466f934b0e92102441b914309061fd435c875b1cba3c0c3fa811d0a7a49646fb806f1f923ddc7ad93431f5237bc79e932723d25522781ce5f1e064da41a18e0f254a3db48ff84db09b2144c795935d1ef6377c7a487932b014d2e4d490df1502440cb0d8fa721d63bbc41e93dd247a0bbc44c901d1512)) (q (ReplayFast.packedGroup 6 0x404e8b6883ea7534fa4979881b1076337c9d4883f22da4fa42468834a7d3337c41d883527d2404c0818d891079404e204901305d2142441d88350812180441e8f1f06ae3bfa801c5130f094fa666f883510764fa43a484090c023c5c80192f30f86394c6d193d3106d4fa69f4883b19be4bcc80187c3106a1ef43e08837210e20fc8f68e5d1f52120c9535311a62254ca9f4d2f32006337c41d883527d220f476787c528e93b3e30084090a120ba476790138a7a4fb2767cf1f06ae3bfaa3ac10328ea20da9f4c83b106a4fa49798cdf1072400c3e08ecf2566368a9f4c83d19be20e49f488350c020ba497990030f7a1f043e287c310761d2495990130a7a0434087909b1d9e53b42ba8da91daa483c1ab80e107220c4c8918d6d229e49eaa76d2b310761d2417487bd0f821f0ca768df307223a4c7788dc910761d24885912b10761d243009219063e0c8c9f9946d0916387489187372676469c85e869520a5404e80192f3102a203c66f8835107220ec3a484090c020ba43e28f1f06ae442c80991a31b1a557c71792469b1b36348b0520f906a102430082e9241e0e4cab54dc99b92371c8d35161a2c237ca9f4d10f107951d6a3a91aaa00720d46da82e920064ea47b7827704ea1af492c93e9107a3c7c1ab8e83106d400e41a883b19be20fc9f4916c9d0720d441d874919be1804ab184091e2e484ca978f009d6320fc17183b11d623a6a979d2f3107945362c885f709023d2c8a6509b907211742e7909a9f733ee46f754ed907e1d3ca76530d8ffe1474306930ca5e720ec9798cdf210e20da980d5b526e54bce41d883525e64c04acf8836a78f147430b93c6a6034c04979883f19be20ec41a82e91c121af413a827727d220d43a48e83200645ec92c95390c02102478b8eff0a0a368a980c837107620e466f93010cba196ca029162a60320d441d92f30e92120c74154a59d0e4c22979c83719be20d441d92f31e96394c7264d1b86c60d341a452f3a75220faaebc3892bad3c5e41a84431e2d410e88a90429d0f3a1cafb53458f524d129edc81727b54c1641c859b22c545de41b875b22ed587e96892cf2c3e4c149c1561fa59e5784b0f54599f521e64a2c8fa89ff33a5415b82ae9be303640929070a133426441c509f85d2427aa80c6b90ff24a5a7f2cfe510713e667cc95011be1337e66f8ff9107a0424979516982124bca9b5cd6726d53fe641d8837107a337c41a8ff922d139363ad86b92a1d3fe641a883710763fe4acf883d1c9a337a7fcc83519be20f441b883b1ff245a64208e4d22d20ba47c78e1527a53fe641d8835106e20f466f8e4d06d6042472388e11f1e4f4a8b4c36b05d245a27fdc2e91ff54f76352931a9a3b20e454b8eef1a3a51f2793c5751afd414641d8353042a07b4126905099f333e46f84cef8eda33ba6a2cd471a8a122c8034d4b9a9616747934cdf907a337c9ee8e4910754f7666f8835107a4f7441b84090e923fe468d962b09060b841b28fd722f6529411192052602393c89f8d6b1ed23f24a608f071b56546c7bb90091df15296540961b151220f49ee8cdf203a20d441b84090e923fe468d94a51582291c170917b1466436488f90df22063e9ca268fd716922d4ca0783a5248a26fca4695db29262d7c5ef941d24c651fc627962b1dde120c79b83650d721d6c9d68f8f1c8e393c08790c52bf238f4a048a9716e62dd48ef861724123e443c18e429df33be47ae4ff9874a21047fc812904ee09d46be92592441346e41a883d27ba337c41b91430e92102417083651fae346c111920526b244fc92c8df710721ae43fc8fe51b4637bc8248db92ad1346e66f883d106a0b848bd8409106e0d9468d8f8f0eb635ea68dd13f1072185c24186b908ca346caac93a31da242cc2528f64a91b3bbc80e8a81148e26a441a948d261e4332910d22105c23d5478f93c11f1e0d5c06c93fb20920c74af455f998422ed487d92ed17562ef4afc95f717424c24889962499bf4f7441e8cdf10820ba48ba827704ea49646cb8d131dde337c9a58837106a120c922884127ba0ba48ba827504ee496480e8bb502522f7c41e8a811352586c54490df22063e9c8758a470e9210246da8b5f189e4bc478f8a331692436487794732a6e3a847db8f6d2696337c42082e91c2a20d441b848316be20f49ee8d130eb64bc45a48a811352437c881961b1f4e40745448a4727a636d451990d928e654dc7db90eb21de3a84627917504ea09dc92c954f081249140948f57176a2f7c1d281590c2e58244df935722ee5484a4694691efe2d547ef8e8923193db654b8d1d28fa3a245a989bf219a3f7c8c68c3f18820c2c3cf879d1eda3ea49938fa49b2f20ec10a930a9a2720dc66f884127ba0ba48ba827504ee496470a83a51a2620f441c851d0c2e3b4c94b8d971aca20dc66f934b10820ba470a883916be14749ee83a51a26185c94b8d971502586c5448a95153e458c3ad8835090645d413a827724b22ed45ef883d21be440c7d393d3203e3e3c6da8e51189e53cc72f8d1d283a51345a48f09284a3a847db84131d122d4c7bf948e9acb20ec10a83531cbe54d46d24d6ba4b240847234cdf906a4d2c66f8d6b106e34b468dc74910721ae47f28da327593e967d28e211a3535ae66f88390a3a1fdc41a88370c2e35ac17786b922c63974a8c92971aca) (ReplayFast.packedGroup 6 0x497c99e4d699e2e206c47096111ad214f478988369ad3394c6b4811d255953fe0d9810322f6331c7c082eb1f2d3c2628e858b0c2e564c3ad8f09082653fa702c3911d265422b05cba1107e2d2441d8f2f1d0e2ef4984960b25c654945e48bcb2b82502437f8e049e27162c30b95930eb649dca7f4d459eaa35149564d698b1638bc41b95192b2611943ad92171ad253fa7edd62303393c5e9138836aadb30fc620879d061255b26e4cc21176a2e847ba92ed1e5e37247438bbd187e310498483390f3e4e74903910925c63c5aa11d0f1148e28cc80e949d28455846b088fdb264620e2b08c83d22d25842764d30921bb4bb486e560f977a4002b08c83b1fb620e408496111082583c76488369fb758444208fdb107e3c4c3ef8109213a4a5441e4f13907606bcb0888410b163f6c41f87df0212583c35687f71e26549c407881527be0bbc6e98837287220f475b924d1e3e459c110840106ae46f482292ad267a468c7178fcb27f540068749000a13b0bbca935023a652408c41b4ec9838206bc76493df26524aaa7edcfdb107950ee356943a9cef21043fa8e7722e23ada7edd60f1fb6427274bc8412556125c42086b92556124c9464fdb86d604248cb8e471a8b04c40999020a13b20f441c961110821fdc084836b1c8e08841139611108220e42c581092c1e06bc03a83a5237a068c99e8e2f05da03649fd814b0a3e42728dad4752c0630c479b91b4a567210435c92b31a8934ee7db95c323aa3dd4a3692ed1ace577c69d90dca9ff1fe42dd94feaa7754ec41f88350e861a8442087df1fb6113c74b94fb90821a8441a8743089e20dc2418f4b22d64794a7d92db2ba64a3428985090b4a203c40a945920c954ee41f86a1106a404c41b875b090654ec87f90ad06a60ba4a68952d2a6a3f0c99b5159835a040c8ac8fe6a54730fc6208f7f06724a8a800d4ab200151b69e892ed285e529486e503f90821654360903ea547404c10a88351bfe112474692a2a7e753e4adf8ece9b933cbca4b8dc89c9b4bdc726510ba4c64074ae74dc99d0e4f446a54ef185d24c2a8a7d2f31bdd3c5eaf98f171d014f268a493c89adb460c771520f85de0d226d4d2591f01400688090dda73a4a6c86e53afa75e4002798d3af2729506640d9418ac2f3dd45de91a125da4b8ca55960bac06582a8b5c8350e8645aa8dad1b521bb4bdc86e9616ac17426cb058f37186151d6a319109221a51d479854ed8fe2383ab05d1b52c15426ea319109221a3a04a3ad0db1e8e30848e5560ba21a4bdcb05511998424462767d1a11a9552867db94a11a9554ce984939d25ed438e8e990e29f53389c87151edab36438a8e9d1d32b3552b6ade92e1295a50929d7d5e11ace4eba72ccbb5288d56168d08e8720165612a23d4471d0e2ef472c503d8eb240f2900ca9710723bbc7424dd1a36237428b5c48b22d5420684088369d83135c7609200a5ff404c41a82b725fd421e8cf8dcb1be54bfe10992fea4e70b8c9394d899eea56fc80e95aaa1ff20dc26a90fe9e5f525cae852f39eee3b1aa7dc835090653ea87cd00b21f157266c39336a25717643cc90649e032d7c8ea55639e6e30c48e55213898e484a7e1cfc3115a390aa57d367295e4462909c4c31d8939367ea91cb1d02310c80a50ad906a18048565585974250ba8c2d1851be614442e44d4ba612386c88295f31a963a02af8d2f72be2561278bd44b27b3472c7a353e5a7ca20d29e8cbb527a14a86ade95369a974e7497b944aa78f35449e34ec188063b02a6ccd551ab653626a3c8411a8e352a812c36f038640928e9d0df23a6586a725d0f12b32392a7accc491eb13d1e6248f46a1bb311c86e55f1988e57c297bcc471e8d43ee6138c34a81f2d54a0755f3989e57ca886cc4f22193f566278fd4a97352e487d53d1a7a243ea7bacf7521f543dea5c90f6a76b4f4487b50f9a7a243e2869d0d3276950d6a1a93b4a7af4f5c97b5567a7ae2eaaa23d44717554d1e17783409c47388c41e530d8b0a4c32928d251268d336e66d9566a0a3414495051f18ffe47c284fd09f10814f769ee8840a9a31fd4a6853fda7fa21029abd357106d533ea678cdea803500441d5145a616043ca3d4d3ba6c24c228b5d16b1069390630087431c814fae086930a9c8320fc2278e4127d63a9a840c4151c614d1e9a390809f733d2c7dc4ec188263b028b5c3fd22d5405e2b98577202d39ee73d961aa7d32d7cae15013a02604a49f4522386aa0b849115013a7d2047466f9013106d4d869b091a0aba721047a58eb72ba54fa69f48cde9d83135c7608d3aa7d320f49f48841106a20ec3a4914527b218042048f171c9a20549098841106a20ec300874908123c5c7298da30d720b84ab18836a42720dc953c8350e9218042048f171c1a450c75b92a69c9b21047298e4d106d558e41a860110761d242048f172ac6484c8a193d31e020d5c89553d990764fa4420914527b2572440788151b3e20dc953c7f5106a4a9c9798f2f0c82516494555c99b3e412a8a2c835090620da9ecc2e122f535164208d452519404e42088390b16458a9f2c44f27c94bce41a87490c02102478b952aa75334a475251c1a3823aeaa92d2e32a4a410a9e3cd590b164f1a8f8c5850b9a14548f853e9907a20ec66f93e927524bcc45e901310363dbc13a827705d24f648a292592b91))) (q (q (ReplayFast.packedGroup 6 0x48dc13b92ab228642ac92c932924f619ec33e91311dfe4c4290cd219106d38d66bc913ba6524aac41b4eff81c23bfa7bbd301026a3ddc8bd8f1705d21ae489d8e5310764c0409a9509106e48dc13b92ab0eb6450c6cc925926224ca4249927b0cb63c7c89880e10e720d5c33e8efe9eef20dc90cd17b1ca61fd435c8f1710764aac3ad91431b324ca4249934324f637ec32d876b0c8248647bb845b097a130c855928b23ca38d433d867d0cea496483c91311e923742980d227106d45ee420917b026a4c0478b883b1ede1af4a668836a2f7489c41b530190823c5c41d8391260204d417490330d7a20dc3ad901f26523f6a980d227106d4aa699492a9106d3f6e42081af22ea04a47ed51b7907220dcaac8fe5242d529630b8836a30b356c6ab8d530c2e4612a4bd4971e5e4f44a5255f186ca33eaa77c40729dd3df639f8f7c9e2f3c5caf8883b2a5e20daaf8c83716be584441d883d2be2210409a82e9236e2d249808f1722f647845608a47146639f47c291ed1cf2566c8058d531aae3dfc8dc8c2117be2ed476a8f8f0cb61c9c75f809d137e5274a1a944d24c63edc8f5853d230654d472792ad19aa35d41a88369037e30c4ad592eb1db547ae7c7851310820ba428485710d423b8c8f58de90f4e397c73f8de50bfa04342aa8fed28f619ac82a4ebf9f1e584441d91e1108204d48b28ebf0a7a06bc7c04ebf8a26210409a82e9236e15c477191eb1bd244e469a8ebf069a0d440e192889dab5844af893011e2e20ec8bd91e10eb6210409a86a10e7e408c39b8ed50a7a06bc7c04ed58a2615c477191eb1bd21e9c6f285fd1a6a3fb471792130add3afe2b885090a2644ac8f58fc30f4e3afa726d42f26122ef49ce92e31c9945ee8bd81030bd63b5c8bc883ca2f753fc41e53019e2e57c441d93010bc622f440d85eb0bda3b5c41e884122f604d441b932190821a8439f93210eb63bdc2828ed51ac747444008d631d355296a5290dca6033c5caf8883b2b1a20dca97ce530d421cfca9793011ca61a8439f952f22e256d4a9553018b2a4c02ac6c841026a2b04b08901d201620ec39f8c2116922f7c523883d16be443c5198e7d1f0a563473c8bb524e62e7cac39611221620daac3d587289a498ca7c94b5176a402c5cf8b491082443c5198e7d2b1a39e4ac3944d24c653e43508bdf28064dc494d90d92b5552d64e0949d2b5652d494d8c312bbe3ac294dcb491f6e52648d0930918424bb48ea929b2969442ea1c86170eb61a843ff91d12a32460c93b5273976a2b04420910f146639f4ac68e792b3604d417491b720161a845ef95eb1c123d5c939827704ea0a141408801075e30c492c92ad1e3e43640df816302c205448f394352216573c41b92eb2b563edc3ad91d123aa37f476794170182429270cc7df089a362c70c551d984254748e58f471eb23a0480a94af18854276887909d22f54a6ea178c31177a3cdc94d53f3a4c64fcaaf8d227106d52d65a4883b2b7e475461092ed23424c246a5939d187e3104884879f067257cca5a8e8125d350bc974529ba5c64a6cb0195f09db7475476752e9a8962ef49748f469d9f4ed4ae58ece9e2f20f478b883f2bd62e845a49611148e3b6c41b96111e2e206ca7f8f551ca61fd46188b49158228cc73e8f852b1a39e46b4915b24ae51349318a97203a205440788e1174220fc610883b17be291c3ad929513564364ad58bb51b124bb45af960b021e043469d82e9026a3a4cb098df7013238d4a70952a9a772d248ea8ba12b7e53fc5199611148e2b0473e8f852b1a39e4931901d184220ec69d8c3f18820cdc3ce879f06725114a5a89bf219e50bcac294092085582e5da89ab186220fcb0582e9026a3c7c956834d038606fc0d78f81013a4b0441f807507224cf474981e72bae487ab05cb49174256fca7f8a332c22291c5608e7d1f0a563473c9263203a20fcaf58c211a7630fc62083370f3a0474a2289bf255a433c0e1960a9db72104704839105d204d488786bd04ea09dc76d8f5714664964618901d1cfa3c7c7c2834d1b9222f440985e50bd6206441b8841221e20ecb0891e105d214e409a91b7223a3c7c1a69151146639f47c2958d22b60d5c80e8801176a2d245ef8a470eb649dc66e930d152e495c8778e6b0eb620ec3a484092a86373c6e08de69cd726ac86c95cf24c653e480e8a3310820ba46108b49107626fc73595bf2342352c61f8c41290255b43cd845b23f23d6a986ced32619372642082e9026a46dc41f95eb072244748a88e7d2b1a456c76d8c311c1209d413b9259176a3d5c5d08c2117be2b049568e791c5e058c7cd8837137e2a5c92b875b293a5134ad592632b7e562c6e494f92342433c6a589ab090643fc8168f7eac27043492c90211bf6079cb09952aa0874c24821909a9f373e6cae08dbca58337c406c814d25813d5641b96111e2e206ca7f8e53107e2ed41708b49158228cc73e8f852b1a39e46b4915b24ae51349318a97203a205440788e12bd62e84610883b17be291c7aa810f021a38145af929513564364ad58d892b7e4bb40d7811d074a336c6ee89bf038606fcb0590cf13aa274c96a9453234a568c8c3937924b60d348f3813921763b7a6eed1430fea3e0c9948f971bf64dcca9594d708c237743bf8eba9eab3c5c40d8f551a8a0884441925ea52b4f4c7a58da2a4bf) (ReplayFast.packedGroup 6 0x186c3058eab0eb64f7440790d11c7e3fb49cc93c520ed44866e18ff5224636427ddcc41187e0cd47dd8353042a14f4a9a8e4705da0bac89083691f2e3fd48d78f80a87348d4b0893c7107a53fc5198e7d1f0a49b478b8fd71ca630c41a98c2116be08548078837107e1ab43ef82e91c1654b4a9a8fc3287243a46aa8f871efe476c5a58d9d176a39bc5ef8b9f1e2e49b497d90f329f24bb4882883f0fbe2b04b088a472c324df4a2693892b7e4754aee8e4ca1d320dc9e3883d1e2e3f5c10a8e0b06a60ba478f810d28725844a9695351f8604d4a7f8a331cfa3e146188c21201e49b497d8b5f21e640745cf883f15822f7c5238da51c5e185c54b961926fa51345da952f201653e45a596151b3a4bb47cb938903424754874955b285e4c244d58bbd273a4424a8e93632a09476e41f91430e7e476aa1cd26d107e1ab4a015235ac224f1c41e94ff146639f47c2926d1e2e3f5c7298c3106a6308480792fb16be43cc10a8837107e1ab43ef82ef1ac2483c9478fc3246a50e441b96111e2e0d4c41e82ef251e35847e1926d11c620fc356940327de355491a88372c223c5c1a9883d05de4a3c6b08fc3278e53fc6f98da523224f1c41e8e2f1e2e0d4c177821524da44a4086920f2c2a3e5c7c15439a872383c6aa8d59292220fc39f94131b4552467c38f7f16963674a484e0f958258445198e7d1f0a291c936883f106e3c5c41e8fd706a60bbc94794392c3251349be88e31c1e394c618900f25f643cc10a86ad17be3d446a8844d1b16386475b9253082a30fc62094811f8e478c3cd82531d564e147fa4f51906e584478b8353107a3f5c177928f1f8628cc73e8f851862403c93692fb21e608545608bdf148e37cc6d291e50c2e3b8cb0c937d0ee25134620919124a550e6a1c8f50a92349b441f87df173e2b045ef9611148e58649be944d271256fca484d9d86d20d8c6ce8ef2a4a72e7c41f8b4b2b223edc92994992712475487c942f21ba402c8cd51918ce24642b0ac353042a079483e823b1fe948d641b8f1706a620f410a8d61278e53fc519926d1ca630845af883f0d5a1f7c56092350ed61f04b0a5235a46a11346c58eb7243638943789250a46b584478b83531fae0bbc9478d611862403c93692fb21e620fc5ef92351aaa3dfc9c3859522e14e1e41f8fc31aaa3e1c3b58e7d1f0a40743ef8b9f148e54ac75b8b4b270e5864a2690d91f6e56aca4c9490a46b584478b835305de4a3c6b08fc324da394c3b592171be648d49b98e76a92357bcaee8ec8a78b09549e25573aae637ba83ed23703ca41f2aeec83f1ab635547c395dd173e5244a178f7d2bcd4f1e41b96111072185c41f943924da162c35687df1e2e0d4c41e82151fae1fdc28e93c7249e54d49479552aab720fc3ef87432ab6390405980b506ae417a7eac1ed047143ee88b95fbabf643ec8848f471faa3a0488c9014a4db3c5c9368837107a085491393eb90820ba49f5523f946648fa936cf1724da392441e526da4da45143088836a28b20fc805914524da20f45da8b9f1e2e403ca699611108204d417486a106a64a3c5af90f329f25364523910f146639f47c2959b24ae30c42fa8539203a30845ef8e43106e26fc24c9277280652749908f7f2b9e2d2ca5054d9ac2249b429c8841107e0ba478b8353251e536441b508d85a20d7c8465145a44e20da947d28f2271576635094029a5315d469452e1952e20e4a1192e09efb3df441f526d90820ba478b926d2bb220e441e821527d74fac8a255d9908249b4aec81351eae058c956810f021a55c2aecd227106d4d8e560883726c65762936d61124da20f478b9381146639f47c2937d26022d2c9208ac1148e566c92b944d24c6403c10a883f20162e7c5ef83531c9256446188b5f1f6e2ed4a4c94f9234230849848e1b1a964e7461f8c4122121e749744e41907e1a84720537d952e4df2779cef31e2a4ec494f9050a753185c95c93a8a35f093c8d7526dac22210441e8f17042a20fc1a98e0b2a6a3fdc41b94d98ffe1a8430b875b29b249b29bec9bf28454ba692995f327123a048ea92e8a60321041749301107a3c5c9c086730ce219bc3368f8f06a654d48c8937d291638249138836a917522c41f537d8a124df2704c84105d2382413a827724b24c2a980cf17107a0854980883f10820d4c17481f11f9a4c2c41f8841072207c417483530592043c0868e932b8e49bc8345301a60238d441e88371e2e085442082e9026a1a841a9873f2c2253fc1a495351fee3f0c811875b0e6e358c93b91911c5e37ac30584c51bc634d47668ec49c6b489c41b53018d421cfc85588369e2f3c5c980883f107638d4a158836a1d32e7cadf91d5173e20fc8d090e92c1a3e1a71ac83b260220fc71a952f106d38d6980883f0d423c5c41d8e3522224aa46bc51119c6a20ec78b9301107e1a848058ac10e7e2e7c5a48bdf2c22291c519901d222239f47c2959b23da39e4ac68f431c6956366188c212b1a354c6ab85130a1215c47bf912b106e26fc3ad90ab263a52745da901f0cb626aca1a84932306513477193f30f4e1ea4a164e35a44e20da8c8c4070aea4644a77517ba93a52b2980d301107645ec9bb8836a60320ec78b93011d2e20da980d17b1e2e20ec9808e35107a4c0409a921922f6394c41d8f770b2a368c78b9301072204d435c9509106e)) (q (ReplayFast.packedGroup 6 0x20d43008fc510821ae45da87f527da1564903857323423abc764518f906e21042c887f5106a206c8c7876b229945a68b490129cf726a441a92451cf6437c42091852b3a4cb49f48a9723722f7c35c8a331ca6433c94a940f16963084a4b4f47908220d480986b9241a0d4c7eb811d1e8e367c6188835106e120c3ad90ff10821ae48098215201e28cc3008e53203a4a545a58ec11efe30848ad8ba10fbe113c75290c122d64e5c6dd9572a2b726a441a8837248a26fc560952321be39ec8ad90d3289a562c87590ed265a2f7c9f4946d16be47526cfc3a5108220d480986b9241a0d4c06f8835106e120c3ad90ff10821fd480982151b3e3a3c8ac8e2f205a421c1884f47aa7645a48095563a5ee558c7a353d1a7a23a1c8a04d03a6ca3ce43829016a82350c4a0853b596be570aa08d5cb28224f5a915d0f724564ed291fca47247d55f640d957d1fa13fa67f48d031d2540f640c903ca2834bb49849105273a57cc97b944b1d013cbea188f2f282250ba948d33b252153d641d835d29e94f8e0d593e29e1320dc78491410ae21734936883d0142185c91391f1230a564c42081290b120ba48b2909f23ba3914a8c9182a96752cc4204f09a4da3c244209611106e489c8a082e91d16442c41f4f09a282584441b922724da20f435c82231e124504b0892270d7214f47894f099cbe3c228c2c7f90b1611948c251b3a3663c8a8a0d14120f6443c41e507ba0f620e48a5883f1f5a20ec8a082e923c220dc83986b10eb6584429c861124ee04d439f8d62a0e7452c41f907b10723eb441d961123c214e441b861124ee450417490731ef93eb68a5883f24da20f4111961120f614e441c9141026a54b4174930b0d42043c0868ea9106e3eb4a5bc61124ee3f0ca5b514ba4da452c9ff8838a297452c83d55578a721844aab5141908241ec8a08836a0f749b483d88411cea49b441c907b0142210409a9165107a043c0868ea9213f210480c8223026a028484f82e923f60e3468d9355109541ee936883d1072028441b907b107249b405092f3106e20f441c926d1ca64234b0c91431a92450c93682bd021a043c3ad87f51d2a584c6fb806d1d6e3af4087926d021a3a543fa86b901423aeca9493731bf63b1caf292589a93352441f561995825844523883924da02846bc8a331cfa407481c9619289a26fc9708b4b2b1620f48078e53106e55043ef939b173e52645da959d265a402c87b853d1fae30c41a98c210eb61fd435c904f05de1dac94795731f8647445af932f23aa1dc4a178c412c1d413e5609611148e20e493680a11af228cc73e901d20725864a2689bf25c22d2cac5883d201e394c41b95410fbe4e6c5cf9499176a5674996900b21ee413c29e8fd7186230843fa86b9207e339c394880f102a56a4a178bbd200252047e3927729b6182c91a52f3835e3e0283dc83b20f606bc7c0507b9ca6450c6a4883f0eb61fd435c810d021e49b40508e952c2637dc099907b25e654aa6a4cd492ae5584e087901b2c254236086810f057a088c050813505d240648468e0b1d5245941b182af23f63bf29cdd26d01420af4086810f0a7a0d4c3ad82230fea1ae40f893911d2a3fe49cd823d241e3f4c1a4903f19ce54a4958872920f6486c8a75541821a043c1a982bd0446028441f954127223fe48b2823d02664ac41a4554186a6043408782bd0446028441f95eb03e24e4474a8ff929ee093c11e82d510960d241cc9540abc726fc41b8a97107250bcaf195d0a4db49b48429141106d48d67f68db0a10b42149138836a10b20dc84292351e2e20f410a82e92616043c0868e931c160d4c09a926d0fea0b24b0a80992b8a4674a97911aac2b043c0868e9305d249b478b92592c265852842d08524da394c97d4e0d9f6e475484e504b8d723c4c784853d1cbd4bee93686b90fee162c41b86170eb611948c29519242e53c2842d235107a2b048428c2124da1ae478b8fd7186208541a981f11f9a58445238a331cfa407481c9619289a2a5c41c8e53201e4bec5ef8837137e4b84996904b1c1a3a5c94a952f228620544d58ba1176a2d7ca5493d5297249ec71f90dd288a4c246aa9360a88b2ed4a5c90dd213a4c24a1891a1219e2f245e5829d2889412e78b926d25f658445238a331cfa407481c9619289a26fc970932d106e1fd47eb8c31042a0d4c0f88fcd201e0b245ef8b4b27224e6cac5825520960bbc3b5928f16be475484e8c411f8e1dc43b7857529ae35b2825d611148e28cc73e901d20725864a2689bf25c2562c78b926d25f64cb441b8c3117be412c40788152b52427461f8c4129023f1c3cd8f269c7f30fc62094811f8e1e6c71f8575080e35fa93dc75b0d7219dc333867924f6124c39b4f279c7e3c9aad4c9bf25c22d7c8ea509d976a572cac293d11d9142160818f1706b6011491a82c924da20f410a8f1f210a427466395a905d639a411f8cf320b9427684e94ff107157de5cf883f222a57dc98492292682426a91acf17107a49b441f87df1fae48d4a1c93c70fea47029e3cac12c224f1c41e94ff146639f47c28a4724da20fc3ef8f171fae48d4a1c95272c3251349be8c3106a6308480792fb16be43cc10a88370d5a2f7c929926d107e54bc41b5253a4a630fc62083391f763aac6ff90511d1a4482755cc3f18821e6ca408353042a20fc3568f7f24ee) (ReplayFast.packedGroup 6 0x485293fc2231079336605e84dd20c1335e6688cd719b24d32673ccdf26920bbc174901b1082048440d87f50d72339c93f513586aa037c0dc8223021e44d401e809f106e045429c92150c224a42a27c83f1d26513aa76c7a929d94f2e41b907f255554067529500a15f07bc85d82949e6b1ae44204e73aa32485a942c53d0a720672841ca8121054ea635092971da6405c9d451f785d647daa12d42527124a14739507fa65212640ce4cf7a65217bc0ce51b390721ae423291b29a4338bc30792aca4934ca424c9248a0d741ac67492dd1a41343e687814f19ee41fc79a90aea57739c4a178b5f23a9420ea1793af1e5d466666f8f09025206bc0509199210620fc13883970572525403a8daf25764f2c67f913ca1070ba4841902d02523c8441b94d10eb64742893d1271bdd40b641b875b05d2337c0948f21281a0e4c41e8223205a028441b8e7519be53446ad8d57281a0ba441e8223205a20dca81853926464cec20a905b19be3c240948f21035e028441b8ff72a5a1ea43d3913919ea477441d94872386411c98283af29ba37ecb1091931cca47f4a7256219ee64d4437586ef08c25884a7454dd9f8201aca6e94ba9ceb39d485f8ecb021a043c29e8ea91fe24c8ca438d37082a346c6968cdf025247ec8bd4d2d90723f946968d16a7c33adc3bc93e0a64715c474e508399be420c99188392b4242fa841ccdf210620dc93b902d99be02847888836a333466466f80a1106e3c4481684811cea42fc29e9276a333337c050883723323c4484191ad04e209ec13f827d107e496473a8481107a088ca688e5f1f8645dc9f751ad907a337c09482e9281a088c8d68839203247ec9d182e919be3c2409491ad107247ec80c91c3076252cc05086b90446200441b91991e2250341c9848129e220dc24091ad107245bc66f8f0902520ba48e183b1072649948fd9575203252cc05086b9044620048cc8f11281a06bc85e82d328ce47d46a0816f1fc6527ca4a806b20a220fc92c903d2af945be1748cdf025247ec80c8223281a0284730916f27c64d52a78c2af056a527c8bb8d4123e94e8e68d917aa3eb212c8f383632272483c72e905aa35b088c8d6810323e946b666f9199044620dc23291ad05d252cc05086b90252470c40090831e22120c3ad93a329e212a4ad892b8a35b12ac9d1519985d2466441e4f119c5e184476552c5a3ca37cc28992c4aa2b38bc2f28ecaa10714f429c8e749b2320fca3591ef0de2364484183a92a294036ade900cab2b341c06e9594a07b37ec391871b0e561ca441b87f52806555c6ad865d207a14e4794904720b63c443d38fed260e46b46d1517b82520284765916526ab4d546de4d319a1e34c469b884aa5873bbc5408ac1289a26fc96195c2a1e74ca424c81a09e0339c478050999e1206bc03a80dd074a558409f812b023a4262961ce4b258542660c09098a48320ec5a5900f248243ca943d1bd250e37b2738ce71148e40748bd50e7a2063e9c80e9038a45f04749175285a50a439a913c125277d4036540901d2a6d4a865409599220643c47d38a4714664074a4e92a0a2bf035c8af80bc9d0b3a14875900d1502440a685c83d2b7e08545a4543d872650f2683cd071a154f2e41f82b92311337e8b48cde9a4746fc69193caaa7701d40dd83a3028945a641e883522d2120c41b5169a2d2404ca9d9169106a489c30093e5218645b48b39013042a588ca73900925cd54ee7fd953aa44f45a441f839722ce404c10a88370eb6489c9f58e6705d20d4c77886b9027a043c94e8fe92b714f46a4c942f27a1459e8b3910f22d1588e80982e91de2588ca595167a2ce45a441a8601202608547fd82e906a63bc472494d12a7638549c99535251e043c086944103e2372c8cf8fc52ae237cc3da87c51ca611247de8d9328ee425a8b3d1692026085417787c122ce54ec8ba827704ea49649855477906a51dc393871d0c8237449405169a0260d4c4208215106a1ae48b4920d2a760e9441b89bf248a3d2c241875b251a45a441b9227023a54ec8098fd71b3e210440a8835106e120c35c875b21fe3d2c809920d1fae0d4c3fa82150c024a9c760918f1ac245548c18e5d0c82400c6f9518f906a20dc241918f10821ae48b4875b21fe404c90682150c020d4c40a8fd7254e3b047bf8a4729d640744d4961b248a26fc8e98a3321a6489c82595cf1582548ca9d8c310fea53ec8c7884122d2394c41b9227148e404c1a9883505de1dac9478fb91f861ca47a354fb9cba37cca7d93ed17424bfc73d528d99ce4a3494e82ef0eda37d47f7950f01b2349c8b5853b19fa3a548c788410d7245a4a9d901306a6339c1778fef01c220d482086011f8a2f7c4d48a4723a628cc86c961b203a50d48718ac1289a43b461096310eda3f5c618900f2a464cb4867918f10821ae48b48a4723a654ec8098ce705de410451990d92c364074a1a90e315825134876932d17be20d43008c212c623f5c618900f25664a8a867c839152e433c7a78595200e4a8a7a7d18f10821ae48b48a4723a654ec8098ce705de410451990d92c364074a1a90e315825134876932d06a63fbc0708c21106a48341d28f4f0fea4c5481b8ba10fba3aba951cb5f16964a8c7064eaf906a180442091691f8a58c4a9d90131fae30c45da900f281e52647ba8eaf08122d2c95194969d5f)))) (q (q (q (ReplayFast.packedGroup 6 0x36daabcd07f199a496491b82e9107606bc8cc8d85025255e41cb9495070a05447c15579a0de41fc29e810302123c4493b8ccd24b248dc1748b49233236145408a471f52389c80e8a331cfa40e47d390ef107606bc5ef8eef025230c441f8b9f0d4a55d41c993832af247bc5da950126ee20f4805857115823b2c1108b5f19c63914a2689bf02c6054489f937b29f252747388f01152e517c7158e11234a4ed4a1794091356308487091a1177a57f49db92ed294e57ea666c2e9169246646c28a8120fe04245238fa91c4e40740818a331cfa40e47d390ef107641bc0d78bdf025230c4666809900d62ed49bb8ac11d6e51344df9263293a39c49e58129072e09dca65816107094f2e41f8b9f201656fcaba839327064044a7c8b5f234247bc0a98f012612517ca178e1b281243ee5de91132bfa43ea7c1d3771f0541fe41d9199035e04a483f8d850d724ddc9e592ad033a1ed43e087c5107a027404c8f95202606bc8cc8d85025237e406c933920e220fc0a68ef7218e0522809cded204233ec6fd92372286404c0708ec31bde1184817957902a24042809d237107a46643fa86b9035e36140949339107e404c7109293263e448c77b91931c71404e1c98140a18f1184817506fa332048c837883f218e09dc91b901324b220dc92f8e6199ca4ddc7308ef11075404e837883f218e09dc41e92372026085417a83651f8136167849168a7b71fd43d493daa44720ec15e9050a0df41bc41e51b39a023ada837c36520de3e3c8d982f520de46646e98cdf1e1206bc7c7922307260d9409486a50e7e196c32e913f1c9e361441b93770eb646dc1d89579246e3e5c6d48df700d652246f3901101c205dca7791f30a3215c47e1877320c946cea62883aa36f20dc3ad8839236e1fe478e8617082646ca837c83720de392441e4ed99fd64142837c75b233241bc0d7812905ea1a9441d873f28763b6439b87c50f7a4ca467b90b72a2a14f4086810f107a37548cc883b287604a483781af0eb61a9439f873719ee3c24086853d0f8a4b2441e90210726522407094071d3e485a6eac3651baa470c1d888391fca46ccab48d71242d470e1c98129233241bc352883b0e7e1cdca1d87bd0f8a1ed49648f09035e470c91b8e931f82522407091cd10761cfc8d494ef1be64be490b8641212141be8608834aa031d6c8f94d29906e340409481af250a38bc6948fc30eb620fc35691f2a57334a495c95009a0320f41a9809d01323e540c68f1ea72720fc164821505d20d4c0f893931f9a34048374ef1907a08540c78ef09d6f0684956810d1f2d53f641c88371b4e53f281dd19920763adc41c88410b3a39cc41b4eb7906e1264994903b025606bc0d09333021a043c8b284831d6e2d7c8bc8a33207604ac41b8499232e291c24189ab21b239f47c2901d15823c2454094ad2b360af45a491d505464ca40d781a122ca4664999810f021a42bc5cf8841092e360c5da90b51bf637bc78e8da12bc62ef26d0d59b057a20ec15a82a3265240ec0958837090612640d781a122ca4664999810f021a42bca06883d0446070c717919722f24a1442089bf1e1226ac56084971b061c9439687170b3a368454b8e631c4240440ba814f26ea479c977836320360d2285ac1af0342070c78491971b5201ac85a8d0f20213ade857883eab37402c81d812b106e12648cb91791e1226fc9508a331cfa3e14523959b15822a04a0e84831356436480e94ad265a4ca40d781a122ca4664999810f021a42bc5cf8b5f2b8657bcaba940d184220f411181c31c5e4a1442084971b061c94395872d0e2e2ed475b8e2100d636a480d8dfb1bde3c746d08a9728be3cbc5de8e63107641441a981e501ba53dc69993349d6f3c24aba81c31c5e210454081af203a04ac67493a52022505c70181531f3a3adca0192771b4a517ca038f2f1bde583c6cd8d1e9cc7402c78492a116be28cc52390d91cfa3e1480e8a81295a2e7cae18bb5234252acacd941d265a57bc61091011dde398c5da8841148e407451994ed28064f9c9fe8da50fb646d43d3938f1c4657f268fcd1f258942bea0681c3035e3c2415c80751d2a0e94aa59011215e0cc40f7814f069a4e9c977901aa7cf210475b931a9b5306bc6d44fed892620da81dd03b23321fd44205275890620da88ad11524e940ee3968725233240ec420876d0ed6485c41b55ada3aa420ab07cbb52016583a80bc6ed202e56b47f655fd907e2e7c80595fca2f345e48cc884119be4d2441c810301424f9c8b18836a2f3337c8bc8f09037220ec1ad927f057a0114826883d274240148cc8841226a5004901812b0b3620e49d28ce71bb201ac8a993c91bd9480e06f81b91036040c9019231237a34228bcccdf2332210493f9179232a4b7c0818355268d45e68cc8841106e45e441f846119de537a8bcd199108245e42d092910e323eac773529199be466442091790b2206e42cd88390b46168409588370c22126493f9291107e4b1c7d0817101b601ac7a983a92476337c388873f24ce40aca008307267645249de92151bd948ee91d912329be4572963d291107e337c8cc884122f216440dc859b1072168c2d0812b107a20dc30884990eb6537c7d5903110763ca41ad82bd008a37ec7c58071258e030c8af5291a2f2337c8cc9195108145e6081883d1dae45e290ac105013e) (ReplayFast.packedGroup 6 0x4bb488290db25ee4e7498491a12b7e347441b81590a3a546496c539399be361403a93d720220e4c9c9883c9e33337c41d83531e32551a9ebc1af19bd4ebe54095cb275e4f5a9a8c7830f024d42a0ad2772829564641d83532b21490e08e9242ac073084b0196052ac6436aad6ca81295a56b2a7ec6a10ffe53f294bc7ff252d335e0918cd6a90b402ca4255efab7e57ba7e1cbb521ed50865ba86651b2153d603a81f11f9a4e927fad5911c2e3fd4a7a950b049e508297ed2fd24ee3f0c8f94d9196ea198c6c84d079a0e52faa31d00b2bdd35ce5cf8d72a4534754a178bbd25c648a4a31910918424f6486d55cd977a5492a5cd5cb2b0943de87b94b9201657327bacba1176a3dd2ad7c839152e56baa36c1af244d54ee3ad88369b4b57646d255b3824656ca775ceeb2a763f8a68eca331cfa3e1480e8a4721b256f468e4f199e323a4aa99d2ed220a54cc86d53d1a9324f44a365147a28e424a6a1cd431a7a34fa6d7cdaf21322102b0fc11d1e12587a6d7c1af1e1236ba86dd0db2be64432840d08127e5352e8408d4a9fb742047ed4d999b32210289dc0a122762102915d22b1079408e0509022a87750ec42052279e12489aa05c1232102502a97acf0925e940ce0949081206542e678490b8a823504441e4f2f9e5e20f2abacf092ae94ce678493389d0b3a149004e819e122a0486f9102a01b2a048064e299f4e50747144e71946639c286dd0db1d0145a692c93329e133c248b450dba1b64204a255501aa0221028f9d1f31081397e3fc8840a7a342049e85419a8322102af9d0812be54c169828840ab3f567c4204f43a1023d0a9d9d3b310813ffe7ff8840a44b48944205377a6ee2102776d0811dd945ce8409172a1ab43544204fd19fa22102955d2ab1081497692e8840a4471fd44204f6b9ed6210278ecf1d1081428e84090a29f9f1f6442055838f6621029f0c59d10814af635688409c0320544204fb1901e21026b9d42f284d54063528837107a540ca0185390c2254043fa84151ae6555aa80d3052102540424885ef0bd23ec2a80c6a50c2214e4a8192772a021d6ca8185391f86380466f8f092aea1a943fa811d257a4f84ac18fcf2446397c0818db10d4a1fd484085391f864f847bc87db0fb218442b88e9d0f4e144c9ed90170dd61b242f994e90a0636b484a84bf2686449a6d8cdb1260e3ca4b134ea59bfa3a92a13cbb52016509aa5ecd05297942068408109025220dc83f88390ff2119435c875b26de1f1466f8d2124924ad29b7d199210204a441b8cdf05d2374c92490d4a103466483f88390ff21ae4840936f265244ec41b95590f8a52943ad91ab082636529b7ccdf20fe20e49b791330a3a3b42899d13319be3b2c1c99199035e04a484282e9299e0d341a88da3246e0e14a4a8da31bf64664840907f0e7e3f9441b5495872620fc03a949503ce41b46988d2f23113f9635c8fe5255d368e899812919be06bc0ce9199210a0e4c92c806b1a0a368c41b54cfa266337c8cc908502520e4c17494cf106e368e899812919be06bc0ce810d021e41fc41c936f2102466435c8393210a11947f291430eb6368c6f793d31bf64964035906b0f8a3c92835cda32a0e1ce441f8dc31d2641aa840d13319be41fc41c9199107642043e290b11d9604a40d7936f210a0ba41c995950d7220dc232875b2062120c7f5883d19be44cc1c99199210a04a4174883b2b2a0d4c10a905105923a446945031907640c439a8fff107a12b476c50b186a64ca404e8099106e556485884151e3a37ec6eb5081906e41fc8b15133a0fe20e43fc859b0d7253f641b849929f941ae8359132a42f20e441b86170eb61194a8c921721023ae28a3cd0520d53f3e35c881b26ee1d6c0d7883b0e6a3ffc7e79050a0df500c9b3507f906e337c174907f035e41bc8a394cb107e3c443fa86a528063a6429c95572a5a3f0a788cf11042a20f2788c6a51e2206bc094819d0a7a49dca80952d1f85532e83f86b90eb6532c664944ea99706bc09491991b0a525483794cb2332332c0868e60a997532c662810f1cc1532e1cb81291bda3a4ca658157070939867308da8a0df41fc0d78d85013a0264837839700ea1ae43ad944f250d41be6728ac12332361454089bf2b32440c094919721e23e9ca26941d148e41fc9948bdf203a41bc618883f173e46cc6808dfb04324ab47f38bb50a7a28cc3ad900b1ce2527499694f9107a2d7cae191a12612386c72e94d71bde3bdc8408b4b152e517c8ea908328ba43ea8d9c1af025246caa27c2c900ea0e5c6679237289e086489b81e30c860a543798fbea9af1fd4a6b864320f939763fa86a5280614643b68e5d23ca54b4771507fa0de20ec5a4907f0a7a042408182e9199a4964abc8199158240e4abc907f199a496491b8dfb05d220ec8cc91431b0a4ce407087f5107a44ec11087c503ce3b0c8c99628a07320fc5cf883d044246646c28a81148e3ea4713901d146639f481c8fa721de26fc95092631ce256fcac58b5f23aa43e441e86a5293a4ca45ef8c31176a500c3fa875b2276402c3e087c52342397498491e51c3653b4070923328d650bc5de92e32bf6445c889940928be564ca5293571b5a3652a76c7c50eb61fd435292371bf6450ca7681af1b0a04a4761936507264e0c9bd8def269a51bc9838dfd2b92376c3778fc30f4e)) (q (ReplayFast.packedGroup 6 0x4b8e971933f17924f3c5e5527da4fa337aa80d501106e337c9bf81af09323c24896883f074a01d49bb93b30eb620ec7c78fff06a607c470b939124963494a5e812b1dae06541a0512d99be20fc15c912d19be06bc41f82b9074a01d40f881ef1076562c67c512da49644b49828cdf05560ab40d78f09057250341d28075028a4efc68292dd1d2a043c723883d20a20da41b1941919f2422c68890ba99f33c24a0c8ce921164c146828cf8a60b0474982558b8142337aa0cc75b1e6a450c9bf935b0cb65062934c0d905da49a297ed5cb21f1437e86f92fc9d6b437c75a5501a1be5402b0bd0df2c2d485e86f9217108147ce86f91f2a277437c89d52b9a1be4ae4420560fa1be583a72fd0df1cbd57de86f95f6a13b437c84e4e0da1be383286ed0df21b9400686f9000a36b437c8da5475a1be51d2a0cd0df283150ee86f943a9b33437c6cc5305a1be4c129eed0df27b9567e86f959e9a8f437c6a353b3a1be4eca7ffd0df1ffd4c6e86f931aa44b437c9125443a1be510a9bbd0df26ed435686f90d49fa3437c7e852aba1be4aaa92ed0df24b9488e86f92229ed7437c7b54f1da1be3c72aaad0df2aa93f3e86f8fce9e6b437c79a5583a1be560a9f0d0df27c14af686f92bc9c03437c7004fb1a1be3ec27bad0df11c221029bfd0df26fd52b68ea8fb7176a52b47ba5263a4c6562c7e155bf907e2e7cadf94849ae735cc41f4f75976a4daa87cd0f91ee94b3e3a2873f20a14daeac2936b23414b4603a92d1259e57846b38eeaab9b559cae6549b90762d2ca4d54ad950252b48ea94111e6252e286fc83d21be0ba41a98215069220f41b28c312332361454090df107a53147fd8a471c4e0d4c17482152a6a54b4a688ac116be4bd441f86a120162ed45cf8c2117be443c5198e7d1f0a3e9c714944d29f24f5c6a5851d25ea20fc61f93f11b4a20da6a5cd4b2342570c73889c11da636929ebcb9f107e4f5c8cc8d850726337c6108bdf10722a5c66b92c3106e5214aec93671a95369630b8da4a98b20f486f8215298a20f41b483631fee337c8cc8d8527ae0e4cabd883919ae3bbc54092f5107e540c5238e272b122a5ca1e8c311f52407486f83531ec60ba45af86a120162ed45cf8c2117be534478f940b296e506c8a889c121ce28cc9509423247e1cfc8768ea128fa53e4ae192ed290a4c24b01939d284e581479790db27564bdc4d593672a7617e424684090896361c25d557ba5ea20fc41e950321be08543ff88372af652da873d1991b0a2a0497a883f107a540c4e090f12302291c86f8cdf2b32439c8058bb5173e2d7c92094f9169650f4618900f17be530c7db9499290a4c24914947d221e48faa1ec83d1fae437aa0dccdf1b0a506ca1e9148a1bf4bd441f93d70726337c41d873f21be04a417490330d7a42a46da8a331cfa291c7c290df25ea20fc8cc8bdf184250945cf8b4920162b046c28a811b6a28cc73e91031f4e51348518a951d0a39e493195ef25da56fca4293092c06509c80e883d16be56b44df949ca15342a46e99022a147437c09482e9233236141c990a310024bd441f900b1b6a2ed4560942516922e7c9eb8cdf18422a045ef8cd7232e1a847a18837137e291c878875b254230c4713941d239a4d9c84050dfa1be46646c28a81220643aca128b4910764bd45cf883f27ae337c6108bdf201620f45af950323aa291cb0d901d1f4e43bc86c95bd2a6e498cadf95ef290a4bb49849603284e50bc6b395b325ea2e7ca128b49233220fc5af91d517be20f4a818c2121be3614540910321d6586c7d390ef203a291c86c95bd2a6e498c80595ef25da56fca4293092c06509ca178d6705d24f5c1c98cdf01be348c8df81291a0d56ceaf095b31a2a20da86cd0d91b6a28caa12c83b106e50944d58e131b6a466417492f5107e544c2fc840907264304a8f8f8f0252428c40085390d42555cad894b69c27466441b942513564bd441f8d8515022b0417490c11b6a374c4df8e70a84b20dc41d92f5107e46646c2839319be2a04a128db51466384c350883d2a06347429c8eed252e538ca1586eb268a038440985e31a05384e7098d850246337c5408ac1203a52b486c9197148d50966da883710764bd441f8d15152a36145408a331c26460466f8ac1137e509268ad19905d220e41c981292066345435e875b08ca50acab786e32a3e204c40c85e30bda17ac7c793a91b4e39fc78254b78d4214e4a5b52f5907a337c03a839325ea04a47ed82e921464f5c672946d22e6043c0d3815110723c64819828304ee4ce4810930b1076476478594a30bc253f27edccdf00ea51b41c982e920663f6c13a8f969e33337c03a82e91e323f6c094946d013a45ca78cc2e9072640cc09491990d7a337c6c2807527ae4efc78c94cd05d2337c6c2807527ae4efc8b9810f1bea4e4c5a48393214634148e28141202209dc9b288c70bbe20f46c08cfb2be23fdc7219206a99b533441b536585d2337c6c2807527ae0e4c0949011028247149df8d0501c23c649c98b4926ca0e4c174903327ae337c6c2807502524efc13b827529920ba46c0883ca6cb14e49b28571201a09dc7498df5021e481c85195f1107940361c982e9206557c64008bb5146639f48cc8d851502440c8758f851f4e43bc80e8a4705d22e846108bdf1e3e57c41858c31187e4364806926329f2) (ReplayFast.packedGroup 6 0x20dc99480a121a933460a981a0a6f73cd49bd8cd1107a0d941b588371fee397c97e851d1a8e387c6df537b99be458ca80937b137e20f45af8cd106d6291c87883651862475c54b8f0915022b04acc91031f4e2e7c961883f1c52518ca3a883b16924a1489d8cdea50b23547179575106e3fdc777811d035e4a1485b8a33247e52749ca95ad17be1c6c86f55ad99be458c7848ac1173e4074ad6811d035e57dc6c89408a8eb337c1a991d7107a4c5c8b18cdf2a024dec41f8f09150226fcacc91031582334441e836b21e238a45cf8fa716be291c54b92c328c656bc8eb8e2f06ca20dc7fb8eef023a06bc85b9285247e4e5479794750e36437a98bc09d262d51d65ef8c311d0e4c2470d942728e94c5e66f8099031a4c5a8ebd16319be334441e836b2a0220dc9bd883f1fee04740d790f3034202848eb92391c3e435c41d51d799a220f41b288371fee475c72f92fd0a3a351c6df51d7a2c6337ca808cd1023a06bc0d08f09150226fcacc9103158220f41b590f11c523e9c1b28c31148e2d7c9bd8b9f107e2a5cad792c328c644ec8eb4dbf9c4236fc9128deea1af458c66f95011e122a044df95992206334441e836b21e23e9c5af8a4726f62e7c54b92c3158256bc80e811d035e068486b916319be4dec41f9501107a04740d781a1014220dc879957502e24b3c3ad8734a1af404405689d3015e26ac86b945f1e5e3a1c41f8e2928c602845ef93091c360d946188eef23ae51d4336933f2526388c1d490b91465475e8b18cdf023a06bc0d080a117be2d7c41e8b9f10762d2c8eb900f23aa3a1c9848e1b1ae651d29bdd37b152e458c66f95011e122a044df9599220657d40d7811d2aa201d46688f8f1dde2b0498c944d21da20f45af8ea106d60d941b183691f022d249c4918117be02849998ccb021e3a541d295eb1a863f8a9bdccdf106e01d4668883d25fb337c8b18e5f1fee3c2408e81af06d60d9428e8d471c3e36fc6f78f1d08be35bc0bb9010a713337c8b181af1e12047403a95e11ace4e928c0d16319be54045608f091dde2a044df90f123024e248ea959922064c64a2694a9035e047403a95cb25fa4eec91f93952812559c74393091c364dec5da95cc9f035404668835322c63e3c41e8b5f1e122a044df9599220657d47779319158251348768ea11f02337c41e80751f1e49a47cb81e31f9a44ec6694f81a2c6337c1b190a717be403c5608f091dde2a044df959922064c64a26836b21e246049c494a906ca30c408e81af1f0235e419e833b247e4e54a188c21074a53d4a329532a14f337c8b181af1e120474aa880a12666429c0d0810f1b7a0b4c6658ff8a4fb337c03a927d2b2137361a98dcc99a3458c66f95011f1e2ed46688b49107644ec6d7900b2aea2d7c5608f091502047474089bf035e48bc5238e4b1f4e51347db8e29034238bc32d865d107a587c5cf942129f252648d0934923a9468666f91632a0255d441b875b28064d9c8d0561fa2c6337c61095012aea26fc41b81c3148e2ed45af883d1e122a0408e81af203a2b0403a83a52aa24eecb0f9011146639c487b8153029e52748ea8a97275e517cac294092202511cab39603177a500ca92936717be583c7e48c31240a45a26d7ccdf22c62d7c5608f091502047474089bf035e48bc5238e4b1f4e51347db8e29106e06840e18e2f107a407441f8ba100ea0e94aa895eb1b5e4eecb0f9011146639c487b949902a6053ca4e91d5152e517cad6958528122ef48898e591c36580ca928f7117be3e6c8c58fc919da346a968ccdf22c606bc784811d2aa2070c0df92d107464baa9a4ccdf22c626fc0d78f09227648bc5238e4b106e2a0456095af1ce2351c9a48d98a343458c66f8c2120162ed48d09101173e26fc41b8a471e122a0408e901d158250bcb078bbd186252ac17091b5069235ccafe835517be50245199333293a14f4a2f90df0ef6510a668ccdf22c62ed45af883d2a023c24540811d035e2b0441b89bf0eb656648818cd1057a0b4416282c91ffe2f7c41f8b9f26523fb4879900b245e06fc0e190f11c523e9ca7c944d1f124684a4d95c32a0e351cad74f899fae3e22668ccdf22c620f47c78f09023a06bc66893e100e201ac1a98349241e406c98d803f0752531ca858e8d1fa93e269848c311f12308486e53e1a2c6337c66893e12a023c2454089bf2b32440c41b875b107a403c5af8f8f1dde04740d78ac119a6197432d86730ce244ec91781a121e238bc7148fa7289a3084aba8353274a4044a0b81ed0692380c126815305da08e454b95af008a00fca54923f20364e546fb94311bde460c84e8d39282a565c5ef4cd3907a564666f9163023a06bc78495912749334666f883d1f1e37f46688cd30082094c7c590611fae20f2830d06119be334c668806b06a641441a4913b19d94186828916319be3ad4a8088370eb63e3c08e81af0cba44ec8308cd9034249d4acf926b24f238b499984611cca14f4aaa8f73251636cc77a4ced99da406a7c5ccdf0082334c668867106ae3e2a9f0c83d1fae30c28b1c83922c64f8479a9216a2c7458c41b4df199be06bc03a92271d29496692c8df0ac2f4c2470d8bbd1842580cb0b92d725c5333e5ef8c3121b94dee61894749bdb406c6f6902126f5563e170958e9997337c6658ccf024a45a2a99cc4129732ed47e194b92a65))) (q (q (ReplayFast.packedGroup 6 0x684b0f8b9ea62f458c66f883d2a0204740d7819d262e068a8fbd16319be20f4a80811d020647dc6638e68ab1f563c41e53b9a2c6337ca0e8f09035e047441f95611f6230848b18cdf107e2ed45a48b5f2a023c244df81af24862a045608075023a4eec7389575277247bcb158c31148e389c7258fa7289a38a47068bdf014236ba7d8ccdf22c63ad4a8092ab106e1d6caba81af24863ec47008f75187e3104a409367060a116c8d8953522723dec3ba8f3b1e65507666f91632a0255d45608f09150206bc9218a471c4e26fc7258fa7289a2d7c5a48fb71c5220f4a0e811d069a0d441aa8e7123aa393c6188c2124c6458c66f8e4f1862540478492ab137e06bc9218a8115820d547389575148e389c7258fa7289a2d7c5a48fb71c523dd408e8c2127aa55849dc830b23de587c61f81a1225e38329eaccdf22c6393c6188b4916be540478492ab137e06bc9218a8115820d5473891d52aea291c7138e4b1f4e51347db8e29107a20dc7ba8b9f27aa518c9e8916319be20ec39f95751e1206bc955883d1eea0474af08d672bbe51ac9d2950b1aae38841d48ea6a7a350bc8375263907e2e84ab093b927aa0c2c8f78bb524c630fca1793d1177a2f7c80080a11f360682837d06f2c1d393e8b18cdf16920d5444c9575107a20dc1b28e4f26d622b4209962b2b7e337c8b18c2125563cdca808f09137e06bc9218a8115820d547389575148e389c7258fa7289a2d7c7db8e29106e3dd408e80752ac24ee480880e123de587c3ad81a10142488c5ef91d1239a383486f8d5b1a3d56fe41e92ab107620dc7ba95bf280651aaadfccdf22c654047848a81035e490c5238e27137e392c5608e291ce22d7c41e8fa7289a2d247db8b9f27aa518c61095bf2202402c41b875b176a4754519949d203a50bc5de94ab21be580c9a895fd08ca3f729b5d16319be20ec41e8b4916be540478489bf035e490c5408ac106aa39c48ea8a4714665274aba8e271c963e9ca268fb71c52507441b811d203a4dac8b18cdf107630845a48b5f2a023c244df81af24862a0456083551ce247545238a33293a389c7258fa7289a3edc7148837023a407499f8e2f0c2e068454b945f01424ebc5ef92bd21f24bb4a0495671d0e4c24a139602a67f337c8b1883b107a4aac1b288991c9e0d541ab950115823c2454081af2486291c71389bf1c963e9ca268b5f16923edc71488371eea047499f956101c2587ca77875b21e6409c91193232b914cfe8b18cdf10761cfc41e92ab06ca308444c8e4f16922d7ca808f09137e06bc9218a8115820d5473891d5148e28cca4e8e271c963e9ca268fb71c5220dc7ba811d173e4f54a31933f19be458ca808f09137e06bc9218a8115820d547388b5f107a291c7138e4b1f4e51345a48fb7173e4f548ea8a33293a55d408e901d02e247bca178e8724ee4c2488a8bdf28120284668945ea4ef337c8b195011e122a040d79243148e389c4df8e4b158238a45cf83551ce22d7c41e8fa7289a2d247db93d528c64754aba817123de50bc74383651842440444c8e4f06a20d3441b9603264649dc9ba9163107a40945ef9426a6eb4dd48fe8e071f2607ec66f91632a024aac0d79243107a55d40b8883b0e7e22641b28e4f106e3ec47008f75023a3adc0a681511f3237f49918e9d1d4a3ce47bd8fcf1e354cfe8088e21257a50bc743933f19be458c955883d06ca393ca8088371eea06bc9218e8726122f7c991927723e54cfe8809603264649dc99f91f317bd4cfe5cf8b49107654047848a8125562b045af88371eea407499f94090eb63ad4753917d08b6517c81495831add4dae41f8ba127724f548f78bb524c650bc3ad936b1b5e4ca40508e3117be517cb0b562ba2c6337c41d883d2a0258ac5a48b5f1e1226fc0d7924315022b0473891d5148e28cca4e8837228655d47138e4b1f4e51347db8e29283a047480e883f174201d49dc93d5202247bc5da926302ee50bc9b58daf01423e5c5ef8dfb2c2e517c78e9592a57b337c8b1883d255655d441b8f75280651aa8f9c71f23e53e4e95588371eea3e4c8f952ab99be458c955883f257a4deca808f09023a06bc92e80a1207606848b281c32aaa1cec7e88dc31076086c1a9940d1f3a4044035916903ca3fd441e55558eb620da92ec8370eb64aac41f883726f64af4397849724ba555466f9163255620fc41b937b28763c2441e92bd2156370c08e93dd075255d4a639050a55720f466f916325560ae4a8090d5107644ec79a8f0900ea4dec08e81af074a489c80888370eb64d6caa581a12666053c0878fc91d2a37b2955d0d510763cd49bd88370eb64aac9e9943b24ba337c79a90d5107644ec9bd8837243a337c8b19501023a06bc0d08e2f106e3c249178f3500ea0e94aa58e331c063dac9098f7b2306353474e50d599be458c79a8bb52a023c247778a8121aa2a5c872807526f604740d7901d15820b248078e5f22763a04ac4944d21da332c5ef922f106e291cb0d93d3287656bc6748d2b17424cb45199565281e3f0ca4c8c212aea4ee47eb941723164b4c6674ccb9cbe337c8b182132a0244ec1648f351e1201d49bd811d035e4ccc665903b214e20dc087875b1fa20d8c1a78e9526b60d248a382ef07524c6a72fc21524f9435666f91631e1201d408e81af2022054c8b18cdf2a0206bc9bd811d0342) (ReplayFast.packedGroup 4 0x30c4aba8c21106e3dd4837556199be458ca80941d06a64c5c087810d16be2b047848a81035e490c5238e27137e392c7d3944d107a08548fb8e71295228cca4e8fd7186230848078e29023a407403a956129ea40447d8943119be458ca0e883d1d6a3c2408e81af00ea40440bb8837042a49f48a184652a323c72a18d45f286252e45ef80a11be206846f6814f20c5507666f91632a0206bc08e883d283a088475b8f8f25a23c2403a822317be2b045409243148e389c4df8e4b1f4e51345af8b491f6e38a4777901d20424eec54b95af146648fc5da8fc323aa52749ca94ad28124c24ae68e1b2c0540868b18cdf2a0206bc08e883d04423adc1138f0902a6057c808806b2042406c92c4f8fa2c6337c41d883f0e7e2e7ca8081af2556047441e941d04423adc1118bdf1f1e2d247848a812486291c71389bf1c962b047148b5f1f4e51347ba901d2016408c6bc8da9146639c4035949d1a1657bc808957502e2054c8f792bb28be5024743911528a2386cb014f1d9e3a35baa0eccdf22c6540478489bf035e490c5408ac123ee39c4a0e958f2772458c66f8bb516be402ca808f09150206bc9559243148e389c4df8e4b158238a47d3944d16923edc91591d5184255d441d883d106e3dd408e8c3128064d9ca35909d2b962f7cb0780a1285e)) (q (ReplayFast.packedGroup 2 0x4074738945f06a64c5c087811d1fee4a3c6e682eb00d63adc0a990109ce3337c8b1883d283a2d7ca808ac11e122a040d79243137e08548fb8e712ac22e7c7978cdf22c6558441f95011e122a040d792ab2486291c71389bf1c962b047148b9f107a50748078b5f1f4e513410a91f71ce252a4a4c94631fae) (q (ReplayFast.packedGroup 1 0x26fc41e941d042a47dc1a98a33262e527429e9561107e39c4a2f86172572337c8b195011e122a0456089bf035e490c523883d283a08548fb8a33293a) (ReplayFast.packedGroup 0 0x66f91632a022b0480e8f09035e2a049218a47106e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x490088040000000a0000000000004000820004000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x490088040000000a0000000000004000820004000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088040000000a0000000000004000820004000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 86, 101, 107, 122, 173, 175, 206, 215, 219, 228, 231, 234] 0x490088040000000a0000000000004000820004000000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
