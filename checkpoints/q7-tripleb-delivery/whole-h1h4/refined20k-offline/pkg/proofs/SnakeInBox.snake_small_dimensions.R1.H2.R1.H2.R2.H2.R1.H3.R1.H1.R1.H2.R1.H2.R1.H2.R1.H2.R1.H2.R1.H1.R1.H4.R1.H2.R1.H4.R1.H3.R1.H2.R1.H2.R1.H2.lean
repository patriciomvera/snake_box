import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xfadee25c)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12d653278)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023f44087d)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xd212422809) (leaf 0x110e1a432)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdfdb836e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x145683504)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a2540e815)) (.fork (leaf 0x16626c49883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x105e04262)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x123816)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13a66d280)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11a804)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11de34270)) (leaf 0x1ea35462895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xeb5cf252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x15369f28e)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x11620c05803)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xffdf83ee)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcbd9031e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1346614c0)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63cc5d8b3)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1368bc)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1288a0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14be9028a)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1338b6)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12589a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x142854)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbcd722e2)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x125643484)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12c828)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x15deb4566)) (leaf 0x2023e47a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x6a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12f82e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc7d8830e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13165b27a)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec4e89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x113e2043e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x148689510)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10960b414)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x124818)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x141852)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215429845) (leaf 0x121e3c272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14224446889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x102dfe3fa)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x122814)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1376674cc)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6b8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1378be)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe7dc8250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1468dc)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x20230440841)) (leaf 0x110197)) (.fork (.fork (leaf 0xce12423843) (leaf 0x10e615266)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdd5b324a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14267d4f8)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xc0d7a2f2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12964b276)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12d8aa)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x19224444809) (leaf 0x161ebc576)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x5602c)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xfbdf03de)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xc658523e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12f65727a)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3345688d)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xb613425843) (leaf 0x111e1c436)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xe0dba372)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x146685508)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2744a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x107607262)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xd55a3246)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b66f280)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb5d64234)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xed5d3254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1488e0)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xcdd94242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x10615d) (leaf 0x13666527e)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c678c7)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x117e2826c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe6dc6250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14ce92522)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1622b41882d)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10d613266)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14167b4f4)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11d88a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13b846)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf4de2258)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x15eeb656a)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 41 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44680d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xfedf63ea)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc9d8c240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13365f4bc)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x114e22442)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe3dc037e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14968b514)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15a29416825)) (.fork (leaf 0x117195) (leaf 0x2b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x13de744e6)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xb9d6c236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13a844)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x102a03) (leaf 0x15aeae292)) (leaf 0x10f1f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1548f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x103e003fe)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd1d9c244)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1386694d0)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb1d5c2b6)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11be3026e)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x150e9a28c)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c2884f)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xb212423809) (leaf 0x10fe18268)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xdedb624c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x144681286)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xc2d7e23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13c8c8)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf8dea25a)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14c8e8)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x87)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xfb5ef3dc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11f80e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13d84a)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2b44e88d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xd216424809) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe05b9370)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x145e84506)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a2644a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x106605262)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd45a1246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13ae6e280)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb4d62234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11ee36270)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12a8a4)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x1546a128e)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14620c11803)) (.fork (leaf 0x11218f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x130830)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x121892)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x134e624c2)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668c5)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11762726c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe65c5250)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14c691520)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2bf))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10ce12266)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x140e7a284)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbdd742e6)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x126645274)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf3de0258)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x15e6b5568)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 41 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 19 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xfe5f525e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x120810)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x132e5e27c)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da394568a5)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x114621440)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148e8a512)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd7da8248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13d673282)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xb8d6a236)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x122e3e272)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12b8a6)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x159eac292)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16228448889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1035ff3fc)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd0d9a244)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x137e684ce)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc214427811) (leaf 0x11ae2e26e)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x129822)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14fe9828c)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xea1942a845)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x134838)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12681c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x142e7e4fa)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11e80c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a64d276)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf7de825a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1626bd578)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x5b036)) (.fork (leaf 0x15a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xfcdf225c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc758723e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13065927a)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544e895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11361f26a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1448d8)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2744c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x108e0a264)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd5da4346)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13be70280)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb6d66234)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1398c2)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x156ea6290)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x15222414809)) (.fork (leaf 0x16224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1025fd3f8)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xced96242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x136e664ca)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x118e2a26c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe75c7250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14d693524)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1722d41c835)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x105145) (leaf 0x10de14266)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xdcdb224a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x141e7c4f6)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xbfd782ee)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x128649276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf5de4258)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1616bb296)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e27c4888f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xff5f73ec)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xcad8e240)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e604be)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x115623444)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe45c1380)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x149e8c516)) (leaf 0x10e1e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e27c4c897) (leaf 0x2b7))) (.fork (.fork (leaf 0xca15422843) (leaf 0x10ae0e41a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd9dac248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x13ee76282)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbbd702de)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x124e42274)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf1ddc256)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x14a8e4)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 43 7 (by decide))⟩,(bitC h 51 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 49 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a625449883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1318b2)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xd259d338)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1408d0)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb2d5e2ba)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xc214426811) (leaf 0x138840)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1478de)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c440871)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xa212422809) (leaf 0x110619430)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdf5b736c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x144e82502)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xc357f2fc)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12c651278)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12e82c)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1656c3584)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7)) (.fork (leaf 0x13a2444688b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfb5ef25c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc4d82302)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12de54278)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023fc4087f)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xd214424809) (leaf 0x11161b268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x145e84286)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0xea1541a815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x105e04406)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13a66d4d8)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb4561234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11e635270)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12a824)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x153ea028e)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x12620c09803)) (.fork (leaf 0x10d18f) (leaf 0x151872))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1005f93f0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x121812)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x134e6227c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba354668c5)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x116e2626c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe5dc4250)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14c69128a)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x620bc1682b)) (.fork (leaf 0x16e27c4b893) (leaf 0x2bd))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10c611266)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdb5af24a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1428d4)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbd5732e4)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x125e44274)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x12c8a8)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15e6b5294)) (leaf 0x2023e47a8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x79072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12f8ae)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc8589310)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13e84c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11462126a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x148e8a288)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x109e0c264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x124898)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1418d2)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xb8569236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12b826)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x149862)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xba1340e80d)) (.fork (leaf 0x1a224446889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1035ff260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x122894)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x137e6827e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc728e3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc214427849) (leaf 0x11a62d26e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe7dc838e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14f69728c)) (leaf 0x1ea3cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xda19426845)) (leaf 0x111197)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10e615428)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xdd5b3364)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x142e7e284)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xc157b2f4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129e4c276)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf75e725a)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1626bd296)) (leaf 0x1f63cc5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(bitC h 10 1 2 (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x5702e)) (.fork (leaf 0x19a2344580d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xfc5f13e0)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc6d8623e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12fe5827a)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c4f88f)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13583a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x12789e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144858)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1328b4)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b66f4dc)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xb6565234)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x139842)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xeddd4254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x1566a5290)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1025fd260)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xce595242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x136e6627e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c668cb)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11862926c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe6dc638a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14d69328a)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x720dc1a833)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x102145) (leaf 0x10d613424)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdc5b1360)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x141e7c284)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbf57723a)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13b8c6)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf55e3258)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14b866)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x640a813024043084)) (.fork (leaf 0x19e2444788b) (leaf 0x150870))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xff5f725e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xca58d240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x133e6027c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17a2ec5a8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11562326a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe45c124e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x108a0f) (leaf 0x149e8c288)) (leaf 0x3d03e0780e91c832054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2644b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10ae0e264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd95ab248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x13e675282)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xba56d236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a8c4)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf15db256)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x15b6af292)) (leaf 0x1181f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 43 7 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 48 7 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x12e25449883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x131832)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x140850)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb255d2b8)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11c63126e)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe9dcc252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14785e)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x20238440861)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xd212423809) (leaf 0x110619268)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x144e82286)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xc357f23c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12be50278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf95eb25a)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1656c3298)) (leaf 0x2023fc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 39 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4e01c)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xfbdf025c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11f88e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13d8ca)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x111e1c268)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe0dba24c)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x146685286)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x106e06262)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13ae6e4da)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb5563234)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f637270)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xecdd2254)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148860)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18620c21803)) (.fork (leaf 0x11518f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1308b0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x10215d) (leaf 0x13f84e)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c678c7)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11762744c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe65c5388)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14ce9228a)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x63e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ce12422)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14167b284)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11d80a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x126e46274)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xf45e1258)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15eeb6294)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(finish h)⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744680d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xfedf625e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x120890)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13365f27c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x114e2226a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe3dc024e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x14968b288)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda19416825)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10a60d264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xd85a9248)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x13de74282)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xb956b236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xea15429815) (leaf 0x12363f272)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf05d9256)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292)) (leaf 0x3e83f07c0f51c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xda1341680d)) (.fork (leaf 0x1a22c448889) (leaf 0x154878))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x103e00260)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd159b244)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13866927e)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb155b2b4)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xe214427811) (leaf 0x11b62f26e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x15069928c)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf61ac2d84b)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1348b8)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x12689c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x143856)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x11e88c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13c848)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf85e925a)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14c868)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5d03a)) (.fork (leaf 0x19a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfcdf23e2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc758730c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x130e5a27a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x113e2026a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xe2dbe24e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x148689288)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x15787e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10960b264)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd65a5348)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13be704de)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x11b806)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x101153) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee5d53a8)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1576a7290)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19222424809)) (.fork (leaf 0x1a224447889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x102dfe260)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xcf597242)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13766727e)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13783e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe75c738c)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14685c)) (leaf 0x2023c4778d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1722dc1c837)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10de14426)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdcdb2362)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14267d284)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc05792f0)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x128e4a276)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12d82a)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x15224444809) (leaf 0x161ebc296)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4788b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xffdf825e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xcb58f240)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13466127c)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2ec5b8b3)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13683c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x128820)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1458da)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2b9))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x133836)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12581a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13f677282)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbc5712e0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x125643274)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf25dd256)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x15deb4294)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 49 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xba1540e815)) (.fork (leaf 0x13625c49883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x105603262)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x139e6c280)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb355f2bc)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1388c0)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xeadce252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023e440879)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb212422809) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x145683286)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12ce52278)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12e8ac)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x165ec4298)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 39 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196a712c4af100d388e3918729103d38863738e209c2f385c3678e218dd6361a70fc4b3100d3876085810d1b09386e43685829c3320340fd886103ed385e40886cb1ace1b3a70ac2c505823602709c2ad055e3612708cc5718cd37466e88ad69c1f374456a4e0d9ba22b4a705cdd115a138266e88ace9b5336a44f64e079b5227aa702cda913d1380e6d489e69c0336a44f24da59b4a277a6ffcda513b937f66d289da9bf736944ec4df99b4a275a6d5cdab138137de6d589be9beb36ac4de4df39b5626ea6f8cdab137137be6e389b09bdb36cc4ad4deb9b6625626f4cdb312ad379e6d989549bcb36fc49c4db99b7224a26f1cdb9124d36ee6dd891a9b5f36ec48c4d05921634146d788fc9bc3341447c4ddf900a11ba6eec80108ad376e40284209bb3200c04a4dd78ffe010a6eac6170ee9374e27084e3103d37465658d8f1599373e0c8880a9b9b03f464281029b9724c44998d0788aa022c4084dab936a36344db4da593a627546d3c80b0286144c4064db5938621644e24db193de27c46d6c16f101536a64f08d9513c536de24880c5101d37164d0899f12ea21444bb4dc981de262a6e3cdc71336262c6de8dc71b8236cc4cd8dc91296256c4b68dc71b6636fc4cd8dc9133a260c4c2897512ee25a44ac8dc5129136f64af884f12c137264c58941108e250a6e3cdc71b9236cc4ae8dc1129e36f449f8db9125e36dc6d48dad1b6236d46d38da518ca318c45f4da59b4a23326d3cda711b536d66da88e49b6336c44794dad9b5a240a6d4cda9122536de6db89209b9336cc6e08dbf1b7236ec4b8897312be25844ad894b129a250449d8929123637246d78dab11f623f447b88eb1a0e23a26e4c90b01ea24126e3cdb31b8236fc4c3898912ea25dc6e1896d12b625346e2c939126221044994dc392ee25d44af884b12c1341668288e71b1223a2682cdab11d536ce4a88d9312a537066df8dbd127936fe6df8dc11b6636bc6d5890d121e241c47d88fd11ee23ac68288e89b8336ec48e4dbf9b7224aa6decdbd1b7636dc48f4dbd9b7224b26ddc9151b22245a6dcc9231b1624926dbcda91b6624426d4cdad1b5224026d6cdb11b5a23c26d8cdb51b62238a6dacdb51b6e318c63088bc9b6f36944654db59b4e23626d9cda91b5e23fa6d4cdad1b5223ba6d6cdb11b5a23826d8cdb11b66318462f88ba9b6736944644db19b4e235a6d7cda91b5623b26d4cdad1b52237a6d6cdad1b5e317c62e88b89b5f36944634dad9b4e23526d5cda911ba36ac6d68c5b18b222d26d6cda5118536ae6d388d09b5336a46d58c5d18b622da6d5cda5118936a64698da79006233a6d2c7ff1181368e00488830015368600488810015367e004887f00153676004887d0015366e004887b0015366600488710015365e002882f000d3656002882d000d364e002882b000d36460028829000d363e00088270005363600088250005362e00088230005362600088210005361e40288011035361640187ff1031360e4008805102d36063ff8803102935fe3fd800a9afb1f940054d7b8fc6002a6bcc7e1001535de3ef800a9aeb1ebc0054d738f5a002a6b8c73d001535be31380069adb18940034d6b8c46001a6b4c621000d359e30f80069acb18740034d638c36001a6b0c5f70005357e2fa80029abb17cc0014d5b8be2000a6acc5ef0005355e2f5800a9aab17a40054d538bce002a6a8c525000d353e29180069a9b14840034d4b8a3e001a6a4c51d000d351e28d80069a8b14640034d438a2e001a6a0c515000d34fe27e80029a7b13ec0014d3b89f2000a69cc4f7000534de27a80029a6b120c0034d338902001a698c47f000d34be23e80069a5b11ec0034d2b88f2001a694c477000d349e23a80069a4b11040014d23887e000a690c43d0005347e21d80029a3b10dc0034d1b886a001a68cc433000d345e21880069a2b10bc0034d13885a001a688c42b000d343e21480069a1b0ffc0014d0b87fa000a684c3fb0005341e1fc80029a0b0fdc0014d03800e0fd40024d01800e0fcc0024cff800e0fc40024cfd800e0fbc0024cfb800e0fb40024cf980060fac0004cf780060fa40004cf580060f9c0004cf380060f940004cf180060f8c0004cef80060f840004ced87be0022675c3dd001133a61ed800899cf0f140044ce587860022671c3c1001133861df800899bf0e7c0044cdd873a002266dc3390011336619b800899af0cd40044cd5850a0012669c283000933461408004999f09fc0024ccd84fa0012665c27b0009332613c8004998f09dc0024cc584a20002661c24f000133061268000997f09240044cbd82ae001265dc155000932e60a98004996f05440024cb5829e0012659c14d000932c60a58004995f05240024cad828e0012655c145000932a60558004994f02a40024ca5814e0012651c0a5000932860518004993f02840024c9d813e001264dc09d0009326603a8000992f01cc0004c9580e20002649c06f000132460358004991f01a40024c8d80ce0012645c065000932260318004990f01840024c8580be0012641c05d00093206013800098ff00940004c7d8046000263dc021000131e6002801f000d31de002801d000d31d6002801b000d31ce0028019000d31c60028017000d31be0028015000d31b60008011000531ae000800f000531a6000800d0005) (q (ReplayFast.packedGroup 6 0x16ca756cead079a204a74dc6331b053ab6756880b1d363a540168809005e00ac4038c8b191a00c46c88c7118fe320463d8c7d1b1231a41e9880f0b9212243f98ef7101a3b147648ef91a3e1e7c3d18ea9100e18ac3a586131d5e1c84388864b06261ab42fc4eaf9d4a3abc6b44ea99cfe16dc2d98ea90baa176c29785330a5239ac71b8ec11b06369c6748e731d4a111469084d9098212fc40f8ed91d3e398c1e68d7b1b0d347e403880910160f4c40785c91dee20347628ef90fe6122468f8807091220242e4874b0c263ac474884d31c3e34c47734d1f9cfe16dc2d98ea90a52360c7608e731d4a347c2608e889d831c6c390871110220c4c30b8ec10e6638a2745cc2918563a2c3e988109d3731f463d8c8b1d2a3a6c0824e9587a631ec63f8c8d0056201c01688091d2a203c2e484890fe63bd44068ed70e6e00c46c4880b1d92185c77c8e631d9e3aa42638e889d9f185c7318807101e12242e48e7b0b6e14a473f8e970c563b3c31f86849d5f3abc3ba4ef5901e175c2b785b69d2b362463e8c7b191600ac403802d10123a5440583cd1de93bfe2e485b29a4f1bec37a8d869daf00b4404802b100e3b5c2e483d3101d3b5e76b8d270056201c646802d18fe31ec0188eff1a9a35047628ef90c2e1dda77fc80d1dee0f4c4074efd8c023bee1da82e09df3202c71c83971ceb21740cb4d278056201c017802d101232340188d9118fe31ec6c48d270b920f4c4074d278e6e20246938e749def12243f985d70ade0f4c2db4d5989121fcc10d85b69a4f202c39b88071d8a0f4c40784891d921fcc6938ea509a6361c748860d1cfe16dc75484bf1c72398a693c807101e122440587170e3e349c73f85b70b663aa42ea85db0a5239ac71c8d831b4e3b646c384d3088a387a76cc60d0eee3b563c58791103d349e403848919f23a4440384d30e6e387c6938e969daf362463e8c7b1b2200c4645802f005a00ac4038e951016041c4048ec31dae091c406880f0b921fcc2b785b70b72122c2948ed5066639b46c18ed90c5618446ac84611c56196a77ac1071d863b5c123880d101e17242b787f30b6e16e424585291c5a3bce73687b69de328ac5204eef94ea081453b4d6989a6361c715860d0cba35a43bf4eed8e5e1c22775c80d0a1e162a774c5111db93b9e35486151dcb1b8444786dc9dc71b4c4084d2f88ca348436f4d598bf635646c384610db134ce4038d331a5e12a2770c37510393b3e76788069dbf202c735885f1c6d3b767168edb8ef222a43be4d4b9a96202273ac80d08d2202474485df1cea3b647368e6f9a7639ba76cc80d1ac61b7c36c8d870c2234d473b85909daf08fc0834ed5901a20246a08d4b0b253b4e2948ed18a0a13fa767c4b7098a12b2766ce2d0ef13b2e60d8d9d183939966958e649d93202c747885d072a065a763cbf717f21e5c3cc8d869d2f185c74b4ec5901605041c881969d87090c0834ec19cd638e46d38e5f08ca041a75fcd870c061b4a75ec84502013aee3e18eb98f7222843df4eb796be2dca75acbc71b362f22751cc331d453ace11f81009d373ab41e688129d5b32340168c7f191600ac63e880718f6362474a8ead1d3620226bdc7610f7635ec2934eb19a9a35043bd4eaf9a8e1dfa74dc7331d353a7e4038ea509b2135c7508e9e9d5b202c40488070202211411f8247101a203c2b785c90fe60f342db85b9091614a42b78e6d1c5a1eda740ce8118793a8e7408c3a9d3f3a7c7514e939d262042755c7830f02207a754c5dd0482203a74dc3d31d353a9e6b48d6d0ca93a9640385c9091212b2751c8070b92122475084ad1a5a135c26c8d87103e18343c8877e9d431fbc2ed87fc9d3f207c3c9877c9d3b202429f8d490a7935366a688089a97353c6a5853a9a8335044044e75901a39d42b98e469d3711ac744880f0b9212242ee8e7b0a5239b47434e99890a110a6a6cd511a9a14ea74bce6d0db13a5674a83cd10253a5672a80fb191a31fc63d87351b123a22749c2e510ea0b9a6b3cd311acd3a466c38e2b0c5617ec32d4e8f90160e5471b4e8d97ee0da45fc4e8b98520edc6154e89901639ac71b83971b4e0e4472f86ab1d0f185c36c4e858cae22ac32a4e838dee207a740cc371b3e30e273ac80d1cda39d26a0cd411a8614ea73fc5790aee360a73ece2d0f6d39b63558e6c9cf716d445085ba9cf334d46c34e778aea15cc6c14e758b161b642ba85730c22360a739c8070b9212242554e7180260262737cd370a7939b63548d829cd7066c4054e698d121a2c40f4d7190261b6c6b8881f0db235e435487bd1a72360a733c34f10ea0d426b3cd671b0d39966b78d869cc719f4455867a9c9f201c2e48e4e9cc31e941bf4e179c2e204272fce2d1ba93976406856f0b15396e3578d829cb315bc4094e579b3e0f1a72ac09308da2032729cd9f05f20f1a728c62b0bfa195a727c8070e22123c2554dd9901a11b46ec4e4d9b0e38ac30586829c970d2c1a98cb706ca3612724c80b02820e446e74d638db2358c36f4e478b162032722cd8d0ace140c27f4e43901a04d40fd4e418a92153c7104e3f836e088271ec6150db138ee34b86d89c731eac71bc195101538d63f487cb0f461fe2719cda30fda1ea43fe4e318cfe22a43414e2f8fa21f541704e2d8e961d346c14e2b8d1a1a1c6c34e29858e1b62713c4110d1a) (ReplayFast.packedGroup 6 0x3cc45774dfd9e762bf2702cf39161537466e88e051ea22aea702cf3d1591383e7078e051ea22ae2702cf3d158d38367068e051ea22ada702cf3d1589382e7058e051ea22ad2702cf3d1585380e7018e051bea272c6fe4e039e6627da793cf271c0637ec6f989c89e4f3ccc4fa4de79bce3c9c6e58de31b5e378479f5009882a3d84403500798261eac60a50058e92141c2b38f9a9d8b11a472a84611d8937ae1d283b9076a37aa6accdab1ab135ee6c580911af5400e6c6816b02760482800cd8b088e110a7a2c7cf0faa1f447a283529fff362c057809100ed36ce3e78db29e1736247854ed19b1a3b427fecd8b1af53a2674488129ff7363c12d825298fb201c2458c7c9d43362c74c4da39b463a827fccdab0bc138fe40782251c7d321e6478c87020d3fde40384ad111a387a7facccd19a60d3a7f9c80902fe21540c04e6f9cde202275ecebd020939ee73d880e9fe3364c0564fef8b2620327f6c58f10193fae2c8880c9fd316344064d999b3217b27f3c54510113f9617088109fc7363c2fc4d9d9b3a1ec26cfcd9f0fcd3f866cb86289fbf038c4034fdd8956201a7edc4a9100d3f6625688069faf16dc4074fd58b66203a7e9c6d110213f4636688109c671cb47194ddf9caa377a7e7cd8f04a53f3636788109f97364421c4fc99b361cfa7e3cd8d02413f1616f88109f870b8c4084fc185ca20427dfc2e910213ef66cd833a9f770b9c4084fb99b1601da7dbc0e7100d3ed606f88069f6703844034fb181ca201a7d7cd8900513eb60cb880a9f5736540ac4fa98326202a7d3c18510113e960bf88089f4736440364fa182f620227cfc18110113e760c188089f37363427f4f9983ea20327cbc1f310193e566cc824a9f2707e44064f918a8220227c7c53b10113e362a188089f1714f44044f899b421fe27c3c7b910253e163de88129f071edc4094f818b72203a7bec7bf10253dfe3dd88129b7b362c2214f438b6a203a6dcc5b1101d3d860208419101137d66fa8f61135226844cf8db91ec226a46e2899f134226ac26d898b131e25ec7a1895f1b6e25826dcc113100d3d867b08db9131636f47bf8f611efa3d0c4be89631bce3c9c6e58de31b5e3cfc6f088f5106a23da7bfcf61100e25dc4bd8f7d1e8536f64ba897b1b7a3d0a7bec95f016e25827bdcb8b1a4e2e327bcc80f0b923a527bbc17d10113dd6409856f1e0d3dce06080bf1b013dc62aa8e209edf185c71d4f6d901605ac09d8dce9ed7201c2098ea49ed3202c09a819f1cd53d9e121805301f93d9643b837e9e7f3cfc4844db99b72264a745ce8b185d3d8e7458c2c9ec336e44ca4dcb9b9624d2793cf2712893d7e0ed885b03bd3d7659d82b116793d6e53a859f14ed3d665c586ed17193d5e26780fe9eab385418d83129ea7365c6c24f51956236ac5574f4f95062a1453a8a7714d221bc5304f4d96761a3c59e4f4b8b1620327a4c80701be212406e4f478b8a16ca7a2c26510213c567158f151b0d34160cc880a9bdf36ac405839900b2373a6e4c13d1015370e3e587c5103d36ce3e887d5102209941a54dc184ca0ed41a54dbf8dd21b9440f4dc7900e039c41980e29bd71eec34b88109bdb20342348e469b57091c4054da585ea1bb44084da99b1210026dac80d0a1e16642c74f419e8236d46d48da51bee27446d58ded1bd6371c6df8dc11b6626c44cf89b312be370c6e4896112be26844cf89311266031c24e88069b9324e44a68dc912be267c07589409b93256c4a4895912de260c6e489969bd737ac4b48def1b8a25fa6f6cdef1b8a37b44c189991b8e26ca6dacf3313f53d065078a0d1e8227f46da89fe9e8337dc4e68dff1c0e36ee79989f89bef37dc6dd8db913323d046f689849b7726bc6dc8993131626b44d08853133d36e67a0898112fe370c7a1cde912c93d066f48deb12d537a66f48f411e8636e46dd8f3f1a093d0e6e589369e833c9c4a34f3f920a3a7c4834f3d957a366455f4f3b95ee365c57c4f39960a18c45834f3797760ccc5de4f3598160e246064e8b9d1630ac1d38c289d173a2c4094de5988e36846244db1989e368c6284ded9bd625bc6f68f271b82252a6f5cdeb1b62372c6f24db19e4e25226e5c9311b96201c04489329e6727bc79989ef1b62203c29689f09e6720240b489f09e632ba430c8aea9e5f07c44064f2d9016068c795c04d1c6d3ca653a821714ed3c9e4a08e5512853c964cf89a11e4713bc2748d869e432cd45a48b4b16762cf45978879164d3c7e33486630efd3c7620284aa995b202c0c88cad03293c6e6c98d849e3309741aa4f17881a151278ac6030cbd3c4e38c8715103d3c466c7828904b6094a787c44d0b053c365fb836f17f13c2e243840508013c264088f09115e1b42784c6c910213c1e40987b7115e1ef2782c1fb10193c0e29f88089b5b36b4296880e9e0313546c34ecf837206ec6c04ed79c3a00ec0704e898f9a1d043df4d318c2e1b82748c4b1100d3ac64048161101204ac0cf81829af706ec03b4e9f80b6202a76cc387069534861a68ce986ca0d9c6c24ec19022181c386869d0f9a35a636588109d5f08046c24ea9810e037a68fc225046616ca77ccbf70f122fe2764c1d9107a0772762c1071b0e365c70e4ef789e213cc40f4c7d889612aa640c5530a9e207a63fc5510aae207a72dc6b11cb53a5640785290aee))) (q (ReplayFast.packedGroup 6 0x445e0198faea22b135c26c881e9dc7223477151139d5a012c7d74ea188c63a82888c25d221f09d47e7510d99aa0bec6c2510b89be137440f50bf9c5642fc6c351099976361278ace2b1e29441e3a08f86a197432c32f510588d21652695c3811039430636c90c10dc234ac6c3510388d21b62880cbfb17fa3a345f58beca1cf021c87350ff944a06cc51350fd94ea168453b4f27942640626e2c3ab1cad37fe6ff8dc51e4d43ee6d88f611bcd43e658d8b2ea1ef28942a68a2699173f7c6458fb4a1eb28940d38a26a14b20246c2907100724292879d0b906a54346868880ca1e311946c150ef901214242a68f8ca1db2f7c5f650eb902218243ff8268a1d3292c52950e78262075a872ca750b4629da871c13106a135167f58d451e9543862fe8fe2a1bf182468c50dd852a0a3c6c050db811e3fc286cc67f114e1a0286bc04d1f51435656c826715b5419e5d790671761434e56c860915b5434623086df1a6a3faa85cc3632171433e3708d2b0db143362808f9aa18b165c8624f159b0e3c5430190cb91121972853c80d0b32429a864c41f1c61431e11f80fca18b167440f50c397062e5a860c60b0dc235ac34250bf8c0a196a85ec7a11c4d42ee6d28d84a1730d8440e50b794a629a285ac6591146196a859c59b08c23faa75fc4491b79346632b8d190cbd385e4088e171c42114475f50b19c42361c3018fd2a15f11946de50ad900e1c6c209880708a617347ee508fa11e2032855c0b901763602854c7ab072a19ea853c50f1fdd42964048fa510ae3e9a851c5792132425c73f50a19b72225c7eb509f90120e2c098909f02ce3dda84fc809071604c412d909b1eed42762038da8a13705946c04efd9dfa204284cc52b0a52360a84bc4091b5142562948ed0a1271d0c3a28d82a12317fc7f1508f88ba166c7f5508d876e0e8c7bf508b9b023b3c80150898f0a1e1c6c3508782da05844048dad1dfd42166838806a10720240d1803d1fe539d64058e751c6d420614580bb20d53aa6403822f1d5141fe11a8245103941f612c8fcea0f7201c117807b1f6941e612e8fcea0ef17542df8fd6a0eb05740b18db8a0e720241c681311f42218c7bb5071833e068c6c2506f810e3f927fec07b1ff941b611882231de941ae01a81711f5d41a62498dbca0cf0c8c38e8810a0cb0a6414d8d80a0c7021c40850618e8e1d246c1505f8e8e18447f14e35842a07526d0c70f1b42173c71a4fb7900e3edc41f8fb2a0bb0e14143837ea0b7020c7ef4dcb97aa2ecc6e5505996ce2e0282bcb6716f541565a08b569e733ce45955053962e2caa79dcb1716613cf679e8f3aa01729ec547501394f62a52705cf3f14c938265278a649c0b293c5354df19be22902799cf33143940465018a1ca02f3ccc50b50199406285a80dd01520362e4280ad01520322df280ad015202e2da280acf51202a2d627a8cf311ea22d0a798cf391e622cb279ccf39202238147048ae09e733ce458c5011a022382c8098aa6a023403c8088a90a01f40348078a7ca01b3cfc8068a669e7f3cfc8058a509e7f37c479f8a429be337e46f88a2c9bf33ccc6fc8a189e6738047998a049e8f05b4407816102e63d1c4044ed798e631c440380b51dad3a6635584491b1615a42328e989dd333d46788ee89da736343a485771da541462f28458a09f1cec213504d8fba11ca825c7f708e141263fa879c9d170e6c0234de5877a09b279ac3d9064d37a61ec826a9bff37fc6f44f279bfe263c7938f35134d38066ff8e011bca2642765cecb1d153cde79b8e8aa08f2fd4600504597e63002821cbf517fd41065f98bfea07f2f6c5f4503d97b62f9a81dcbab1b5d40e65c48b9ca06f2e1c5ce503597122e6a819cb87173540c65af8b74a05f2cdc5a6502d96722d32815cb39169d40a66f98b229ba32a6c6e85027953a3742812ca73150d408e5388a86a04329cc5444df79492296a7a0cf41147137d67a08a369bd3263c7004dff9bfe37a44b34dff92c625f2708cc3f1c21381e61f8c42a03f407c5104dbba03e287a7a0d01f1e82288a701ce03140d407e80f8dbb1c0e37fc6fa8df7139d407e7018a0aa03b380c5044e1198823842740cc351d013a2e6138e8a9ec730947b14ecb98123b2a79bcc071d9537866028de09b5f2ee46d74de3976e378a75acbb51d6a3cdc5e04eb59d6a2f3280dcb7920332d9480bcb55202b2cfc7a8cb291e633ce458a4df395ce37ca6fdcae51bf537f65718dfc9e772b7c7024f399c123ce479d8add1e622bb279dcf3b15f53ce679c8b089ba32ab46e84e0f9556383a706caa91c193cf65528e0a9c13404c7048f3d15463d445594f3d9e7a2b02809ca8d202329e4807ca63201b2934805ca3f1e7f28a46f8ca151bf33ccc5004e01934a3c9a799cf351e6638046fc89c7134637c2799cf3313e53cd64c68de592c625e26f3c8f71bcd36c647a8de69c2338446d88de5189936c66d88c549c23384479a8de518953cd66d88c529d973b2c60c8f3518213b2e7658c209bc3378460b8f35181d37867658c1e9b5f36bc79b8bc49b5f3ad45e84de39bc63cdc5e14de39d6a2f3a6e5cdcb1e6e2efa6e5ceb5179537ce6f98dcb1e622bd26e5cf3b160537ce79c8b109bf737ec6f98f3115e537ce79d8b009bf73ce45874dfd9bfa37ec7988af09bf73cec57f4dfd9e722c32702ce051bfa) (q (ReplayFast.packedGroup 6 0x1c3434e87089a5b3f646968fdc9bfb39ec7a183d1102545966db8fd49b5f36bc8b2503d9b5e40f2706ce0d1bf936ee6dd8a32a03f407c51a5165a2ca40fa909d16517c937ce75a8b8f174937ee6fd90d31be62c92908cdfb1641459e6fd8b1e9d6b3ad48b34de39752378a907c231101208cc2e88806a2230a3c1609110a0df20441da906ea30708fc8c15127845e449a88cc0b122313ed620388070812102c7da8808a1c318ac870514f82d6453a883d10710253bf62fe8efca0ef41dc407505f8d52417a835c28d20d548361dc87d6a21f0a44887511780a6445a8c7c379231d39ae735880aa1434284407520b8ac2140c2948f9a9bbb42146ee5011a03a404282dd05b100d48260478102a23f447c40652078fa23dfa902c40f0cb9480e3e68812a40307540988808a3ff204c34b9106a3fb2e9c6f151fb8d32119436f51f98d2e1b7a8fbc697102536de05e8db7100d47d608188390209419e833903ca22f02c40af9116a3c7478c7ac8810a3e7040c41d81069937326c64f81daa3e3201c0408dc6a3df2e4c8f6d16717463ad263fca2518fe289a8f5ca25036a289a759c0591d6532a66518ca903b547a66508ca503b5479e4038e25110a3a427b8ca25144e43dc7b851e58ada15ac6c150db98ee31d46378eaf21b5478e5c582fb171947864d08119133d477e7a1889f1fa9477659d887916793a6e31a8e9aa3b744ac40551d9901e3f5c6d585d71016016407f51d7901e174c2e18fd69f4f20247d388371f39475618b8810a3a7203c6dc88911f01474608984e9100d473e2ae84671d7d454e8a98806a39b202420985d11f1544365c5910d1719472e4068a5f1eb647265348a7ea26b20242099134a38f0ed404381e0a2db201c4bb916ca38b00e40d18186a1b7387486d4eaf83fe3aba8e1c80d08ce15d472351c18d461a9c6c14def8d4e119c6de4dc99b9237ba8dfc3b504c6392a695c3831a553d3e5428f4f14be29a28dec4051b5146ee87e90e51b0d3b865fb8bf91e1a3b82831c37d06f638da73ccd451fd639e436e4e578dda395a727d0851c9e1c3483151b9815e02c46c0518f86ee36143cb918ea36f2e5c5fd8ba717de378c8dad16517c546ce1ca8dcea34742148d14ec1810e3b028d8c39520b946be24d84991b0546b64088263233d46ae07e884901fd46a672a86d8a34f1c4c3868fc0a34b203c24d9192a34739546de51a18e4e1b628cfc8111f7e20fc7e1519d84c6361277fc80f21323bfa8c9ccf319de464c407519b8bae3d2a8ccc3870695465e0278ebca32b171c2298fdca10b022484251938b8a42647ea5181a302202a8c8c03b2259463e6c88d869f3318547f14f93901a3e4c4228f989f5b202c7d688391a09463611781d6a12318cc848518b9b5a0dfa8c4c2b71039461e11981d6a30b39540825183901e36ac1219141214134c63938d30a30301348bfc2431b9d45f684c8f809e57203c8508dab101606bc7954e4f900e104c727517b90223f047df807f04b236028bcc0851f8132760808c9d01f935ae7a68b449a33197c68c8d6b1b0d3c062698f009c5f09947174cb583ae32d40ed5177821e044440e517599aa36128b9c3851b8145c66528ca103a939f673e8812a2df073c0e6834aa2db446c700516b892a14ac20f9096a0771c5c38f881e9fa3457c86a8fe29dc720447718fd09c0743ec509880b101227fc87a8e03143628ba833d0672075372e5e990671b953ad68338eb4a03b43ec80e4f3da1a63cf26fed0d31bf9403e87d8de7201e2a526fdd0d31bf540a686990289b7743ec6dd5169a1f6380a799cde721f63cca80fd0fb203d3cc687d90d31bce3cc279ccde721f6434c79c4e0ba1f6379c705500da1f6379c80650159bce434c87d90149ea3379c87d90d31ea22d5a80bcde721f6405a79bcde721f6403c5474df1a1f6379c6f84df9a1f6379c6fc4e01a1f6379c7004dffa1f6379c6ff4f3fa1f6379c79f8a6a9bef37d46fb5007a00e3cda765d0071d9537868038de0a07f2f4c81f503d97a640f26f1d0671bc536be8338bad1b5d459e5e98bd6a2cb2f4c5ec5163891612346c151618e3e3e228afc60904ce20428aec13f1f8d38fe407823d1c7d456e6c28ce904c60d328accf77191a3e728abc807063a322a8aaceef1505454e7d888311fbd438630990e0a2a31a7c3508d82a29f0e4409e8dcea20f1f34883514d816a040a8a5cccf1b0945264048fe7112a3c0a735cfa910ca39aa839c809007e08bc839514794ea085453b51459022021c1da8fc4a287204c2b78f82a28315bc406513f88c21b7289ec81106363a4a89dc9a109b6267a89cd0890e823b6a89bc80f0ade203c77a85d7112e16c289ac5cd1f1544ce6f390fb142637c27dac22f1f6944c631c912f8e4e1c22683c60905ba341c6b4512d900e3ecc41e8fb0a2570e2c0b0837ea24f04c4893512982823412873c3b521cd449e01f838d030d44967ae8b2f16262c6a7a0d00717e244048238ecb1bc244867408f631d46448288fcfe911323d2a86ac62b0c5e360a6fad0fb1bea43545088db1223e3d0286acdbb1e8136c687a89fca1f7270c09989c49bcf379c87d8807082e36c2869d0d321aa2042833cbb1175e419c891c721100d44866228e10a23f380c80f50b1a162204288ec1311eed446e4d08113133d437e38690dea16742cc406511980aa) (ReplayFast.packedGroup 6 0x180c343865ca683267c97fc11d25fd48969128d82a67f445495e533d9eb62982948d2911e793c6e5fb8bf91d8e0de41bb8f1a9adb18346b6877ea6771e14306877ea673090c07e533786ee0d4a980cbef1e82411c5ef8bdd1df24c027d2c1a11f494cd69098bee9bb73a7c6ed5291a626402a930cb3b167a49849484d179a2e3f728c7c799231d4c8e4ff88091016284c87a93229ad735ac9735333965e4c9a6b2d2cf1dde29fa76fc809007e3b7a6b6cd6d1ac94cc61088faaa65f2a5c707532d97ee1e245fc532b8ab2171c7eb51e5a3ca175c8e95329945e4b8a993cb4525cd4c6e53f931aa64b0ae49285323a0323bc2990c1c3038a360298fc2351f294c765b58b7e9c7f203c0598e3ea6372cbc5498e0d16354c664358f96a62f4bf45fc53159de22952989cef11c114c4658e8b2ea61f2dfc986cb4525ce2daa75ac7cd1d694c2e95d8d9723754b3e52a92cea613365c79252cf94be472c53492cea60f2dfc8f7530595263832981d1fd208246d45f7930197f6378489052ff823e207297ec37706f236127d2c22d1f4941ae02980b120d54bee9148d83083e36a297cc23902014bde28787990eed3ebe01a8fae9ebb3d745895055a0a6415297ace1d1d794bce0478d84a5e33c047fb52ef8dd644fa976c56d25d5345e68b8e249a6b34d471552eb88ce489280dc0cb20354ba66538d84a03703247bb4ea188963a8275ac6071ad135966b28eb4a46b049491a52d1a41e172496852bb94ea4aec53b4fc7824a3f1a87dc50f1db5379e6c98d86a1a704e47d54e9182624ae28f3d1e71d22105c7bb52d79d5a4b5a79ccf3920a9372e3c78795103d3ad6340888b0d094a463488d869d47185c399846924453d8e7b18ea2a5730ee43e6834aa58b4b1495c92911d6949069629291257249046e590d31bce43ec80d8ba09e8330c47a05133a5724a448995055a58a4152807d2912572403a818d2c520613ade9628eb69e674a447994f39a5224ae479c4e0ba5224ae4705500da5224ae48065015a58a4ae494892412029405e94890169e6f4a4495c8f369be34a4495c8df09bf34a446fc4dffa52237fa778d2b91de13cfe95c92911e7d37de95c8df69beb4ae46fa8a4914b93a066188e809d4730c475152e7a58a2d6a972d2b9148d4b8e95c8a44a5c34b145ae52df845206847ce52dd8e66107c33d52db846e207296cc6170efd4b5e0248faea5ab023c07f4f5182620e941a54f31a5724b149488f3120aa47747a8512198623b2c89052d39dde297a968c80902563e9c65c81dca59f2a045258e08a59b1f340438810a597083440e5013a026383276fc38d1eed32166428c8f1dbd4b26409869d240d4b1e0989268a3bb477459352c596a24b145a8869b16a54b1640882c716a54b0e5378f4ea58336ac10c8fd6a57f0e8c1dc8f7ea57b38944438e1ea57708541088d84a57328ec95b8a3ca2ab20345308a6d22a94ade0e0880f0ae206fc40652b5879a204a959c35310b60d3a958c11b01fd4abe7578f5ea55b323c6c252898e364a22940cb9325014aae18e9298a553461c73d52a7a36a2fba952c6370c72360a84dc16721354a8e8058f3ca543292c7778a5323914a7e1d290e2a53b21dc189529b87a6203a94cc32f016a0c4a94bd2911316446c6fc52958dba22c436d51c19b0647047f15293a52203dc075898b133e37e28eac6ad0d4a1a5c8ea8312a2db04a48014f059d5e3c12700d2911c0245b2948c95f1b6e258292fca5514d2497a947d1671665438e1c390e2a51b04c4919528b8ac2158c6c1513b825e0762700ce011bfe44ec4c55289880e1972943cd8504c6392a942c807021a3eda941ce0d14fe2a4a940d1ed17bd49f693e8f82a4ff049c1a54ca39fca328c7df4eb5a4823ad487d90d31bce406c5d24e0da482383279ed2411e79383e9208e0ea04f49048134dd1a4823742798d2411e613ce69208f389ea349047a8527d913a3df293dc0c100a63eba7dbc80700723eda93cc38706fd49de0f781ed1b9d49d62098808a4e7201c38d84131fb949c640987d10d2e3e1a937c8130fe21a947c1526d8912171c2de526b825e0d9c1a850e995063d3c7ad90e8a4d30ed40eb526788ce488a932ca250aaa289a931c60b0dce1b82930cb3b0d262cf292fceef14fd49765fb8bf90f3248fa7c6cfe711123e32858ccff1a0642c292dc5c10b96207a92ccd971b0d495e04080e8a4ab32dc1a95253a41e32d286dc08121b5494610181fd103947ce04791f2a003116c800524f901a07fc09c8f92a49b159c2b48d82a3e3201c08591f0a49714447cd52498d6e36f2923c8130d5a3e0a922c4e509d63b1a921c32f00aa3ebc0678100a4832a849078a9ea03f407c5098a1aa47f2fdc8c78bf8a47b123484e523b9a36361a91cc3b90f9a3f0291bc263069148d60dc915ca467021c117923183ae48be43581d4a34f1c3438991a7199e3f92916c2711f9d44660b39118a457201c190803f1e9148a624984951b05489e0d281a1103948962258dbca4471b6445686da99373614757808523d347a46548c9b1fe148866428c8f1f51487e5fd8b8317de2e5c8fe91b4a43b12242de4e3d8d5238f290dd1ed24333d645c94e838dde3a0a90bce211b0e183c370521594ea084453b4fbb90223eec4218fbea043175c6dc5025a04a408453a8a7714da29844378a5ea07f)))) (q (q (ReplayFast.packedGroup 6 0xcbc1e68813101a15bc34b8d3d0fe23dfc3e68e9b19b60ee4964926f04b621cc02c87f1072a1d2c3a691b1235e4ee48c193bb2356325466652ef900e123c843905c9d370f3469e88130fe220342b78e9b079a34f466d832f25dd3a6e40385c9091e0f4c7ea52ef879a204c4068697072a457c02c870d27ae1864977856f0fe23dfc9ef87c30f9249bc1e9939927b21e7c9dc8d8b0e961d348d78e9b214240fc2e98e22a7330164663915f0e1a4e6405a90df230603f49dd8e551b2a4a5491186ff1a31336e409880d0ade49bc34b872b23361db48814d3d879a204c406856f0d2e34f43e883d51efd34f61e68813101a15bc34b8d3d07aa0f4c7bf87cd19b643ac12d8873102615bc1ea8f7f07720e541978059198e4aac05a905d2772325c64c91f5199a3872875c8070b924bb47ea848d1cf9336e1e68813101a15bc34b8d3d07aa0f241e98395065e01646638cdb079a204c406856f0d2e34f41ea8f7f07720f4c1ca832f00b2331c05a90eb1a7a0f34409880d0d2e0f548a1915f0e3a4614865874d21aa19b43379266a1d74a6466182d521d637a416782cd1926325c64c80fd23ea36ac9298e1c99b7201c2e4871b23a645946d580fd0202327466d8c6b1982330c12e8dd905560c4c04b8cd91e6a0c9266dccdb06260b5464b93c121d537969a780fca7834f041664cdb900e1c6c16c8cdb21d637941925253a4a63e026aed3d103a9461605a8395065e0164663880d276a18649778e2b1b2a199470e9185244534f61e68813101a15bc34b919b08d20f541e99143226e34f49148d5d0e66488a73dc5c9091239ea9efd15f1982096c9ef4e139b0a384c02882aaa7bf1c349eb53dd848639229edc16124f14ee60b893b8a7b30e241bf53d7855618b434790ca996332c465d8faca7ab369c6e753d39f3642540998350a7a3084c1078d84a79f14147c553cd9e4e4f2e6d89328a793174c7c053c782223ef29e2cc031bc14f0e0d68e6a9fdb19d4339877e9fd33fa47f6889f10194d360d681371f5137966f28328a1bf1a5405a87050e02437c37092231c4239546ca934ca3d302048f453c19bd20b3a945c5c525163f529dfc12f1b09472652991c926093c9e8088f2725c53e667168f98a77b32b49af53bb998e4d7a666c12f1d9232f41a852f5a5ea331e6638ccd055547ce08591f2a76f07fc9db50cd8a1a43329acd35917ed4d760b8816b1b023dcc9ae53b982d636029dbc12f1d91420602b9080a76b0164197868f05553c4e2a98c811a3634746df8f12a76715942e293b0a1c31d2c8705209821648229d8cfd511263e028b2c21f22c94ebe40987411ee94eb653f8e0ea72338247009322a6b726844cf811b26b54d066ff8e0113164cac4bb53a1879a4e829add1e126b64d029d0d3a10d2e204a9d0d3a1101a20241e6837b07aa4e42791cf2310194dee8b3937aa757201c20784d51fb14656403848d23294ea608d8d84a74f11a47f553a5831a0402964c8130fe24b2294bc80712ee4a5a9d1cb4925c14e861e9880ea73f4a8c7ad8dfaa73b39dc69d8dec9c1737ec7058f5b25454e6e0cf8fa6a73318b4331865ea72f2c9c7a69054a72b1c6c2038e84a72715bc7c3511d845e44729c8c8130ade3a447bf538f870e04c41da8354a37746ec708cd9125753a067408e10a71b1b7c45386dc9ddb1fc4776538b8d1a4364687865ca6834d044d0538987164d2e01f934a9ddb125c77653879726378a87ed0fd1e494e169088b32a70700e47f95091972a378a7e3c1651f8d424e84990911b053f4e2278fd29def268477b899ea46b059491a51cba3964c129c0cd6526094656403871b080e46529bfc8a725dd4df66ff9018a6f72ccc9bccb4925c94dde5bb9056a4db1564936537596264dc290dd059243535965258a531c0a35929b9cb85172d3c4e7898fc8a6e33cec7a69326a06312649b24dfb9496403495192d31e6d4c9692882bd26493b8e1dc8ee2a5db122c97652cb94ea29dc79492caa48702ec14a9242a04f409c6fd4dd19ba237ea814d0272051381e6e890289d033a0470352e1a5c240c29b7d2e116e14b969708b6e9b7736ec972501fa03e4b92707ca991c1d4b8e51892e2a3cf479c403524da49a204a810d021101d47968f2880e9d6b3ad440852eb8d324baa96fd2df101146fe63b8c73237d3f4667b8cf91fa14cae995880ea6db4af440352c19b6e4b028b5c62f22d5453e8a7880aa6d715ac3a2851121294cf699e92ce9e7b00e408681a3009a3e8a805d00b1e794da61b883731c394d9e0d18f1aa6cb1c3489752f9a2ee4be440e5197821a465a9b1c0911b013c8e288919a9fff01ec7ff50b1900e3f6c8588f229b97372c5fc519b901a11a48cd5361972e2ddc5c14fcf84de3f3a9afce1d02014d7604880fc9af701fc6bd4f379e6e3cf29adc37306e2361298bd31717ed4d663c78bf8a607419c5cb9302a5ab046496a525f94fe404a99ed33d24bd4c969928eae9c1b2ddc5bf500fa01e38328cad195100d4d5e40685110ab63fb29aacd0b1b054d4e6a887769fa71bac7e952719de23812805ce0b1dde402a926d24d24e1447e3b8911ea6a33e744188f9e9c07380c97152e7968e4b9a995c4890bae4caa9a7cdab1f014d3670e91f4a67b4cf453f534b863a0a829a4c98b1bfd4d1e4d0811b133d4d161a98857069940869149020a687) (q (ReplayFast.packedGroup 6 0x391c5f592cb1e8239541e5837d070a2c4c1c18389173e2f748d58105192608e40888ccb1dc20d34981812916c23d5436186bd201249ea965c38507020e0c5898b1b1e4220341e683d5275e2f744098f750e9a1d2c8d78b9f166a40ac9708b771eb240cc83383d31516300c9654e13872a0f3440983d5101a0f2c9d78e232566462c403856f065e016434b86171a7a37ac95c812f1c26332c6498c6b1caa3acc7a0920f063a3b5c9338d849c270f34409880d07aa15bc6f58807072a4ebc02c8e230556334c6498c6b1caa3d049338e129e83203440986971a7a38ec36e86b50d66199433790ca9c8f0f34409880d07aa15bc6f58f750e9a1d2c8d78b9f22c6201c1e98a8b18064ebc5ee832f00b236dc7118771259609cc1ad834d025e387408091f51b56395472352cb901a0f34409869707aa34f47ac8b7716260cbc02c8c23072a0aac9da92cb16c24b945c18b9723fa46d47a08bdf23da2e4c5bf8b6b26e24a8c1e58f28a7c31c6c20993e10bfa35829f0c48b0b9242648b18d391f1535866b08656a5971ae436186bd219619b433786e09e533ca496553c1879a204c24a93c10aee454486f53c1892612541e683d51e693ca61598f289e6b204c7168f0699b30dac1b89176a4ab49541a54c6b821e044470e9253825e0d2c1a683731a55324e8d591f5047204440868e1d025e0d2c1a68ce71a55331e17982ea99cf0dcc6738ce506e238746638d849bd338b49255267a3e2483c7594de5a18e3792877d0ef1c6d4d3e3a68f9a9d670164759934f0201461630b8e3aa7ab36ac9ea4e35810238d29e1c135278548762eb856f2439326695b81b71dfd325e75b90329caf117c36d518982c241c40ce4f2994ea29dc79492bb041a0ad48c452ef8b964bba955d0f724ca361a9e7d099279d34761218f6c9e930a7414f8f48a16b4ed433790b4a1d745a49948a131435461e9079186a7771acc35a90ca9c2f1f4470b52f1900e12242e48e9d100e17249784e238526388a804d0091d09397640985650fa23dfa8f4ceaf23d2361297ad2d5275146e61a383451d914f7e85787330c2e119435b86e2a2db06e48b64cc781023fc2967cd811d9e45b28fdc71b08263a126fec5c91bf948762e4921ca733201c8b18efe9c47388c8af839523160e24439939923f601647118dad259e090c1ca8cad1eda462c1e683d510e62c4c4098697240e331c19793df23724bd29ccc8070e36104c74252cf872a388c8c583cd1b5a47ec02c83d51d1221cc589898b1bfe407480f8df51426286c9e68a59204a204c34b92071496294c5378f4f20520cf45fb93db13fa2f741c48c030a563d645bb8c2322be20348a18d3d259e1c6c20992ed0cae358484c52cf900e25dc88d8df11c5a4b3c707916727322034233856f0d2e1dc43b78e5d0dba1694924539997d64e648c1832f195a02d49dd53998b5e1264545930516363c8459a939920564b848195399973e419c82090071d023d8c6f08bfb17de46d48fe8b9717064b945b082d505b24a6269ec8130ade3dfa8fdc3cd102647ec34b90dea3f70f541e68e230a5214ac40986971efe3c1c3a58e2d245242bc35b873323f5388e7118d3d273243ac40383d50b9212241e98d1d1e854e66121805904b60cbc9ae91b09983458c8434d1d900e1c6c2618f6a99b74ee46c080571c9137f68b18fd4a10306b46c251579b5608ec73d50eb9c460f3469e83d504b621cc13088130d2e481c1ca90eb22da455c02c824320d646e46c080911d86043470e8eaf276e390c2b78deaa1d706ec8755157a2ae34f41e688131c460f5412d90811d9e45b46c08d8b092a38b47838e7f10261a5c87051579a7a388c1e683d510261a5c903826107a6096c8408ecf22da42ac6c0807b22ae1a5c86f5157a762347c2e48f5f22ae3aba977c71925dd32563088fd09c4734f41e688130d2e457c1ca8e23100e172438d841318fa4f6c64a88070e3617247b5848907a6134c26b84d91bfa176c26084b90dbe336c68e4c95879a204c197824300b20e541ea84130b920f4c9eb8c9522be363c6608e7f276a4e6264ad35d27b21c6c8af8e84a73318bc94453d790263f54783848d1c59388e1ea8b131a7a0f3440986971c46481c663870d0486016434b915f072a0cbc8d593df27ae39549ae861927b21b743759398998f262c6ff824300b20e541e983c9079602d41978a8b23e646ac6638ebd232e4eec09a8111021e3abc0978c95075a0cfc9559176992b407480f8df51496295c8128e071dde395498b8b9f1d122f7440986971eb22ddc61193b7256e06e40f581e91e0e32545308c0327b62d8453689fd15063c9c99792a122ce4c1458d8f21166a4b948158b831d6e40e45cb906723fa46d482190071d023d8c6f08bfb17de2fac674926b0ede34ac72b86dca40f204c2b29206a55706ac7d550eba7720dfa68cc1ab252b06a440e4e23879a204c34b8e2321bf45ac8708e7e9a3b1c6c20986551e063a7468e9216a6072c6c7908b3525ca40ac5c192e120724c0a711c3cd07aa204c783874d0e6645ac74b84651c59461e9179186a4f3058493c4c9585aa0b6412e92c9a1560c4a744c8130d2e3a2266dc6e90f461e7c40f52ef8fd61f247c44e9b903a494411581da996f32dc0ea4d3d879a204c1ca880d0ade34f43f88e9b25de3a6c12d839519b602bc9dc905c99b7) (ReplayFast.packedGroup 6 0x2e348f190baa7f30f4c40752d18b924b449fc544d8aca1f3c7c25109a2b24422a25c81104ca41baa24c2591fc945d61a1812d0682467c6519174a88f20242819134a88b0cbc02c8c9ca17342e47335443a0ca50f46c0505b8216416aa20c08503b150fe04281d4a87b0954916543b910e196a8bcc811075e0bdc8bc543988c21b6a711c1a31c4550de12e834ca86b20441d482c31fc950ce11c81151f2950c670e820722ed3d0e7a1889b1b7150be404822f026244744318fa0a85b218c7d4542b9b6e123c189542986364a62a10d4211025509e08984d09e0b3c144065425901e1fc42b291a52515508e40987f10d4a508669e88b32285507e83088129f0f15943e78f86a83b485c406541b8e4e185c35290cea7274e4c4095419901a43142ac8feaa82f2e1481c90672082401c7408f631bc22fec5f791b523fa50567068b98a8270ee41d48f84995f3fdc70f8fd9210a448c7f251419b5608fc121880f2282474a65cccab03aa32e46578e6aa8231bc437c881ea1fb382c87e92a2a69f14a49a7540f9eb22d8aa06cd8504c2392a7d9c807007604347d94f3f9e7e4c12a05cd652546451c87f54098e4e3a1a8d4d1a9020d501e5ca91ec996742147f24cab995632cc73554059dfe201aa01cedb0eea35dc3d3881ea64b07fc9925401901636148388caf1f594c96100932505760afc6c253ff86be3e4a9c1d3831b094ff640590711b0a04dc7d653fb9d3e19ea9fcd0831b094fde403819f20e238749fac08322a54fce09a9188a7df067c9f753f1872a0a1c89553ef826a34129f6c39527b538ce2ec8e329ceb202c0b083951ce94fae11481dc9ac30e546b053e9872244aa764c22f1d5e47a40958ec8a7cf04c476c503f8c5a40fa68ec80b072a016468e53cda03a202c5098a1b27994f96529915514de43a29f1c1ad101535869e093db10113ca64048387026241c40b09350a4cf36047b980551939434e6748d851d5e434a6aec3ad1ab94cf651290ff0316327279fce01203a286c9948a551e7e4cf47784fa59f4a2022890cde122413b5e1ea83cd1e0d402620987a10a8d4816346920499271bf488a4f3794c23cda6e5cdcb17ed3d06399845f0dc54ce60489338a6a34d4440453a5831e4e927bbc0d101a63dda965c331065a489a723cd8120ca49ea9d7c26320e13c864c5911b202d337e403871b18f94e0667490e2a16b0e4473053038e6a395425d80b5022647d29cbcb13272d4a8697e879aa2430f5489053e188b636f2891c31f224543fe5128a27101643fc84051859caa132c07e52018b8e0ed4042920f0b92480290bc8130ade3e0a9aeccab19663eb2851c809241e04c47bb53d78ade3e0a635c0591d663af48a04f4f80b2460c19781009c4706cc781511da23a202273ac1a300a239d2924c617244541767b78812a027185c399867aa5a70e4c7b2500f8586491a915c807010e08bc9154d6592ee201c4c5911b1bf53bc6700901d14364ca480c8ef11aca292c806900f25a6404a9e0c293079a204c9e083d50d2e39729dad0992765437e097836706994f069e090df276a36b444b905d00b20f341ea881323060cbc8d58e55102614a429591510c2e438436e90991cfe492282ec80724e6112c84c871b08260e5482e93d91ca14ed69da88070b920f34409869721be0cbc1ea93c123060164711839524e6104c38d844b089e3fdc7a78c6b101a0f4c9eb8f7921c243547b290a326ba344433b9217230a365472a80fd01fe0c2c7e792f498d70f4c8ef4f4f87120e141c38e9d1e06346c6c386031d094ed686f83d5079a204c9e09183065e01648d58e550d2e185c36e918510261a5c87086770cde425c8518f35249349247bf53df8c5a4d9286fc3cd10261a5c86f83cd27820f549ef4e3ba2d6360a9efc8130d2e3dfc9ef916b1e6942c60999186a7774edc8f4518d82624632709c12f03a94f066db83cd10260f547118395278201641978e1304863a249dd8db7278201647098617079a204c34b832f048603f472a86dd1d7a0f541c48385070e42c41ca83d5079a4f044098db700b2384c34b832f048603f472a86171c761b741c48385276a2c4c5258df7131637fc80e901f14ae40941c389fd1e4e294c5378f4f20520e0c1c08701173e3a245ee8f59193a2ddc75e916d1846388c88d83d3232e2a2c98b932f22ce31ac5f58c0327c215bc2bc8a6125424c149818b610d723d5485a8f7ca7c32c4c5258dff203a407c52b89fd1e4e294c5378f4f265e459c6fb90252052308c7838f7f27c21ae44bb8b6122664e0498150b1900e1724245848d27c2104c38d8f351efa16ac35b86b91d3a42c29ddd18b07a64eec9598059065e3af466f8ccb1c3a04bc1b6837306960ecc1e5917699bf0cbc02c83950556337c6698e1d06e60f241e59176a777201c2e4848b091a4f5c73f8d8f26ba3d9285acd891c5931ae1e5827322ee0eb463553b590264ed485a90e10cde102473f93bb1efd384e9e08db7079a204c1ea880d1eea1d343a591631c260f3440983d5101a3dd41e98a8b14964f044c58dff203a407c52b8a5f14da0e549ed89fd1e4e43a4997874d0e96458c4bb8807223644cc6b2930524220e145898b1b1e4237dc8129027166a40ac9708383070238248d78b9f18064ebc5ee856f065e01646db8c231c462ddc7ac86970c2e34f46f5903320ce))) (q (q (ReplayFast.packedGroup 6 0x39148028f9b1b0220240998ed8a84b2044a12906e9aa3350c6a88edaa84f201ca138fde9d8342147604fed9fda1d44a1d54b387aa0f4c6dc4eed8c5a3bb2a58d0db1b0952be5368a829fe3045c1778ff0a95b4d1c9855333964e3d34999521da13248726f3d2651bcd52ae22984b4a9273c04a4954a98ade3e12a53c3b9259a3f92a52d03b2755431e20e90c6a90f521c40954938b8e524a68fcd1f1011345668a8684a6771d0499d54a3826604947c54d45901a175c2348d44a20b175c88254a184aa3f3aa4fcb8b05e22e32a4ec7ab0efd526e409857724dd52663d58dce9c8707fc7215497a8222e32968d2d125793b7e40481311dbd3f463a586131fa152561dc83a51efd524e226936ca26b202484c87a10a1644d2958c04d256152468f090f7261243faa47c1af103952361dc83a31f09522e40883ab05ee3f129b2cc2326c95226406856f2335511e4048529288d521671694869a3f104c7c5543584ae3f3a978c807101217242098cdf0e3647ec728860321324bc28aec12922b947e630b87a90efd353e12181411cd535266a48d4f0b054f469e891f927a208247da51f99f6a082c6c2533784c64cdaa0dc8a50cb1412e2859480a76b4ed44074f8f912e3e3a6bac67b1aea1a0a7a5c80b02e2014c9ee4d299fde34a47a54e3386be2faa92dc3b9076a0e94408869d1efd4ab665d92aca1cf118437586e29bcf43dc6f390fea2ef0cc48bb5369a6d245da7a1cf7b1b2242ea830d061102545d6716926ea5af0a6c96b5061a0c21f3c7c252fb86364fd27dcc079011a3ee288bc29b222d3ed61c7839310394aa619683152539431e3468e30a643067c09681869db3097476c513d87720e847c2542f93424bd44cf51319016057c12180531ed13cbe1318da51f8936a620d8da8a6334c6479754879efa22747c1536596d6505a84bd1ed26ef4ddc5ca4ea99d520f4c4074ea99d52425c9b283d3290d4d9631c87f109364d9435291310e223aa484b88071022185c3938d89010e0ed4a1780b5101644f416182c1060a385471492472642461472a8565218e04a4954513d8c721fc4352849b22621c4440393651d5220441da8087212e1c4c30b87271b1244f483791a704ba4c840438cf319de33c405a8fb51b524bec20d880b22ea36ac11f91831e86439aa17ccf319de33c48b592fb10123d841c3942f1015439e8738808a2eb02d48d48e1d1b2a349c370542584ba4b3a754c6390c2e1c9c6798cef2132342c405880902c242a41c38f64a12f18e424d8e9f212e20243f886a522621c44403936510221c4c6d48f6106223aa284bc52b212d521e3f886a5093644c438888070c724d94389880b0c2e1c9c3a0948722d614ac84b80b5230650943d3868b0d0a0cbc07e8e550db150963f886a5093644c43888807083e02d4685863926ca2044385870f0e26202c30b87271b1233cc6779425230646a404383b5021604348ba86a50c2e1c9c37086a50c2e1c9c3f887410f6635e47ea920d24b61f64719904b283647e28bad1750f6a50d468f8263197236128bac3b50e22201c0438f7f1a7a4adc40693b722da387470a91a6a90f201c4088d8910120e1c0b08f6528fa0e4c1c780b5290e45d41d89484a2eb20440868e1d04c60d4c1a5927f1c2a45d2a43c807010e454aa42c3ab22ed47e66ef86d89c7f203c4338e3ea6ff1184375869726fe47e2a2acd8519d25152a41d2451b95520640490991f1548ee7fb8d2d247550ce1059432a8ff4f044044da38f52368a81fc72f207d4fd64038e1d27ea36126d1c7391b4544a64058391225150eea1d865ea1cf08bc873547d901204b40cf9350a8f7444c6c05441876a5102a3cd26b10e6437aa3bcfd51fae202c6d580591b9e36b40b18808a13b18bc84e50e59dde439440654758912113c38d84d30826172425a4deb874a37ac40954739c5638c2a38c735054e398aa04ce55281151be658935d069136ee6dd8a25203e45a44ff89fd10d2289a6ebc807082e375a968c5c725a14f4e29493d29e27153c78952f1a5e2202297ac4db25e9336e66d880aa0631a6481852bda57a201a79fc32f0e6a185c7314de999e237a2723d3b91c8d37c66f88f3e9bfb37f44074f9999ee3e62a2bc72728ad4d3e2bb934ea7bb4f7440553efa7de202a851c5c9214549e61c89278a7674ecc40753c3a786202a9efc69527bd39ee73d880ea7130a2c9c44fd39fa62042936c5d724d93d0e7a1880e9d733ae440951859b564612977c7a325dd477e8ef880ea2cb0f548b253b1a762203a870c69f21c13ffe0dd8ffea2330a5c88c52ed8d324bb285dd0bb17153bce6798cf91de6204aa36cc7318de43fa8f3cc7918ea43fa712ce25241e479a884c35122123e729b2c69526c937060988dc0a8d711149f04dc1871a370273bc8131cee39f26f1cde317262e547ac8b6320ad5126a248810a8d31d047be53d7a7ae204aa0ecd951ef54c869908ecf2839519e40882651df54a2e4079099251547a640880871fca3f0465a8ccf23d151961da825d27cd499e1979266a8c70f4c4075461852650a2a2fc68d1f954d5669d9354a8bb185c854545b8aaa3c0aa2cc319062a489aa2bc735016a4a72a2ac2632689514e3228e2b0c7e34b2a28d2e91fbd3e5e1dd8f96a89f07fc0cf8faaa46f4bf491b8d84a58f04c41da922f258d50fe100943ea177) (ReplayFast.packedGroup 6 0x47b2ab3d26b250d33967df919f1f86201c84287210b8e3f7270bce171021338e6718ce5268955962e29186a9eb02c4a7a547d90120e1ca3e5563a3c243faab0d51314964f92aafcb1b21d152ae2e394aaaabb08bc0988387238b05848e24fdb900e47442268fdaaa6b54d4408555b8c261aa4aac5493a926201aaacc7332205555e388912e996f2c7479d53779c164e5a7a8c3871ea1486690c9376997b32f465b522d9b023854916505f8bfe417a979c80d25e63c12aaac17310153ad638d8eb4a10720240b0838b2105554e4098e6d2841450e40986a9228555469d1954725c1553e244908710155536408922728b20bbc7e0554ba6fa4c4a89dc1ff227555269bc92e52a8f47745975545865e465aaa1d0af1e69371610383731b8955061e4881ca7ab3fac9ea8fe8aa7f20243d08d1eaa7b33d467b85791bf954ee1c392b2a14717244048387214554e6907822f1fb9380670092e314264062a16d42d101554de509937ca0071d041e68812a8b71044a2d54a3a946400a980d2a321fe4c4aa0bd27125064c14a0aceef2a4d40e65c1903920ce50545bf941723fa2fdc5fc93010f3247b47a18b92aa6b0c6c8375533a65236c46ff5301a4264c02a98ce6d290d4cfe99f8806aa5f4c4c6d88e08aa5b41c46c281ad1f1948ce1da9232aa574284404547fa7e251fa825c8090f42412a78ed1630b923c72a94ce0522a9367e6cf86f70de6361a911c7332445412e204904aa3431a9c8d0552794be4c4a8c4c391231154964068a611dde29a49d655238aca0f341ea90609bff37fc9718a1326f94c8e4fe937ca9bb404498a94dd13f953066fb94c0aa3f37d470290252a26547a936cdf51c0a40948aa951ea00b159c8024f33aa363cca972cb4b25c94dbe5a5936ea5c32d2c970502b96924dba908d2112055545e9088b34a2cf459c81550e9a2ce2cd2707ca811c1d4c1654093049b7736ec52b53cd9b76296280fd01f14ad381680f8a589beb407c6fa5133a2663812704d1331c1140468998a549c033804808501d9c0240726ffcdff202150160619404a90b52144094c838e6a320a8bad17510253cbe7978810a06318b48185341a682203a93ac38524e946ce8d9880aa9a353444055469a8d2204a76dcedb1025390e721880c9a9f353c405544da89a204aa53c7cd294d45760dc915ca0b7416c4034de98ae637a2800c699200135ee05f8d7a99f333cc67c527da4fa204aa5fc7ab297d3a863508ea0a7fb4ff4405506988c615b483452d781824b5aa38c7ab28e144be316912ea68312348c953938e824e4a825c8090b8a412aa86ca8b142636ec4068a5f2a1a4d046e893cd21d154767018a131b765474a8b926d2645473e35591ceaa4345b4a8c54c1a04a5302a8fd32f1ba15306a608dd0a1d343a4997551d94b24552a8dcdff203954664088e15289549b66ff8e01131649b44bb551794b229549615515901a298477794aeaa27203452f8f5b295d54462ac8cf50a52140c6f4550f9cda450a874ca5914da43a2a86ca5f101a37d481190251eb6292c52b4f8f9f1e2022a85c6170dc1542684c93db1011541e1dc83a51d7132266448d84a73f483c11393b0a80b02d46db9404a01b40349cf4d7b858a35eaa82c3d307aa474aa5ec24329793e367c68808aa071eac1c88e5ea6730cbc99c4d479a8e4b62a80c79921814d5e40693570af6492aa7fce69103e1e9c34254fda2da391a79bc7ab29d2202a860cd15218146a6080873523514e7e9cf8f36a673016499c53af9012049c0ad927f275e4d427a9d1e1268e3d4c792527587120e1c93a8e84996332c41bc83670f561dfaa7dcfb51a563d92a7cd4f72211486682c92189e2b43dc9328f14a9ef33441a554f59b0a38740248ebca9e70f341ea8e5ca9e336ac11d90a0a9df0bec7e250d7901606cc86b54ed942636ec6fa8e0314b24094405880712ee38049918a5525864cbc813902f25c22d24599916720e62c4a86bc80b0486435a7ccc8130d2e3ae267cccf91cda3e62a75cf0302660e241a554e9870e05847b251c7825e3abc8e3537796c641649bb4d159a2a19eaa73c29904ae48b2a72c81329c7203c2449136a9c3201c2098d2ca11f20342ac85d7211d537e6d68e48a9bb43d440554db87223d92934c08724d153660c5818901f932266448c911d79414e3568812a5cf4c9c97391dd20a5535e95194d5a8da4994985544b90220c84a25517f901601641cc917e9d5b3ab46c04f2790261aaca104ea18aea3a829a4d3491e4d320e23486da9df7204403f8efa9f230ee41d18eb89f1f3e3c7c84c8d991a320c73554d385e60bb491354d180b23a3a9fec16118f231d4638839127f936a62018da8a99f38b440954cd8b42081440654cb90261a5c903542da85a373aa64c2611b09531e086803901d13f3670185c929893c264088f091f9a457c748529999864a62a62c3d3101d530e2bc9068a4af042c92b54c1a7ca4cba7a0c6eb1e8146ce0b091b2a97f3a7c1548e62a97b52dc9fd91aaa97718548e0541da83a42ea816c809080a4522a4bd4971715468630b91a0a663067c0959330a05740ac81691dd16653e8e3478fa2a033380480c54b988d21ccc26854b780b20cbc8d5541b87160dfa8bfc80b028245fa902d2050d1a103ca0d54b594364ca276dc74124dd3b661da93b69f37176486250059b1a)) (q (ReplayFast.packedGroup 6 0x2c6c9158b12a7974f2c7005259a4b243fa71bcb1326ea3cec9b7527da14e46146da55299ef647ba9d4c80d0ab211842cd93d4a343119c8d04d998b7e174c2cb8d98a5eb4c5450990169f7b402c9cb52bd8bfa458aaa5c80913fa43dcaa54cd3879a334c6534fab825a3eaa69dc8130e8239b47c35271a4e255a2685d58d0b8e0f541e688130aca21dca828ca71a16122ca428d3b0d521eaca8453c7a5ce2daaa99ca1b2a65489e3a78755287532ce3298cb2a927340ca494fef8b5a3bcc84c50c5a18a3fba9a9ce9f1b4e39aa6a3d4e91e6e38b46a395029a87350c9a954598f560e543424cd38aca204aab5ca612ad620329a2d0111b624c52653c3d507a63f5a69fc1a3246d4fce9f98d84aaff4c54a92558dab1a15941e68812ab0329a4ab44cb39022194418b826519663f72724c0b52add55ce7b993391b0156361ea83cd102621dcac685a51a1655cc72491cf24f23cdc69d4e49aae60f341ea8dab1d3e204cac695552996204468585a507960f2443b83d32aae2e7c7a68b770b8e20347248f690c2e55c41c395812afe34fc71693db1e6e39b42248e991d7e0e3c6538263266e4d143bb8cd506e2334c6d38e6b28b2489c96593c7257a3ef2653ce551b56329c18380b501fe4bd49b64ca79b5646a48c28e1d06064db465393a8aaff36acaaa8e9f101a3924685881329962044ab8958118062f745f58a8b2afe546c5098a1b2a6654a49978f6924da298487a8b631846491c93e95310d5614a471b8d3b13fe068c33c937d21762c9c98a902f14d23adcabb9033270a419c9bc8b8320722e5c5b591fd264e46d45978bef1636411c589912104ca0c5ca558bfaa11b35ec96754ab99464c5aab9c3cd1026563468585a507aa0f4c4048f792ae636ac74f83cd10265634aaa83d51a1616941e988091ef239b47bf94ab299620448468c0317ba284cabf89fd26fa104c5b18a8b07960f2443b9557173e308c7a68b772a36286ca9985c7101a2984a94926d29be4cbc5f58617290a112474c8ebf28d6395483192ad1caa20441e583c91b56171c1bd83811eda32b46438307061602d47b980ff26da097497f92f505e63392643ce5510220f2c6d591a9230a321c65f873506060cb43708ca71a560be46c2826319c94ab68c58395071e2c9c8178eb7255a0c1c05a80ff12ea34446479491291e3c6c53490332ad246da956ce5510220f2c1e48dab235246146438cbf0e6a0c0c19686e1194e207417c8ce504c64ab46558d84a0c7185c5f58b6310220f4c545957f1426546c50d95331b563a7c51290631cd638e474793151b4e04d409d8777164e29a481795691d6e4e149bc903916d64c9c5978b1b1626099418b8f450f321e5c8c78d871946387c70a4cab9956399aac6c3d507960f2443b83d3079a204c6d585c71d3e4594ac68fd5091a122ca918e450ba61764a65957502c20e1c71b92790346067c40888130c2e521471695310d5a3e14a46924b1dd214443e594030266366c91b9227193a329c17b82fd26ae3a4c72a8ca1020d55d672283cd07aa0f4c2e38fd5091a122c4048d69902638b4a8895309c8b0f3440983d507a6171c7ea958d10ee36ac74f880d1c8a0e4493c81411ad255d48a783d51e9638544048e4906fa204c1e985c71faa1234245952322ca3e14a4687d1194e4a1c7c681330a060d2c7368c9522c5391640683cd10260f541e985c71faa123424595232b1a45941e583c91b563a7ca428f351c5a1ab4408913d1c8a05841c38e37194e41c413194d31f7e51641b892b29c8b0f3440983d507a6171c7ea848d091638b47c287c51de654c430b95232b1a36ac74f8809288e104c3cf8e450a0643346d38fe71e2e39ac6a98ddb0366108c212904f209241342f18ff91afe47e46ef8d931a064a82abac813091a122c7165287a786435c9434ca7811e327408382fd194d38de7358e371b4e540a653cca72ae934ee40994851cbe34ec7364e1796c64de26a4d15f04ca50ea6efcd871bbe35bc36d4d6990221c6c22988090826171c3e886971ad217f46a48e171a26343c7c6850322c5352640485091a923f9a6bed32726dd52ae40988090b8e52ac3e785a71a1614a47368f7ea2c3171c3f587cb22c1367e30b94ff0f8a16746cf8ed51afa50e46c35557891e555aac9c8110d2e385aaabc7f12aad56466c294351ee5563e6db80c31fa956361e993b0ab170a2483e5583ab063dea892d3852249562687b8f24ab0f2c6cabd5491a62a5244808548f97162e34a0e82f905e2523aab5d3152ad5561698a92709e1f3c3c84455838a96525a70fd06b1a23344470f5581a57e523469f8e6caaff13344c5557d82820e64a16557baa2e5522abcc5091f1952965fb8bf926b23b1c3ca94a4aaef2a2cab4557599423a4aab9c8132a62473c71652bda57a4acc97a837125fd3dd67168f749e2f344c40490991e2d46de8339385236d52ae404850b2a7d343e6888d0f295546de8209379236d387e6878e1eaae3204c3a0944ca12b1d1484a54198e621c94a0c556f811e042c0834e5b8e22396c776505f8c56417aaabc6a52aad55b606a80d91ebd33a667492b29e3b33c46798f1c991332746445051a0a21f6a972c80d14c23bbc9485245a48a3b1c2768dcaa24b4de489292e4a3933bbc8e451b7970646dc890556b94d255a67779282a3db292ca0b5219a432) (ReplayFast.packedGroup 6 0x1d2c7f751c3a38645f2a8fc3cd07aa532c4088b771316546c88d80b516c60f4c545887707920f2c6018b9f20062f7459386172a3e2c9c1e6880d07aa532c4088b771316546c88d831b16c6204c1e98a8b0ab2300c5cf900317ba5444509950d1a1a2c4c7a6902f1d6e4f24398872528ae0b1416382c1248e3dfc9dc87cb0f8a431463f9359296a3814a89932f26f642cc33090d508ce36d45b593331636472c97a8d7512ed36d640685591b6a40dc83383cd07aa21dc6018ddf16fe2fac81190b50ee21d9488f91fd1fd246d47cd91211b3a2fec6cd9280a1670f34406855907aa532c408831b20062f745cf8c0307a6343458993c928ae491c398872510260b1c7bf90c50f8a1f2c39a8617016a21dc1e483cb2166429c81c838727b6445c1c78f55024e49fc73392f726d238ac8a98d0b21b1429e1e6880d07aa532c40888130ab20c6c8018bdd173e300c1e98d0d16264f24a2b82c71efe1f1439892470f9642cc5bb8b63164e54347a6902f1d6e2a2c4c5951b14261c9463f94b51c0a544c997937b206e419c9ac90c5058a0b049dc8735016a0f241e589fd26fa4c548e590a7163638ac99990d916d63a7c6ef8b7f17d6408ca6d91fd070246d48908bfb1ff22f7c97c91eeaa3f20244ff90f5207237fc5f58f4d1c0a547c81795131d6e4cbc790873506060cb4770900310120e1c0b083cd07aa532c40888770792099401f8fa527b63ed41d58ce3233d3b869bd8f371cc6342c4bb92fb25ea472cabb933316d6377c5fb8f0d262e3b849b4822d1f6d3c864049117070e058405a8f55024e4f6c9a88e67071e4da49d24d758916473a940d2811ff14be65c58b8d05e20be497c53c9901a532c5b18b272a1a3d348178eb71426171430b8b771316546c88d8813151615646cc852b0c5e464c9a08f81279234244bb85d91aea1a0c7318f210d123ccc6e18e0529ba3e14a8991cb0ebe1dac9978b1b208e2fe45f58e1e9b672dac6ef4d0d87a60f5440683cd299620441328d0d20d60f3440683d5299620441c280b5102621dc2ac87351eaa47547bf81291b6534362e28617102615646cc84090a56464c7c093c91a1217646868d750d061a3c344868d0c8e190c9c48dc31f123a746cf4d99902654446cc53598e4a1cc440693590ba6372a853c80d0ab236d423390a70bb2340467e8ec70b8a2c4c6018d69081214ac74e87a30712560c86191fd236a401c7408f631bc22fec9538ff917d62f7ca6d91ef02da2dfc5458f169c3f387c6ef50c58f9620343d38769218a370a859c617101a15642cd8461216644fc7f48dab0ba61da43b18e831cd21e7c74790d89b3335a42338e96a6073dec7639419a1864b8a862c5d3218949fe16b82d324fd4d66392880d0ab242cc9ac8ec71b9650642a793031b31343e82291b51d1a2faa689cbdf1ff1516e0b68dad276143be5938f4d205d358e6b18d869bcb01649d488090b8a31ac7c08de501e24614a6890ef1ac6516c6c3529597162e3485d82f905e24a52881c6112205487e58993e514a64cbc9bd90371bbe419c5b590412666401c58d8e81243e49c2950c5c51dea124c9da521f9ec651b48f38de12176487aa91cb132a45377e81b8b7f20ce408c971d04123fa401c95392c59d022fecabccde11ec5560e4048f7b2b0655e2865c6bf0d8a432a80ad015172a4b126f9cb931be53cce79992e2a087286c9715213a426410a6bfd21317e146d68da90429ff346d45f8504d970a2e6281bcb83206d408e5c18b989beb37d48114df79bee408a812cdf52049401e61190069d97308c7654f6398463d8a7abc7351b563d5a824d0851b79413e3f88812a94b529440354a38372528a9fdd1f327f53fbe2d58feea97752ec6c151c798e2471a7bacf751025543ea8788129bb71eac1bf5531aa62204aabad575101d4f262ac93c8a92337fca48557daafa202aa2dd45b10113ad675a8810a09733bc825553daa7a203a8dec48d2379562e160958a9e3b3c744035425879a204a98cd319101944ce80891329bd333d46f45125a24a411a808ce0120214fee904956f0e6a4fea7ffcfff28493c5e8e59522a4931ccc92452458bae12249224c95821a4a1e02691a8a6af0cb47da4ec39d8647d474f8f3e9b372e2c5c68f7b0df23202994cf332651500e75b9034a4970a941518312ab073dec2a495829a572c4c695500387aa0f3440985650f9e400c7c255758fde176c7eb4e458e66398a862c80d0ab24312a91cb1b1c3f4ccc5b554738e4e18b4a39518f88ce1b627a2c3d5079a55c2a2ecd0b28b9491620e84d52971520ea4184e724893a3e6ce855726a532ae1318cd906a546260269188a2430f346118c03224146f629591bca0ff41fc894537b96262c9c7a6937aa103360c84c84091c46420478151b792ee3c82688d11b13163c84a974d2b96364ccaac0c5d91cd14d161c294daa797407450d93cb202e4d14ac0500b9bce402a65fcde71be14dbea32908ca4b343dc9329258a927201c2448d012925551e815954726dd4bee63b8c7518de201c05a92fa99cb2684277899ea5ff4064ab54c8794264062823cb27270a411aa3dd0dd28f53db658e8b2f1ad54ab67a68f38a79316fc9e45063a9564152a66ca77299a29d2a55ccfb19fa49827c3c8130e823e1a823cf4d26f14e4e9c98812a0c3204c2b28f2720c140e61c894e8aaef))))) (q (q (q (ReplayFast.packedGroup 6 0x426e1e5909a9ff340dc5bf9067209a47f48da90071d023d8c6f08bfb1ff22f7c8f79407290f521ca0e4dcb900e372ca4187171fb13bee40882c51df5426e1e48387237e48d4a328131076a35ec84d8d8125ae4e04757808f010a50fc1148ff1217146b62798ed49e7b505c9419017275f4d1c95d545994964a8ca56900ca2ab2d8c6ef545da8ba204a864c4690e66144474b862f21914f369e69154a8bb1a5c7bf5419a08e50626efcb2716ee377a690c98b223644ca6c8cf7b1b222e2c8f182d11a41377e58d9047165e377c5b58f4d264d50668199418aaf3401cabc51eb944a289c8f590ff03623662682c137035a34126e9cdd31b0d36c66d88e00a57f36646c25563a626558ca97502b9e9a40aa6ccc2ed05e62072a43d06320ad4c065b1881123de501c5c58b8d23c6415c17a9301272d400e80194870d2a0f3440987f11cb9506683394189bb7162436c5545816a5512801d003290e20446ed88090c5a0584a3e83870c2e1c9c6cc87f10d4a159495f831b016a3d9481c911728ba516497d868f275e3cf470a93f5235a542a6ccc3cd1025376e6ed94871b3215941e68e6524dd36666ed8d99234a521c12180590d4a0cbca0491aaa34b0f4c6ed9487101a1a943f885651b3201641ca91a51b42460c7a3832f235639549ea83cd290a3dfc2be8dee9b431a943f884991b4136661e98d989b430f34a424d99a90e376c2b287f1234a3664121862d0e4e368435283cd0c2e5214a048f7f09321f147a3912f21421c2c184830f297a46ac3d587a91e6e3a7c9ec94ff1c62354c3208f8f0a1216049f094729b33521c6ed880d079a1c9c3f88ea91b314a565bb8ddea5c740d49b9903d25c54b1680392c4aaf355e474055598c2e55626d8cdb12969523ea478d9125294ca66ff8db12651376e1e68812a35b0bd48d65487a90e376c34b94f29bb70f344095487a90e0a4c6ed94f5284a39948634ddba7da2022732c74d0e9645ac87850c7a9ea50942b283d307aa0f3477990c70d564ed2863c3cd1f05521ea1294f50c2e521c40490c70e961d3479b8e45083e43c2863cb77200653d4a4390c710120e1c0b0942507a62a2c73286ab0d52376c736900329ea521c40888091c06284c7a6816128fa40e45f5838721ea27fc30b8b27284a15945b18c03173e2f7479b8d471c8a1dfc3ba83d5079a44f47a1841d1a164cdc9aa851112ee53b49cf951d203240cc852932f2ad6419c6c9904726053996a7a948710121ccc30b94251dca1b6473288090c2e18bc79b92dc9bb7185c3178ddb25b9399623290390c2e3cdc6a38e450efe107473250c7a84a0a6c3188809070e40e439986171022431c1638e15024e3cdc73395010efd431e40487330c62431c81c861721821aac79b92dd1ada351c7c88d871a4e395a860c631101240e439986170db2119479b92dd1a8e4302a43d4f5284a521c3a5874d22d643c2a43d4f5284a0f4ca4386ab0d520f549da5487879a0f54a434f9190220c6c749908500fa41946c68e6d1f22467c7e88d8308ca530a878c73321e23a5aa7ac3cd29ea0f54a6554f590ee400c40894f5101205841c383c91ffe4b4c1818f209fff53d44088809222e0c6c7ff951ea9eb204418d83cd1026159405a900329ea05841c3911707923b0c1638e1525a63634093927f07a653a473383d506060e3c9b4924723ea454c3a58e5522c63afc77f4ec3902253d42e2831b10ee0f344098565016a0c4c1e983d51d861aac35490991faa4d4c7168f371a123cfa9a9c0b510ee20441ea83cd10261594a7a831b0626400c1c381612072185ca8f8243227a3cdc79f92d90eea3a7c9a9956f1ed205d469f4ec3816a21dc1ea83cb0636515c189900307920e1c81c83cd10261594a8f8e87257e395479b94e91e7e3b0c1c78d0b19563874a18936927ee04d47d554f590220c6c43b83cd1026159430b951f048602d480194f506061714408831b10ee0f34409951f048602d464a86ab0d5242647ff95351b1205c4029911304c639b4ab78d850a064f0c7c64c95816a20441ea83c90e6a0c6c1e688130aca185ca8f82432006325495f86e1010e3ffc7498f2f00a60bec17c8d85235245dc097838106da399aa7ac31324120f2c1e483d5058e0b0416292bf2772021c8b692cf1c8e014c7b391a91caa044408780cf0dba3cbca7a9253238e0b440f48dc529f5547e6018b9f20062f74406855907a621dc1ea83cd1516532c4088b632a3e423c6a2919b26564984509950d12ee40749d9880913fe380c87a903902c24064702931517d651f4a8991cb1e864cbcabb93ed164e185c8178eb7208e40d4999906716d64dcc8fe92a7208a401c7408f631bc22fec5fc8ec70ece4a82a8fc3cd101a0f54a658b6307a6400c1e583c910ee2044a8f832f1e425434a3082c505824ee42ac924723622c4c545898b2a36204c9f689fd1bfe3814a89932f22ce3adc1ca837f0712284c9be805927520b1c7bf87c50f96171405a927d16ee446c52f8c03173e2f747158de50cee1cc4392935918fe4c548e59587163640dc8338e0b0e964ee440892bf00b20cbc1ca80b506361dc48e18dab1b92461408093bd1c8e4e340668f2e9c172fac9818ddf082232045b58fcb26e2044c70589770cde196424f8f4e9bcb0e54409880d0ab236642958de4a543107472253b3902644dc9d992a10926) (q (ReplayFast.packedGroup 6 0x450486685390ba63cb481d8e851d4e457c792834928de405c88683772626505c8dd92a31a56418a79ec811275e5194405816107aa43d45b194c517d63d345898975203a292c710901f100e397c5938f3d07a645b46bd908d15163dcc7238d8900a64b5c7038b77205e555c30b8eb7173e0f346018e0f100e555c5cf8f4d164e25d480e8a4b1c422c4c5458e07205e3adc405824302620ed45ee901f0b923de40bc8e6d258e50fc8d49085262e4db4277941d2066419c82090071d023d8c6f08bfb254e47f4861937b265e4f945098db09c1f27fc7008a5327ca4cbc9bd8db31a56321c9384f3d96c6397c79e89ff1c1e4deca628a5f07aa201caab8b9f079a0f4c5458c031b972d8c6f78d2b1e9a2c9c5898975203a292c710880b295e40a48178eb716ee36ca79ec3cd14be292c4058975203a201c1ea94c5101a284c6d88a5314d2300c2e4841316c63d3472f8b2716263884a579029205e3adc2b793af070e43d40988811076a262c5f58bdd2aae2e7c1e98ca71516475c8ef85d9265e14d41a5915f04c63a1479e871f1b96455272fd3af10160a4c1ca93daa75f2d8c5898975203a292c710901f13fa38049f2902914a64ebca9291671d6e20347778a61100e5314aab8b9f16ee300c1ea898b17d62f741e98a8b1bde2c6cac3903720ce0f346d99375254638244d0899f19ca13a49818a132a954ebe403880b298a555c5cf8b77162625d480e8a4b1c42407c4fe8e0127ca40a44048c030b9220445b183d513162fac7a68bdd0ade4ebc72f848d09160f3473e8e2d1cda3fbc5098ee90a224064a818cbf1b6e090c02c832f288a3acc07e927703de0df491092fc997f2c9c8178eb707a60f2c1e48a8b265e487c9bd8cbf17ed397e40593af22da20446bd94c50ade201caab8b9f16ee2c4c4ba901d1496388480f89fd1c024f948148809180617241da8b6307aa262c5f58f4d17ba421c50990191cbe4194121881100b20e5419783d329a232b493b80fd23b20c2c7b982ff191e09747e792671b09397e593902f1d6e0f341e983cb07922a2c997921f26f62fdc5fc8cbf9e1a36cc1bb935b0f2e32fc69553af901653142b788072aae2e7c30b8b77162625d480e8a4b1c42407c4fe8e0127ca40a44048c0316c60f5452f8e0f22ce3adc9d7848d09160f3473e8e2d14261ab47368fef1dd214446f490cd1cbe1ea43d38ef1100e4504245848d1b6e15bcaab85c90826016419786750ce219e433480fd253a541472a87210ba61b6c7f486591ade34cc3d185371b0e35c47e54ef1a6f636cc6958def1de22a2c2d48d28a75f2d8c5898975203a292c710901f13fa38049f290291c1e459c75b8a5f100e5314aab8b9f16ee300c1ea83cd275e201c1ea880b298a2024509856f210e2c4c4ba901d1496388480f89fd1c024f948148e0f22ce3adc52f9557173e300c2e4841313162fac5ee8059072a0a4c1e98a8b1ef2477c6f7852b1636561c73693bf206e36cc73e93d520ce4dd4a3593d91a963e7c87e53afa6f636cc6958def07a62a2a7cfd26526053bc64fe89752032292c7008a5314d220244c58ef128da499492c930b18ee558c92f4ef192ea40645258e0114a629a47785433834208a4a195367882e104c20793671f3d52be4c58975203a292c80f880727ca52bc9d79329299a4c22a7fca5f1bdd52f69dc9344a95b2ddc98ed125263944061c28ce89f4f01648a78f72a0eb477c4064e8b9d16375a9a6c059073251149a6915aa0db203c89b906d0ade175c83a8fa6a267292c4fe8e0114a620248998df9239936ce5ee903720ce2fac6d98b6b21862dfc88051cda506451c5259417250648068729258a7d707f49f54f9d902204c41da834b04c612248368ef51f3a4424042954d042648026f3cde71bf5326e63b8c7518de0ed4a208c9b026647329d7d01d1496407c9f294af275e4ca2778d3131de1383e525898b1bfe294c52f8a69101a25d480e901f27ca201c9d68e0f295a38226f7ca4b131637fc5298a6912ea37bc94193051b2e4aec9a38e089bdf37fc5298975100e29a49419305299a501a933c81124ce0b04651506396d62f7481a906717d64b8cabc90631e353bc64c58975100e497ca568ef09e8f37044084e21a03e4092a64c38523c233949a394c919d2457c71051ad9342267c79284f123594af690785c91f393b8e5b18bdd252a2fe43cc83791e8640d4833957997ba4dcc82c9101a3fa47bc9538bdf208a4404abc53bf9cda119c73e5337991e3e8298ecb1b21862cbc8fe9327263a4e026d9cbeb17ba2e2c5c691e31eb21bec92e8b631b6533d667a85731cf93e3618b8efa9f87457c84286c51f8553aea758f8ca5fb4bf41da8e67266e4efa710c8111b2a51e47108ee2a6c74d8c6e64fd3900e17244088fd3257a53829c0d03523de419c9c050fd949625d480c931321fa201aa0ad3ad282a383aa2cc3d525c53ce67b68b6aa13720347778a6114962dac5b68b6121363ce27e4c7251f91426e84d89fca7032f7c9c054ad99ca52b2a64c38523c24d1ca648ce8a8830804a2050fda1fa33fca2c50f3876a0e148794da1876a406480b89fd23c24d1c1c39566a34b181c3d091fa9ccb1d0490b4d7f97c235fa85cd25f1bbd3fc69a38ce528394e066bf92c5a4264b12956cb27255939e66818cfb101a39b423090d1114e39e2a03cf251c11) (ReplayFast.packedGroup 6 0x4afa949d4c507aa0f4c40388090b92104c40883b51d46202c1c88db7017e0c2c17f92932aaa0df49dc91df04ba20346518e4b29d6050486b5293a98a0f541e98809100e36dc405918305fe0c2c42683c9079621dc1e68c0316c62c4c4ba901d1496388480f89fd1c024f948148a8b265e459c75b9557173e17242098811076a3a8c1c8898b1d1a3d345ee8f6507024a4c8888fa6a5272c9c5bb915d1ee6539c83c825d21be328c6578d8525624d1c02692932266487c98e8e33291e06728aeca8b100e5314aab8b9f13fa2d8c5898975203a292c710901f1c024f94814932f22ce3adc4088ea31d1a3d344058bdd027a45747d68a5f291e37bc98e554b93fa25d4403954b280d5626525897513fa38045298809100e44ccac49416aac7558c951521f92ea40745258e211626381c80f8e0127ca4cbc8b38eb716ee377c90f94fea8eb368c87088070e36104c2e4916b28ea4bbc7b58c7d1cfe38b46c184d909ae42648668e2b1e0218343018ed523f63f843cf8c92a75f1354a2f4e5ba2d612243f88f791cb53a8e75183cd10264ebc4058807298a12249ba86ad0e66185c3708e87219e119425e84c924f61c6c978813102c20e1c71286b71d721d3479b94e921aa0e54809527b9016531440986ad101a45b440883b51c2a36240b8829b24f638b475c8d792afe201c20b84890b923a949b6871f1bba4144906557f901204c41c383d5248e39fc7e8834aa8bf1074a2f5375900e202ca6283cd1026555c5cf8617275e1ccc5bb8489162625d480e8a4b1c42407c75195152052300c9ba871b24461a5c23284bd0dc24bc47b58a131c0604c487a8161070e0f4c4ff90191c4a2a2cab5957f25ca1aec58d916726e22d84a8b95512af60f546d953759806201c40594c5079a204caab8b9f16ee3a8c4068b1312ea40745258e21203e54548148eef14c24ebc4088b63076a4dd440387330912104c2e4916b07aa0f4c7bc90f11d2e39b425e8fd1195d4dd640489ff21ea0f4c7008a8b07aa294c9978a6922ce4a0c75b8b1b2b0e36cc9ba92e51426406275dc16d2aaa39ea751c3cd10264ebc75186ad2ab14bc6403871b1026368c40492f1082645ac75292ef0f3e38b475d91149d470f34409880b298a15bc9d7880709125564751955b0d560f541e983cb0792421c90e8809070e3e729d7d3af079a204a9d7c3cd275e43841ea94c5100e3cf4246848b1d213cf6403880b298a555c5cf93af1eb20f344ba901d149638845898f3d24e620241e98a8b1c0e407c4ff8e0127ca4cbc8b38a5307aa43d48708beb17ba4bdc403880b298a555c5cf93af1eb20f344ba901d149638845898f3d24e620241e98a8b1c0e407c4ff8e0127ca4cbc8b3816107aa0e1c87a813122da1c6c4c58beb17ba362c2bc92eb089641946f58a6118064fb46f794e921c60d2c59383cb07922c6c6959385071e4d6caa8902b1bf240d49729067272e2db4abc945916c24d9c16e9539258d4bde5099019282e2c6ca8b955125ee4b949b88e37206a419c9ca8e7f1b124dbc5b08b6b18064a249cb9578a72b3d6479a8d89180653a41ca939716da4e54abc5289872a0a4c9ed52f78d2e185c1c381310ade3dd469e8deb23ae18bc3e487c31e6e438c1a592f722be4a247158e690e62439a939c80b1e7a4ebc1ea94c5162625d480e8a4b203e4f04593927307a62a2c1e6958114c25454997928f1e9a202ca6293c1164e25d480e8a4b1c422c4c1e98a8b1c0e40bc9d183cd100e104c2e48cdf1dde438438d8beb2aae3d645cf8a131b62294c53492831a5640ac9c583d3298a426460188070b922f74a708eff1d2a39fc86a8d891b523b1ca2c939516d549ce9d783cd298a201c20985c919be43841ea938b13fa25d4403880b298a4ebc87084130b92337c50990192aae2e7c7ac86970c2e3d349e08b27162640745258e21203e38049f29029205e294c1ea8f3d079a5604a92928f27462984534909918063bbc38d8beb17ba49cca7090b90aee39fc86a8d89237a36a49a18f151d8e361c989925f1a5640aca2c8b6b16c20ed484690cb04ba199c6a194eaa173426438d8b131e6a3dfc3178da90d8e3c547638b61262642e29cad36f16c14e2e2468e919cfe3cd291dc8070e360e2493a8e9d1e06180c91d4f3d901653141ea93af101a3cf42b788070e36185c6f592ed1d222034a6293af07aa0f34ac04e91901204c41c38161079a3dd4a2e862f091a101c74893431e6e438c8af8cd127164bdc94493951b0e514c6c9920f22115606870880725da15bc84c92ef0b92104c38d8f7528ba18bc2468f1d0f861b0432e85bd0ba6560279ed3c105264fb440453af87aa202ca628f4d162625d480e8a4b1c42407c403881116c60ed49d7813121ea0e1c0b094651e7a36dc1e9848f091a122c1e68a8b173e381ca57824322da35ec8468e4700a64b5c5bb8c0327e62c9c8178eb7190e38b40b08131076a05e40bb943f1c724bf496c4c8793fe380452993e5265e4dec6d98d2b190e49c29f9c243072a51149f98263069552be5b18975203a292c7108b13275e202ca628f3d07a62a2c7038a5f295e4cbc8b38eb7100e12342458e2d079a0f54406856f1f0a123c5cf889102c20e1c87a813110220ed44c5950f2286300c5098ee90a2236c46bb8dd52a06294c3d487a71cbe2c9c9bd8dcb13fe104c7f7934f2386))) (q (q (ReplayFast.packedGroup 6 0x36cc8618f6d23fa4a9c82290071d023d8c6f08bfb17ee2fe478683770f2e4d6c6f3524b9012438484c869725de185c14583b504ca45ccab394eb02661cd4a4086e10c7a191c3cf86e90dca390434287a9103d495695a881104ca0ed45b18975203a292c80f89fd1c024f9440594c510120f54a3a83d315164cbca608b77079a300c5f58b9f070a262c5ee925506a60f2c1e4924b02e24b5c7b291b121760e3c59390ef26b63adc8999033208e419c6d990c31eda47f49539045200e3a047b18de117f63c6c9328a132019492e40892b522e604a409994c510160a2c1c283c9079609941da835324aa0c5c77d8b6312ea4074525901f13fa38049f283d528ea0f4c545932f29822ddc1e68c03173e262c6c08e151b1e41f47dd8ca32892332c8f58d85268e44cc9088eb7249620441328807101217242098db7109a460c6598caf29024ac42bc86ab2345492e9258b27208e36cc7b68a132019358e2bc86ab1f0541d66c6916d22c641d2a3ad557100d558e525880d14c23bbcab15567862e3854189541792ea505a751cf67259d4ad695a83cd10254ad640592b520723a8a95ad4c5256a559ca3a8808aacf559c40590391d4539e67368e791ac54e9e9d3880caacf4ad440383d3298a122440483d510163a8c43b8811076a559c1c490b5237e49ac6fc5567900e2f744058b131d464ad4a6288091806292c4ba89fd1c02294c80e901f27ca0f4c24485c907aa3bd4a928a8b142640645308a69239a2d8c710902922ce3adcab383d3091217241ea8ef5101a45b472d8b9f1ef20f241e58877079a0e448b58b6310223a347a6862b21aa39fc6c5953d2a9e35648c591290702523c5bb931d1c4e2c9aab3c80d0282396c5cf83c907960f341c8841310220ed47468f4d16ee559caaa837d210e3a747c5915724d64adc86f813319364c741a5915b164e352464692211c4601447d1556796c62c4c80e8e21203e27f470093e52052459c75b8c0310223a34a6d838120fe4c748bf8b26a0ff2e2c5c6949f291e0be483f4e27a222336a86fcf431ef6437c8af8e26a56b4ad41e68812a56b202c75190392569505e89991e1282d4ad66018f4d298a4ad4405880927822c9c5898975203a292c710901f13fa38049f29029205e559c5b08eb7100e3a8c7468bdd2aae3d645cf83d518fa536c0b68a8b265e0f346f794c5256a56044044def94c237bca564c7da98a4ad440488070e3617242098c7d0712394484c923b091a39fc1e68f34aacf0f5440394c52aae2e7c95a8f5918060ed47a6880b10124f045938b1312ea40745258e21203e27f470093e5205240bc52984130e36172463e8ea313163a345ee9567298a4ad440483cd2b01559e4068a612a4a3bbc1e68b77251e0f4c9d18a8b1bde34ac81590c323fa4e045bf8b6d20aa4a8c70491e1268e559c870838924ea426474e86031e494ad695a880b1d4640e49a65417949625d44fe8e0114a62024a0b8d032b114d364088ea3101621dc9a6817102d60df470a915d298a201c4058ea310220f4c1ea934d06fa46fc1da926b1bf21234aaa88092a7a0f241e583cd18062d8c5898975203a292c710901f13fa38049f2902915164cbc8b38eb72aae2e7c4c58e8d1e9a2f742b793d312ea262c7518811101253141ea83d3100e17245098da1269a0df48df880b2aaa45040b8929310ee0f346018b63162640745258e21203e27f470093e520522a2c99791671d6e555c5cf8a53076a0e447468bdd00b20cbc8888c6b288a4cf48469567282e297c9108c911636561c87e82ab26e238cc9b253d3964e2ddc73e8e2d1cda43342888f4327a64c741b0935b22654576406908d20f209741ad92b29bf355548a0880902e2172420983b50722421c8ef92b7101a050484692f304ba435ca75534da5260f241e583cd298a0f5460183d3100e20244088ea310160e447b28381269a2c9c6fc86ad05820b141818b7722ba38547238d8925ae375c0228e71193a460c8a0848b0b5639f264ec053193a03f47a58dd89bf3201ca628df9091612344089557269a2c9c751880b0722202443b8e61079a0f546018b63162625d480e8a4b1c42407c4fe8e0127ca40a41e98a8b265e459c75b8b9f14a61724209898b1d1a3d345ee8a131b422ddc7168fef22823a747818d051e864c7489994172b124784681cd0324b137e64ba901d1496407c4fe8e0127ca0f4c545932f16c64d349bd8b271d46202c1c88f6507020f241e583cd298a0f546018b131c4240a48b38eb7100e555c5cf88091022262c7468f4d17ba460c6fc94c507aa0f4c40488071ef2202c408955725264aa475183911eca0e041e58877079a17241da856f23be14ac736950f277e38b474b938d1b7a1cd4189872124ea457c7e190df05f6369417c8d851e5655026fcc80d14c205046f78b771a564c745b58b8b23c63fc4a4791eb1bf20674972804d1ff14d36751880b072221dc7b2929307920f2c1e694c507aa201c408911122fe20342b7934d0d5a0b147a7848d091639f27a7c32f00b220248c18f4f288a03f48a78c851bb2391c745809aa69b201c40484130b920e44730917f101a0cbc1c09557076a0c4c390927522be4d3486f848b1fb14d369a68d5b22854d3619788090b920e44a84948122823c0c6358133190a4d327ecc8070826460c7a78fdd1fb251147e1811b023a) (ReplayFast.packedGroup 6 0x15943e7850b22c2342ca268f870fde1aac84c9009034e48f484a8da71f5a39ac3d594bf25b21c943c18eab1902355c78753eb96c63d349bc88111016090c0b08b77173e292c1e48eef14a629a49418d2b258a2dac5bf83b5026247bc9f58b8b171a527c17c8fb527de3cb485d4ed39016090c409874100b2185c8d98da71da61dd4409874120be19e48b183d51ac64272737ca1312ea27f480c94a317d62ddc80e880b1b6238148128b1307a62a2c70387a1100e41342e48413173e0f344098f4d234a417c7378b63288e300c4c58a4b282e4f9458d932f2a2e43a48b393a3239a51ac9628d2b16d638aa8e6cf4d12ea40744058a131b6238148128b1307a62a2c7038807079a41343d094a31026417ca238a4b27ca4cbc8b384130b9239bc4c589fd2032505c58d9517274646945b190e92922300c3a08beb173e20345308eef239a489c1ea8d629c572dfc806546b9026417c9b591630ade104c2e491390c2e1d043d092270d5651ac9c9918f1c5619bc7f65227a0be1d043d085c9082652042829163213a435433c866b244e4b62737c7a120be45ac73754a3a94640e440554a39016201c82685c9079a204ca5185650f9e142c89a844909161aac8e78ebf1c36203472a904aa947201c1e6881320be0f4c82694a326d6458c1ea8d16a9474694408881320be202c1c887a10b92104c4068f4b028235ec3a083d510ee358ca409099026614148a494a32116510486b8e15287a420486953cf9e4e17249e78d1699b7202c1218d7b1a3a336a825c2431c31345e409856f1e4e3bfa962cb631a562dac706909123fa36bc962500d96c625d440391ef212e2e2c5c691e31fe24e5c6d290ff201947368488a4b16c62ddc53491cd1a562dac7068b7f1df247f49808d16a2ff201c8bf83d52a9d39be73f8e6ea88f511c8258d3a9a6b22cc7bf510f8582443a962cef9258941361e9880e9a2f36bc962d33507aa4b129cec80d0d524e747364d6ba2fe2fac82090071d023d8c6f08bfb266a47bc5bf8d6b16d5503e8f7940f212d44162ac85990a1e4412ac9c8071022564c229871b1a2d35063d3903aa95752ac7bd509da13242746c15511a39e544491ed0991b06435491e5135a0be44d2ac9c8110e36564a89cc8091a0233f489c87a11a814ebe20793aea67f201c244933ea12f416484b4e0d9c1a4132848cb77206d513e095944ea90f4e1ca439090a1f71e1c87d4eeb8e66203423486170db6175c2b794891dd64e9c69a90c89b2f4f044ff5201a28e48029e7d3cf22c5535e52589fd14be3824406880929ae37ea737d0f11cde425267bccf7079a204aab1d2a32ac6365caa550e9a1d255228c4cc6f231136fe39a950a9c8339046df4fe38d6a3f8a73bd1a11ced33de95a8cf707aa495440583cd05163fdc7a390e10e66185c7b784651d22107c31790a922553d1e95a8f4719ed3fde1e9880ea2071ccc354910299ef201c404841307aa495495a880b070a0f4c40794e3091217248b5880d1ef233dca6d81711d76553c73f86111b1e4b3c7c68ff70972488a67bc80922d639b439988070b92122420990f10c2e542c67b862b19f219343278e732756359c6a08d4d1d993e3640882651f19495640592b524aa0a2c93c9255256a37045b0880b1e8e5314a3f8975203a292c80f8cdf13fe38041e98a8b29824f9499790ef1d6e0f240b0828b28360e4c1c78b27079a300c52983d521ea262c4039557173e2ddc509901923da411c6d98f6d25ca37ec2b7935b1bd6438a66fc80b298a0f5495a92551e8e43841e98cdf2aae201a66fcb9f151637045b088070826172466f9099079a300c9e08b2717d61c6c7a68bdd12ea4074525901f0d2e3d647488a1319e218bc2468da91b623f4c8ef8ec714a64f94a60880d14c254948178eef14d23adc5bb928328314956403880b256a531440483d524aa563c9a2816b02e20f346019475237e3d6434b8b7712ea4074525901f13fa38049f283d315164cbca6093c121de2c9c38d828b070a0e448c591412a7a3a345cf85c90826262c7a68bdd21c2492c30b8e9116c25324678862f091a48f475b91331fa6284c7fb91df1d3e411c4068a612352430c7778e09023247f4951925927023db484d8b7eab1f0a2c1c283c907964d140b58391231645041e985c91b6e0c2c17f8f732b1e477c7fd825b29ce4adc40692b302820d9c1ab92f3191a3e4c99282a0a37f202414583850722462c8a083d30b92104c40883b504ca0c5c8df917328f20d4ca758efb268a52f46fc83cb07920b0483e8db7194651241ac92a9220245bc0e890f3036648847ca525590164ad4a6283d528ea2e7c4ba901d1496407c4fe8e0127ca201c40485c90826262c7a68c03079a2ddc1e98a8b29824cbc92a93c119be43847ac8b2721de426483a8a132032505c9c293a31d2236241e583c91bce2d849258809298a202c95a838517ba0f54a3a8b9f24aa3d645bb8f4d12ea4074525901f13fa38049f283d315164cbca6093c121de2c9c4c588070b92104c66f90e114264064a0b9385274640cc833909920ea450438d83cd18062fac6db884d06163dcca028ff71ef234b48ef825b1e2239fc86a880d14c24acc91e8da91dde332c74f8ec72ac64b547b6925920564b8c9818b6d1b2a50bc9564de797ba40cc8338b27203a292c80f8e0127ca4cbc5f5898b208e)) (q (ReplayFast.packedGroup 6 0x450c601848913162e7c43b8dd51016058412193ef1e5a3d2ca2a95091f7240126eacee91baa35cc3d48ef71be234ac5bb8db2a19b472c69594cb16c6433481c880aa19b2ddc6d951cfa4da3d345938975203a202c5098db11c0a40945898e99209a524c1e98a8b1c0e40bc403848d091643d4ab892b5079a204c2b28b9f279a4cbc94793a31e6a2d8c601937b239e202c81c8e98a39f473c5f58bdd1e9a2c9c4ba901d1b6238148128b131c0e40bc9e6932f251e4e8c95a904d100e12341e688130aca122c79a8b6326f642448338c031c5a54c4779880d14c212244c59099219a551c69593cb1342267c67284e916ee4c0aaa3cf3518062d8c5bb8db2a39f27fc80c956b1a562ddc6d9549387aa55c495a904d1016201c1e688132926473caa38ed316c620446858beb1d3243d44ba901d142636c4702902524da3d3459385650b8e2f745cf8b13180633cc4ff9019262a4b0c8148e6f205e4dec75b83d307960f246538a8b2656262c8f08f4d164e2c4c4ba901d1b62381481290f5100e0f3482692b51a1633cc4ff9019262a4b0c814902f1d6e300c5fb8f0d26b637c46958b771b65478694a8b6b1a5637c48f0934723960ed409883871016161c9b78d89226248dc76e4cf39026473c6b48cf32a21524e1e6904d2ae24ad440595471da62d8c5f58e9921ea25d480e8a131b623814812926d1e9a2c9c5ee8b9f1626203453093cd205240bc75b83d507a60f2c1e48a8b265e4a3c9bd8c032926201c1e6904d102655c495a85651016551c68583d50b8e0f4c7ea8c0312ea40745098db1279a2a2c9978ca71da62d8c9368f4d164e2c4c7029025205240bc75b8a61101a185c5f58e9917ba2e7c9a08f79276a14c429a95311cda262c8b08e2d1efe3cdc22487c51cc64db43988725290635546ef8dc31cd24f2c8d68d9ca92727fc80c93152ad629a4695949316d6262c8aa8bf71e1a3b8c9ad8fbca35b1e348d65547901640e474cd571256a41341e688130aca201c4048e9907aa0f4c9a09525091635a2a92c8130aca4d048e78d689d33284c4ba89fd2032202480e880b1b6238148129571256a41349368f4d164e2e7c1e68b13100e203453093cd205240bc74c898b29225494534928f27460f541e98a8b2ad22c6c695954725162024ab892b514c2284c4ba89fd2032201c74c898b292229a440683d3151655a482683d5079a204c2b2934107920f2c9368f4d164e2c4c80e880b1b62381481293cd205240bca92928f27462f745cf8e8d16ee42b42458c030c2e3cd4716948516c63fbca98931d2a0a482c5c6958d0ee61b5473150adaae23a3495a904d101649b47a68b27079a204c2b28bdd173e2c4c40390ad210e20445b194db18060e0483f931ca517300ca658b6316ee36ca74cc8092ae24ad482683cd1026159440385c709123a64399916b07aa0f4c653928b09961aa430886d8a927202c1e688132ae24ad4403904d2926122493685650b8e2f745cf8b1307a62a2caba90772ad22c6c695954720722faca528ed318062d8c5b59294a4db4d8c1ea83cd209a55c495a880707a649b440488130aca4d04903848b1ad14d8e4058293072a4f6a903c8130aca4d048e78d68a4db4134ab892b5079a49b4409869707aa481a96bd2d726c549b6149880b27da201c1e68813209a55c495a880d10220a4c19783d318062d8c4ba901d1516202c5098db124da2c4c9e6932f22ce3adc02c8243072a29842b285c717ba2e7c40489fd082640648888beb1fce0f4c4098565100e12241ea93b49fcf262ca488a692ad2561c848906707aa4d046698db709163af4a428e2d16ee1ab47368fef2856140c90590cd0e423f9c6d38fdb1f5215549814cd3900e204c2b283d52682202c02c8243072a347419782930b8e334ca3b8f79026a54c47368e2d08923afc9b68e55230a4b54958830b2b21444668e880b22fe44447a59572a76b204c74c8f79276a464c3a59530a89f04d4a274f9990261f347cc5571a09a0f341ea9571162625d480e94a313fe38047028809101643d45099019262a4b0c1e98a8b265e4fac1e68813209a0f5468b94210d2e2d8c9bd90252052459c75b8c0316ee2e7c4038a4b23da34ac5b58b7f21f6528c4049039101543ee5f58741258a43ec80691ef131649147bd53eb9a2e0f34409904d07aa4fac3a0856f0c2e3e1440387530eb61d643bf8f1f0ce250ea9f5d4a3101240e44054d1787aa0f3468b93eb1626528c404880b21ea25d44ff8e01142640641e98a8b2ad62c6c80e8e05262a4b0c9979517204a40a48b39551101a41341ea816116ee2e7c1e683951cea090c9f790bb1e8a3be4a21903314962d8c97295871e76430c8fe8daf180635aa9f5cb132946202440590f512ea27fc7008a1320320f4c545956b16364074702931525864cbca8b90252052459caa88a61101a41341e693eb29462024405880d02c20e440a0824327fa3d2c8c09234a7d72faca218f4518064faa68bce8910213b4e409869707aa481a737d32f07a62a2aa21c8130e821f3434b8eb8a46b203491a8d7b25e63854a2154a3879a204c826880707a6528c737880b12ea40745098db1151638148128b131c0e3b4c82f936b22c60f5468b4ed390160584409874117d6284c3d085c91626203453093cd04864cbc8b38ed3164e3d348d2905f0c2e4a3c60193a327d6) (ReplayFast.packedGroup 6 0x4f1a970cf5925c13ce65938f38a79b3a345f590eca6573d346be52c396c64c3267ac81319e233d26d8d01d1b62202aa99c80b2a3654ca9e2cbfd27893b2e5fd8ecaa06f2fec9e25517963a545a803cc03200d4e8e9d190369d6f3adc81b5033a74640ca81ad3a320694b869709034a023404496152e7a5ce2db2993d32716d947b690782251fa953ae8a494ea9d233a4440954dda9ba47b26b1cd63102554bea97880a999b333467b513d87aa44f2a6ed32929b950de81390ee99fb530487754999b4e5262ac9c6490c863f72912d163244940565bb9014aac725d44fe901914c2292cab14e3ba0be38ea9b1c8130d521d1c75c504d90261f442af945ca21f09648875329a652202a962c3cd298a0f54962881329962d8c82693631e8a2f744039557173e564c67e8d011d8e08745458f4d164e2c4c4ba901d1016284c6d88c031c0a4094703902f1d6e50dc5f5932b279a4cbc9bd929516d634ac97f8807298a4d8c4099557173e4b1482692b707aa3d145ee943717d6564c67e8d011d8e300ca658b631e9a2c9c10e8a8b162625d480e880b142636c470290251c0e40bc75b932b279a4cbc9bd909120ce41048038e811ec637845fd92a723fa4a545b58d2b21ee4ed4ab5898b202e3fc45bb90c2a5ff20244ff90f525fd4cae40394c5258a202ca1b8d0b07aa532c826821d256e4cacac9824310223d1430b81e703d644149b7934119e54dbe404880b26de03040298f6728e250b2a1bd2c5298a0f54a6588111e8a21dca1b5593ab26204c82681bd2655564e40392c5298a171cac9932b209a06f4a4855939022564c8ca90e109160f34716924ca923201ca6292c5209a4adc10e83d507960f2443b8f45151652448309363100e5314962880b1a1641347a2838702c24cac12188770c2e3cdc1bf8e4528e25192a48c80913fa4d049da8c03292235a4a925491a6c64b14a6294cb16c625d480e880b142636c4702898b100e4064a4892c3265e4dec7a68b27204a2c4c703902f1d6e2f74aab8b9f2656298453495691a562daca1b8beb252a2fdc5fc8f0d26b63b8c1bb879720164e5aa1bd2c5209a4cac7a581c9037238540e58ecf20f20d6ca1b4cf399e635a62458d68a8cb202c0dc946526de4b5c7b9808f1ecd4b5e1c3880b02c2072c0e481b928ca4dbc1a58f7325ae44c48ce5061a072202a995c3cd26c63d345938b13258a20347ad8975203a297c6fa880b142636c47029561205240bca6283d529962d8c75b904d043a2a2c997937b100e204caab8b9f2656122c2468c0320c235a440489ff21ea406498a9039239634ac5bb8db2a657201c9b194c510260f241e58975203a202c5098db11c0a5584826821d15164cbc40692c507aa532c5b1937b1e9a2c9c5898f5b14be37d4814902f1d6e4cac4c59557173e5494601880913fe43d481c901917d64c547a291cb17ba34ac5b5929517ee3c34771935b26ed521e5bb9486a6c70f349b192c5240e204c34b83d51cb9481e40783d7209a4adc9629363240e0f3c407520790261f44a2e5363879a201c96283d3101e171c14988131022413495b880b072a4d8c903880907aa4d049da832f00b2090c6698db709163af499c944501fa521471681e50d5a39b47f78dcf1cd648849058d3727725284a9653b5901e12249da520790160e54a74536387a6201c962880f209a4adc40683d526c620249039341091635a2a71d4e3131547b68f690f522654b168268cf7256e4b14a6283cd1db54b161e694c5258a204c67b905f2312413495b8807279e1d041ea8f271f0a1f043ac875b0ea63ba496c91f922c6554c86a87a723ae101c81d8656a79f202c81c94c5100e204c9629189101233dc82f84130f420f549e75189a09a33dc95b9189209a33dc95b91ff10164ff487a904d101a300c9628a8b12ea4074525901f2a2a4cbc7778a61142636c45298a6925062c4c58d9517244e34ac8158e211c0e459caa88813173e531467b92b7100e2d8c5b58741212e4adca1e83d52825425e5f59097272e4b9480c89ff07aa1e842e4841310261d0482f8f851ac61f0484c87530eb61d742a391d325b247e47428d531a8146268ff8810a7fb413440994c519ee4adc403874110121e842e484131026417c1ea8f851ac61d74a40543d901a202c0a08243037221ac0dd90651e960f2c7678e15287a4ff40b083c923123614894808f010a3e5caa65227a09a33dc95b91ff1022202c82692b719ee203402c82431026489cabe91b31b4e1d0430b877910261d041ea87531f09489e4068807298a20244098cf7244e33dc40488070b92104c405839500b20cbc82681b90376437412192b71e9645fc66d94df1a9e385413a914922ca4f8ca508c890555489e913874107aa358a936d03917d54b16826821d298934d64098d351f05425e5b19097258939967328812a09b201c826926d079a555c409526d87aa49b47a68b2712ea40744058a131b6238148128b131d324134a4983d31516381c8178807091a122c87a9571256a0f345cf91cf2996300c5b18eb71ad227fc80c931525864cbc9bd90cd24da3d345938975203a202c5098db11c0a40945898e99209a524c1e98a8b1c0e40bc1e69571256a473ca658b631d6e204487a8807091612346b489ff20324c54961932f26f6204c716950f0a22540c6db8565248e3e143e287cb291a)))) (q (q (ReplayFast.packedGroup 6 0x4c126dfc6b91b7e3d52ab7d44319ed4d7e6d585d7065e02d402c935ea60f2ddc7ac93069953284ca994cb5996a32a2a7cccf7101208bca7c4e7f8a5214ac87850bfa17a42fa7d9d1f11f65441663a8c7104b6440271fd2b7037a3b6a68fc8090b92347a7c1cf831c7e2034882856f079a204a882c3d3101d38fe71f8497253538fe1e68f831c7e44146db87010e064adc409849b1cfe55bc6928707212555be405916d0486363c408831b1db235ec9678ead1c8e31ecab786111fa236146d2d1451b4a1b82716c8131c5a3df2a06ce7f1025464608691909f071c0c38383cd10263e0c1e9880f0932126c7165479a2be1b0c8374fe39fc61b827d9cfb328f2503294fd4c5253e202a818c7f120623aa4849d0e11d21493e95b856f249d4e0e0989232a29b078c8a651138176444aa63c0b5298d3ac611781611d624e0a94fd29f079a204a94fd29f09361264849880d079a15bc8ba529fa53e02d4849880d0ade1fc4801822f27ea1fc4a31929f2006424c40686a50fe2508c76080b5045e0c6c1e482c30752531caab912f213e469c0888e1d025607549e89400a8c74f7c40853f582620e1c6f591c529ee438c3f886a5045e555c89793df0e2620449fa80871979424e94f9003026248cc4089093037a204c3f892b727be40c424d9174a1270f541e688130d4a424ca3195071bd615e46f050938c2e204c76d86a51d5215dc2bc9092a8d3204c3f894691025518e94f9003045e518c0988387238a4eea94fc3cd10265314aab8806a8c7518c94f881329ee1fc492d8577076a20448708dd2a9ef0e1c09894f721c54ca64c5911b26513d7e7af8f2903a9329665291711ebe3ca61dc92b71efd333e91c8ccf294d39f63e088129b33098c6cc82eaa4031a9440954698d4a51a2a06c38528193efe40892c504be36947df514b9022021417d8fc099533f046458ca922955616ac29200a95352a44094cb990261ac42bc8f82a6f33d349bc5429901650a4801d0031e8950a6a14856f19720f3404394290fe215bc73e8f2907721a947bf4cb999ee0f3476d4f298fe20e5402c856f18f231d47949183197232b46d691ec9cfb15bca1487f10932126c73e540198f231d4638822f02560584a0081d49cfb1c0c73e5429865e0f54a148db705260f3473290030ade54ac1ea942905260f341da898b2a36292c80f902507a62a2c5cf91e718f231d46388d9522365184356900f16ee34d48368bdd16264c5c0978f291c0e4f045b18cf50e964fb48b189fd12ee4a5c8088d212266505490895871d6e419c9ae8cb7278e52ac5bf91fd236a401c7408f63206e4a9c6898beb1b2247ba732d2c519ee4754732535d9516284c6b2542987aa016463c8c75072a0a4ca1483cd065e0a4c1e9839507aa01642b7906d100e15bc8438cf71cca3c9c35491d51dfe4d7465688092582067c1c592bca8534b14a1482c505824ee47949183195941b61e68293065e02d483591d52ace34d40919172aa570f54a95880709124b141e99137101204ac0cf906caa570f542eb856f052654ac80180870bae15bca0990b10526400c04385d70ade504c1e9912d079a12542499217045e3f5c4048495092638b47f75217a42e3fbc65e939d289e2022858c3d3079a4ec46dc8ef324523c8c8588de8aa571d2c3a693ed07a648a4a95512da1424fb44044fd7a41e08947eb4f5b90220974a9a520194964eb49009414a9c736c4a9994e312ed444e14d8171222537d66fa90251eb6292c80f5257816a495a99bc809045e00e499b912ca75f40649be8977275e262a7a8c08102163f7a88ec809070e447284fc0b506363f7a83dc03f20f6427a668d01926fa25dc73d898a99ef3d1467b529fa53e33447a8500387a6400c4074ce199c233ac66b4f459e8a20441ea83d3079a532c4074f4587a64b147a283cd10260c5c4038d0b101e122c24685651c5a0f547c292471c5e074c8b94f459e8a0f4c4074d0b9a160f4c4074d0b879a204c685869729e5342e1e688130aca201c2e392c51a160f541e98fd5101655549a24d0b9022201c9628f451016342c9e28dc110114f1696283cd10260e142b283d5100e171c1e98fd52aaa0a2c9e2841323263a54a988e2d06fe11243d58fdd258a564c31d90d8a78b0f349e283d3101d4f161e993c51026159440392c5050e0c5c197880b072a0f5466092471de6358ca158eff23b62022660d2c5100e1d343a58cc123614f1640988110d2e53ca84fc809045e00fc84f53cda06e4f349e2510587a6203c801880aa3bb44948ee9378aad70f4c407900310154c1680393051d030f54740531b94ee4c6a7aed311278e3d749864fa182623e826e9c70d0d4a46bc89754aba18652ac9614cd799ae2072885d10b1ba54ed69be9568a9f30e1c09894f921c5391630b8e45083e43c29b9cf5926e537867548e2c9907349c641530f9e9a2d8c98793009cef204c3528ea91ced3ab67568e469a572c9c9c28d2aa4db49b487650919e9a4c326f1cf4d26194e3e132938ea1db4cd4822900721da3a02982d0371ec543b67b18ef9a06e4f1477c90eca9ab4a0ca6a9568aa4f47f495390369df33be45ee5569ab0a55a4a939304a64f2ddc99352c3a18638347ac92c2a64f4c9c7068b7f1bc5564eac992c4a5ff29844068eef1be934ae7a69032a6572c9c988932aa52b0b6c5b153c7996e) (q (ReplayFast.packedGroup 6 0x41a44069323270a4b3c7b892e504b64a1c9958ce917d5492687091f7249238b4a069542a6430e1441e8081026200fcaae8161264236141308ff527113cfe5fb8bf9262e0de49435323aad620347778a4b1316546c80f95152ade02d45939031173e3d3430b944317ba3d649918f3f20622e7c30b944317ba3a7c7244f3f9e7e55ac98290e10c2e398c530880d1316292c8fb956f1016284c688937d12ee27f44ff871b247a04c41c3923319de489279fcf3f1016284c72483d3048654cc9be804d151648247f191c913fa4c5c99792a3270a40e45f5932a9c9355ac4068eef1496262ca8d901f2a2a2984ab780b5164e47dc7ac880b14260f4c121953326fa2a2c8d48e4916ee3f8c8e489fd265e04346958131207248cc98b90671d014c8e79b8a13264548969fa844b244a1b5c784532b973e4cac81a90672082401c81b92a723fa2ddc8614cddaade391405a91f71eca0eb41e4861719ba3c1439a8ced22ee0cb4a5f92db23513c167b283ad2ade3c140c7880a9e0b3d941e48ebd021e04447da880a9c8b47dca838f650f564c14870880b072a391290dc3d5243549268b5849321254f36040922e9a272f746898d0f279a401a8a0d191021a01348a091a8a8073d64a0153a7901a175c9d353619eb24d828c6d58728054a5e5bb9032a0d31a6452591c92ad241a49769296a45f04c4117922f2319333e0408ccea50f31cc12180b51c3a4a1a63ccf5928054e6e404812b273531d681c88089943400c0408ca11ebe327c8fa4e1790120584a7c555daaba33daa07cb7f281d4e8e6be92c2a06740cc9d18f591c2d442e5b18b771d6d54de4fe9536a393203453091c8a5ff42dc97f545fa006202aa28cc8b28a13c4e40882c11eb532d69078cb49fc753047a6902ea97311a439994b9094a509a97fd28307a62a2a667c20103a93b2e67b83cd07aa3a2298fc1fd263d549e83390412a4d4de66be937921f22d8c9e08b26aa4f549c8034cb5996a3f92794cf29079a3b2a803cf29079a401a652d20f094e3f7a650cca11949558e7a29562a1fb3d1487e4eb19d62202299bd337100d46468c88806a59b4b3466788129ea33d4440354dda9ba202a65cd04f1971526e982949a9de7427c7794f5d9eba3ce26facdf525fd38b620f87330c2e45ac7318f37101133462658cd09d23185c8fb8ea91bc23a4471686371fc54f5e9eb8cf5226e427c9144cff8e66185c67f841d08223c4c731945f0f4e442a95cc81120060f541c2812f23ee4ae4408900320e60f4c54593c107aa45b463a8c71262e2f748fb8f5916c204d490a8c7914964adc72c93f5276e29841dc95071bee38b46f08d89173e492472a82431c8549261218b7724923c144c580912a36360480f9515265e409c8778c9720ce441474052b99efe37ac95c8ccd04b641ac7674e8190223d645b08beb2082401c7408f63206e4a9c8fe90c3208e4a0c65490b69ee30e14801812f23ee3dfc6f592b9199a096c8358ecea03b400c5258977203a407c4fe8e0127ca33f499788091eb233dc5ee8b77271a34ac35c8f710d6e2d846b28dbd208e3ce47c190c316fe2e7c8fe903d23de41648769397268a2faa661ccc305920b0440883d51ba60f4c407942127ce202469e912f28c60ee41858303198a39949eb8e591b1e413497684130b923bfc38d909929d6458c2508f811aa634e42ec8e691a3e1e7c7208fc9103d41361ea82c91ba60f4c407942117ba0c345cf8b7705822d844088f59209a292c5458d8f19864f9c4fe88091d4245a480f93e510164f0467e8c9720ce3d349bf8a13265e0c2c1818cc51cca446caac897713fa20247ac8b77131644cc82390c323fa536468790071d023d8c81b8e8d17d643b49838f391d8e49946b254d992ee262c8998b2713fa20249538d1317d64c1c9868f3921f23594a6b8b13144a496404794d9268935867ac8b772b0e430c8fe91b5200e3a047b190371a264c1c98693c721f235945938d6114214f9e1ea83d327ce203c72c8deaab0b292cac24ea19bfe38044c58ea112ed3c4e789872519014f7e7c193de9d43203c2eb8ea1213239ea794cf631d01374e16590529b77284c4059003149636eaab5d56b1e89496e7a28a4b12ea407480f4f63879a3d8a927d24f102550a6a1488129ccb39944095031a062204a849d093102533466688812a9c7538c4094de19bc2204a722ce45102538ee71d8812a73b4e744094eeb9dd6204a73cce791025440e88188129d773aec40950f1a1e2204aaabd55710253ad675a8812a0bf417c409553daa7a204a67cccf910253a8675088129e133c244094eed9dda204aa44d4891025529ea538812a6774cec4094fd19fa2204a89ed13d10254dfe9bf88129b47368c409503fa07e204a754cea9102545068a08812a8031a5c40953d18d2e204a977d2ef102539ee73d8812a1c3438440952b9a572204a966d2cd102547568ea8812a47348e44094e3d9c7a204a8c1d183102545468a88812a26f44dc4094ee79dce204a74ace9510253bd677a88129cdb39b440951a78d52204a84fc74b102544be3e188129d831aac40954638f92204a9fac579102545d634e88129a4b1d044094f558f8e204a982c74d10254e1e2bb8812a6e7284c9da5349a2d2407ca8a93e52ab24d2290dc8130af21a847bf5059a0b2486c9b9938721da344c5f58d0f1d1a) (ReplayFast.packedGroup 6 0x4f0c7a18b7721855276404938fa58a202c14593e9298a55bc408861719ee34949c793db0f1252729ccc80b298a55bc408861719ee34949cc880902c237ec658938e9bf73b2c4c583d315163d145259399276a496c4ba8a131b624f94997880b298a55bc5b18dfb2a2e4774962908321762ddc8618f451496496c4ba8a131b620f4c54594c127ca4cbc765898b27324ed4908880b298a55bc5b183d5258a420c5bb90bb192e37ec4048b9f23fa36bc93691ef16fe4fc479c4dfb90164e6440490f513fe0f4c54583d514263b2c4c58f4512ea37ec87e8ce514bd4e66a6283d519ee34948a18e591ac60f4c9b59398a7ff0d749ff538fa71e4b12993c8071de637f2988cb631eba4c447069219264e503a744cd7d25c13b2e4058ecb101a45b467b83d51d1220441da92c504ca349440383d3062e3e3440784891ac64d14aaa816102e2553c9dc88091c2a4e1c6c794490b92104c75d8caf1b06421425f8f1d0c763c2a9a2d2c510164d1440383d3101e122467b83d51d123e34408831705163b2c406916d076a09941c28d250c2e45ec1e9880f1b460f5467b8d251ac6201c24492c51d12204418b8f851b120f4c4078cf720be50327c2cef31f0a403c77f8e7d1eaa1d4ca33880925b2421479a87a721464cfa8bdd2cf1c2a45eca24837f20fa328c84287ab19921dfc99d87890f0e3c6478081c725a14d8e67b8d2526c650347c254ef90220214a7752239b1e35ec6c054b3879a52ca716c3cd1c5a488c2329092a6430f349905249879a492266ec3cd19b939161e68e44a7af0f349eb53d1879a4f42818c3cd206155be1e6956ea1c30f348704e7f879a39fc4095059879a4162982c3cd260932861e68ca09ac30f346b0524f879a493aa14c3cd285151a61e69468a9530f34a5452cd879a4b327afc3cd1ebd538e1e694e29bc30f346f0526d879a49b273bc3cd1ced38ee1e68e3aa6c70f349b14d35879a34d289cc3cd2272204a9cec3cd27393e661e68f989dd70f347755443879a510a73cc3cd1cf1440e1e691029ac70f346b14cf5879a33d275dc3cd1d7551761e6945ca1e30f348785393879a4e4aaabc3cd2aad3ad61e68eb4a0bf0f3482f5143879a450aa9ec3cd2a7933e61e68cf89e4f0f347934eed879a3bb276dc3cd1db5526e1e6949aa9130f34a4454a7879a529a99dc3cd26753f461e68fd0a8470f34a11537f879a4dfa6d1c3cd1b4540fe1e6903e9d530f347544ef3879a3bca7c2c3cd1f093ae61e68eb89efb0f347be5401879a5002937c3cd24dd4bbe1e692ee9d130f347444f7f879a3dfa73dc3cd1cf548e61e69238a7f30f349375247879a491a8ffc3cd23fd38f61e68e3ca3070f348c15053879a414a8a8c3cd22a144de1e69136a20f0f34883505d879a4172a0fc3cd283d3c1e1e68f069dcf0f347734e95879a3a5277ac3cd1de939b61e68e6ca81b0f34a0651a7879a469a84fc3cd213d533e1e694cea4030f349004ec1879a3b0272cc3cd1cb14fd61e693f4a3ef0f348fb5175879a45d273ec3cd1cf934961e68d249eab0f347aa5203879a480a827c3cd209d38a61e68f7ea70f0f349c34ecb879a11a467b8d25258a201c76586170e662044714831727f21b6c1e9880f1cb2175c1ea913d194e5394aa7880b22963efc9cd53f9900e12249fc539ba41e420c9cd8d84a9330f3430b8cf71a4a4b64a4c877899cb0f344058243298a39644038ce519ee26844cf91d12112185c6928d3522860f4c9ee83cd07a6531467b8d252286396496288070a1e14442c38f5322c6329c8509087241e4e6a9eec779072205049ee83cd258a0a2c07680f323a94f769ee942d2aaa20247688dfc99e301649e14e91a51e2ddc7484f35806600dc9624ef9a2ce557c94b52c396ee4b0a822d1ef26694b86970910aa81f36bc99a52ff949620345308eef25fd46de8db8806a5873d3496152e7a5ce503a99ad335208a3be48034eb7992e3adc85d9587242a4a0a7f1cb2716263d3487c93a29d6320248388eb09d23292cab490f91e9a4e8a6cbc80b1b2e37fa7bace0d2a4d3ec6aae89fc9bc72c4c65b93c725ce2d8c9e09396a32f465c75753b5942654cc40489ff27695376a6e90f91bc54ed64058a1321ea4ed294ad29516c13d867b084131f6152ce72c83d52966348c7ba4cb98e4e413c65c8e90a3431c9c82791a11d214c86a2183d52ade41cc9e08617164e0f4c54583852006292c0438b6100f602048428bdd23ee40c48709249063a4c845cf898b13fa02d4835951b1bfe407c7f193e5265e3cd4678852b22824c5c7d98e59101a29848e48eef259e411c12d940316ee33a48338e809f672a2c8018a4b20e64f0499089fd131637fca8d901f27ca4cbc5938fe3016a446c5cf831d010e2d8441e8bdd1eb237ac6fe89771f6644cc5f590472806419c8209007206e4a9c8fe8b7721853cd6ab7944320e60f4c545900314964f0499089fd210a0f54924898b1bfe546c80f93e5265e2c9c7f180b5223640c45cf831d21c2021c5b0883d01022f747ac940d1e6a37ac800848b12ee46447d99133262e2fac823940320ce41048039037254e47f45bb90c2a003510c1ea956f20e64f04870940d1e0e3cd41e98a8b2006292c99089fd210a49244c58dff2a36407c9f2932f164e3f8c83590311e9a185c1c2807b01022f748fb8f592002412492e925908ce))) (q (q (ReplayFast.packedGroup 6 0x47f4689861723de1b6c5bf858526364c329bcca1310163d3452f8f231316546c6fa8a8b1626381c406945f17ba292c80f92012ac24cbc85b880f27be2e7c4bb91b729aa557c77c937920ce33dc509880b17ba517c791880f27be2ddc88d898b173e2a2c68894cd228e439490a923f1e86430c8fe8d13236a47bc8038b7f206e378c95394d720722faa688ccf714263c8c406945f1496297c4058d111626203c9ef83c916ee446c4c58b9f15164a8c65b8de325862dfc8fe8d1325ce47bc9cb8b8b23c650a41e591eb21763ec479852019316284ca99529f9316284ca994e1399ee1b7436d905328ad44de67b953315164a0ca6a930b26fa27f411794c69e47203c4068e591e460f5489b8ef32451514667b880d101e175c72c8d35283e414c9ce94a91f824ec4966920f28a139e640685d71cb21ccc6a28469248a39e28ccc13123314f7e9ef880aa7472ddc94b93a32a4d416e67b83b5010e416c6458e131b094f7e9ef929f10121cac24b920118e24fe44069003209e40fc776916b1022448c72783b52936542c81490f11de63f4495b94ef227636129efccf727be32e440893f9101a400c1da928d1012021c8d58cf729360e549fc880d2006413c09a812f276e559495b81b71de646bca3b51aba7be46ac65c8c711b0a40a667b881104c64804393831b0c2e36928d5ccf700b24fe44068243011e46aa65cd3df27824a7c40453df99ee413c9ef8cf719723d345bb8b2727f229848018a4b101a3bbc6fb8b131316546c80f9515205240bcaab8977265242dc9d6928f20661c9c121911b240231c44088b63010e0ed418d922f13fa382497f90f91fc64c345bf83d315164a8ca4390551b5e415ca858f2f1d5e40c430b87270c5a480463893f9101a386495b8e3f24de344c3b58df31a2a5072818cbeb266a37cc8f190ff14264052709ceaf1c2531c667b8c7127f220348b6862d240240c4a4d86171d52204418d80872226385494390f11dfa33e273bccf72006292c4c5951b203e4ca49f2932f07a62a2a9fcd04f1cb24fe484f8e76992f325c69593c116c532e667b8cb9101a0c34a2583cd23415486a908cf6a08b2dfc8fe90449c33386472a86d8997333dc65c88110642021c1218edb270e4fd472c92b7209e4a949008ea91bc23df4a5d9409016a0ee48af8e431fca3f1469894ef05ea38746c2804d060a042265ccedb27ea37841e68cb89db73b6c67b907319aa45d4880904f29363bcc30b8ea9235e0c4418490f129e2482476583cd1ee13b2e9438d8499ab33dc186944aa20333dc8808edb070a0984818914519aa4aca880c31d19ed31ce63b8c7304c2440283dccf720f620228b9c12922e546ae19791aa99ef33dc765880b298a4e3ca3483b91a4a4fe495b83d5253e2024403848f2306508c184831129360c349008d63258a55bc40883170c2e4a94754940923823734721915f1a62328c7df8d84a71f4e3c9cc880b101a090c1ea94c519ee3a746c48f4b02e2014c9b1875329313a765cf8e9d23fa3b2c7a2880b298a55bc525925b12ea284c6d883d3151653049f2932f273247249088b63101a3bbc4c595632a2e47748858daf13fa201c530949d0b92090c67b8d2507aa358c82f932723ce559c6c7909916ee2dfc7f8880b2732203412181ff026a5314ab7881105824b1418b82591f76363ca4e8cf71a4a0f546b183cb07920a2c30b88072b160d749ff9319249e326472a940528564aa439a80f90db639ac17c8d189fe32fac99a921923de104c7f8914919e24ab2ab3c80b298a55bc4088d7b259d4c9e82f8b9f1d3a47f47658f4510165314ab78a4b24b625d45098db107a62a2ca6093e5265e4e648e4921116c62034777898b2ac6545c8ee910b1b5e20446bd932720be2e7c74e91fd1d963d1440594c52ade292c92d8975142636c41e98a8b29824f949979399239248445b1880d1dde262cab1951723ba442c6d78807293a17244088cf71a4a0f546b192c505160cbc68e95672ae638546db8d8f221e096474a909917d6360c99a83b5080a40b46578b771a362dfc89c9528a64f4b3ca628807293a172467b8d2507aa358c6c79099264e1414a9f53279d963d1440594c52ade204416092c5062e09647dd8cf71a4a0f546b1880d14c2292c4ba8a1307a62a2ca4e8d8f213227f440385c91dde0f2c1e48b6313164c9c6c192b7205a3544962880b298a55bc408825918da20341218d7b05160e440a0922d21ae4bca6a8cbeb1aa24cd41da8f532432328c8f592aca0bf3b2c7a2880b298a55bc5258975142636c41e98a8b273247245b1880d1dde262cab18807293a172467b8d2507aa358c40892c50516185c79c832f1a3a559cab9905f08261e846db910f29023a543ab923d0cf21dfa74ececb1e8a202ca628807273220345258975142636c41e98a8b239252742e482431dde496c9f2932f19ee34941ea8d632ade2d8c4c58e9d10164e6440682431e8a5314ab78a4b12ea284c6d883d31516472492d93e5265e4b145b1828b0c2e33dc692816127d24fbc40590f51d9620347a28a4b12ea284c6d883d31516472492d93e5265e5314ab78b63131633dc40387850f121e1c792944f1e86405c972951723ba2ddc86153ef8efe1de43d58da727de3cb46e790bb00b2411c5bb90c29d3b558ca8b91dd1c1a3ce402c905f08261e8484c91491d3a) (ReplayFast.packedGroup 6 0x1cd496f94e9031a063c775905ca5bf33dc40594d7101205841c3900302624d440d29379223a036c06a822f25be55741e48811076a0cc496583031b32357271ace351fd639549d391f4a0bb041c72a905c9c0b535c700880a9c6b33dc40483871cb24f7c1178131223a406c06d929d20a60f5471494950afe38d4a7c537994264de2700c29327da2022733c29327da20227d0ccf7101208bc1c38fa0a6f30f54a6b956b26f220447338cf7101e4f7c9bc881106362d8c54594d713fe45a44bb8e011c0a55849978a5f1bea409c80c956b1e46484452590b7101208bc5cf880d1cb234d482994891316446c05a928524564beca308b7716264cb4593955f1d6e3d34a6e8fe322e62dfc8fe92bb21fe40546d79241242635fc81b8f289ccf399c05a8cf6a91333dc406880f0bae396469a90532ad64de4408808727be0c6ca6b8809045e3b048d3948908d2369c9ce9355092a02d494e8735284d369e67b880d101e52246d38e59274e34d476085d71022021c18d94d7101208bc05a8db9092a0ed44059451197a4cc29bcc80f101a39649bc920328b94de6a6b880926f233dcab58a4b12ee535c4ff901914be20344078e591e0e4f7c9d080b51cce2d84982909f2042446c4c5952f17ba2a2c8b48e011c0a55849978df5204e3c8c9088809045e2e7c63b91e323e2502c58993c72b0e4634706906723fa4c1c6895379a6f25574405537999ee20344078e591e0e4e8405a9379260a427c8108beb1bd633dcab58a4b12ee535c4ff901914be446c4c5952f101e4f7c7338b6117ba2a2c8b48e011c0a55849978df5204e3c8c9088809173e4664a7b907b2576502c87f8b132a2e4f1c65b8f312b0e3834970921923fa419c99a4e6799ee20240988387045e0c6c04383b51cce4cdc8a98cbd29ee45c46c253a1a9ae20241c395551eca4e848ac8b61252a4beca7c515992ee535c4ff90192ad63c8c67b8a5f29ae27fc8b48df5151638047029561265e409c404822f2aaa3b7c5899167101e20349ef83871cb23d94098915917ba292c5cf958718f2419c8fb949529ee53e495d91e310164e441ca92a3278e4162791ca4b29ae27fc70088091516202c87a9568a0b34e5c82c5379a9ae31d4405507b99ee0c7483d54d7a9ae4de44088f231316203c4068e591516297c1ea945f2402292c85b928329aa202c8e29151101e39641ea8ed7142646dc2e4953d23be1234a6751518a5214ac509915126fa38a44fe83b92aba53dc95d51c5a7a234d2a6bd56b10164de4408880f101a3964a6b93d1220d535e67b8f2326f22044a6b8131070e08bc8e283c9016a53a49868c77010250cc6ae8fb523ee0cb41ea8ca0a61b33dc5ee880d101e39649ef8f2326f22044a6b934b1e9a2d849e08b27162643e49868a5f1316546c6fa8a8b1c0e40bc81c8beb02620e1c11791c51496407c5cf9317253e5584997904718f23dd29a5ccf702c20e1c098822f063a0a2ca00803f224e441c92b907104c23fd49a554d79426535aa33d3072886344aa6bcf23131627f46ff937d29ae2fac40793791022203452593c115163c8c4c5951b203e33f45b09561265e411c63c8b2727be2e7c72c946717ba419c5ee880f26f220444068b6127be2e7c5458a5f26fe4d848fe8d13254e4c1c6878f5d200e40dc763925d24ca451c94854d793fa3c8c4c58dff29ae0e44407937910224f045938b61101a396479c909121f22c4c870828b28020e141ea918b1bf93ce6406880f1cb23c8c9bc881128ce292c9e08a8b1316546c80f8cfd16c25584997904718f24f7c5cf8e0d23fa36bc9838d12a9af33dc9bc88111496203c9e08a8b1e46262ca8d901f13fa37fc67e8b612ac24cbc8238c7927be446c5cf880d1cb225dca6b8f391c1a47f46d78f2723fe344a6feccf51bf9519ea0091069e4f4f7c5cf9306a6f333dc407831b016a203472c83d5010e4de47938d3520a6469c84c94670f4245cc77c94a91cfa3d54a53915f1c3a33dc1ea880d101e39649bc8d3520a64f7c18d8ef92952529c8af8087247202d4a33929d0e6a469c7938d952179387670e8f611d0a32947c091df0ba617642518e6922a6196ca40850521a942f63d0936b0c2e360c86a8409217a42fc69394389df334949bc517399ee396469a9053259a3494a54546799ee203c18d880d07aa021c72c93791a6a47dc8299466a6f333dc40683d5101e4f7c05a8e5926f20a2c405906b22e65464a008dbf28b94de667b8a5f1e46262ca8d8df515162c4c703880d28be292c80f92012ac24cbc1da90b7010e0c6c7a68a1326f23be4a6a8e1126fa53dc4fe5379901e4f7c5ee8b9f20ce33dc4068f2307aa297ca2f8a4b240242dc545898b2a36407cab0932f1bea2c4c703916726f251e482991431426202c7a683b5010e203c5bb831b1cb23bcc982916321423bfc23392ed271a3cbc70891bb28524d7a8ddccf7101e4f7c18d83b5010e3cbc5b18b13173e2a2c52f880d164e4a3c7f190f923fa4c346898b7f23de2e2c16886f5233246eca9b930e9c232a2c9418e11226d51e667b9143101e0c6c72c94570c2e3bcc98291631dfe463e760918ea28733dc2098f4d16260ed45ee8087101e4f7c5bb831b173e396454594a91ac6491c783914321323bfca3094571f8251e45b191d309462c9c9bd85d30bb23a1488587a30f3e419ca4b94112186)) (q (ReplayFast.packedGroup 6 0x4f7c67b91ff10220ed405a946120a60b040438d7b0636090ca5b8617259e4ee49218e5520b63cbc36e54b1a96220249e0880aa9630a4c9f6880aa23347fc88c82431015349e8ff8cf7076a021c18d8d271e5e52c288cd1191a3a20228eed1dd18f134768ff8cf727be0cbc05a880b1a3a4ce402c93c11d7a204406894610582391a918d23123fd4466ab591ff19ee44649c1881123e64adc76791f7288646641ea9494a33347fc67b93df052648bc8cc80d7253147ce9c1881123e64f0440551f3a3fe33dc05a91f3065e465c6cb8cf723fe0e1c09881651f8e44747bb914d2ad9365e8ff8cf72232365cab9880a9b2f47fc67b83d31516292c4c5951b203e4e0c4088d9727ca4cbca608b612a8a02d48f98387052604c498b943504ae4724908944317ba3fd4674938917d62c4cac38c78a32f47fc67b938310221c6c117832f016a55148cb8d85255e4eecab6908507723e849e88d0719763ad4a9d4c79a9ae31e49b09526a8cf535ca334ee599ee0ed4043831b1e5e185c77254a985f6436a883ccf723fe0f4c4079107102252a472c83d5214236dc946909f260a48a418d956b1af6458c66183b5010e185c405916d259e090c7238d8900a6360c736846723524e340678f2f20b5330e67b8cc31eb552a68838811101255ac9c1ccf7270647fa946c3d3101e4a341ea94a8a51b33dc8ff83d3220e4a3440483b910220c6c4078e5907aa491ca2f90a11ac636dc83783cd1fdd41be043906f23a63e047498263241e461c7ef8c8b025e4ba2946d1ff19ee0ee4408956b251955668299558a20f202c8fb83d3101e39648838e6715160f541e58ed710ee33d4a4a909f279a42849eb8db722c64f6c73b920f1f02284caaa90991a4633dc4bb90032236262c8998e29079a407273bd1ff19ee0f4c40783d51cb2441ca4a8ed7279a4f5c121909f19ea42848b18db71cee3d4417e92089cef33dc9ef94d723fe0f4c4078e59220e399c59383d52006525476b93cd27ae428484f8cf522c625dc73b8a8b2236262c1e588771b6e4f6c899938513fa292c94f951b203e33f41218e2922da0f245ee925924ba49a40978f4d252e185c83392871b0a358467b94d717ba400c545880f010e4c845b094f69ac3358467b8b131e9209846e38cd92565358687c8d6116c20c6c6df86b9274636240298e1317d6537ca59526999ee535c4078e59220e399c5939385200652549e693d717ba2a2c93494d723fe33dc4078e59220e399c5939385200652549e693d717ba21ac7af808716c2477463c906719ee535c801808716c22a2c407932116263d346b05269a4d2075c7a68b61252e4c8483394f7962635829edd1ff19ee090c80183c927b65574a7b822f0262438c1c78ec9199e4da40f5907102064c7c6739356a79b47fc67b900310124f3470b4e67901e4f0473354d7973e4f7e9ef83d3101d47fe1e991fea86b330ca1a51ff901647fca6b8e00a3ff0f548ff8edf29ae203492b8ff31015495e92b862f1dbe20344078e591a6a357c9bc8df50bae4e748f24df599ee2c9c52f94d713fe45a46fa8a8b1626381c7a6902f1dbe20344078e591a6a47dc5b1956b1496407c92b8ec11c065584997937b22164a3c82993df10220c6c317941f29524b340438a13101620241178b9f1316531c9da937d16ee4aec87c8fe3261e47f46d7926ca4af33dc76f9379101e495c6f684890946262c9028d7c9bdb33dc76f880d101e3964a6b937924ae0f5469a880923ee2044043831b234e3b0405a822f1bda33dc9bc880d101e2a2ca6b8edf14be55ac5258e0313fe45a480f9561265e495c1ea880910162c9c589928f1e9a33f4509822f27be2e7c38d9123094e204477a808716ee4a5c4c594c722e64ed49be92bb21f23f8c98791fd280137b69028d7d1316175c77a8ded23a64d54a5c4d7d99ee495c7a68a8b29ae27fc8b4956b1496407c7019561265e2c9c589928f276a43e46be8cfd1d12284c9be880d10123b7c405880f14be0f549ef8e591a6a08bc5cf91f710222d8c18d80872a46531c5bb92c316fe4c2c8fe9301280336bc9365257901a3b7ca6b880b23fe0f547f9ccf7101e20240b0838b007e3fcc72c93df1a6a33dc829803f063a08bc05a925728020c4c838881107924b2c12f8087075e331a8ffc80b19ee203c76f91ff06363e6440851ffa9ae0a6c9bc91ff1022381480d905306160c0470a8d8d274a203c406863126f239642eb87331cf2351492290d1083e39329d2ccf7101205841c38f7726a24e94a74501ba9ae20241c3901a9f3334947cc501b99ee381440793df29ae20248ff88110792021c0b0937920364d4494e8331259645e41d78eb129a63f02702d4d7026220228ffc80f1dbe203472c91fe9dbf33dc5458dbb29ae380cab0932f1012202c801822f101a203c0b08edf16263814593928f1e9a297c4ff91691bea409c8b39379223a03541c381311eee406c9ef8a4b14262e7c72c83d51c6a175c4c5937d276a43e46be92e119ee2f748338b271012400c11781611dbe2c4caae947d18ea2fac87a8e9119ee36ac4048161070e400c0989351045e4f44a4a8f5f29d253e40c78c9f1eae4172748cb632a462ddc74890bb208938d667b94d71012202c406880f02c24de41c381311eee406c72c8e3519ee4de440794d71012202c0b08e05070e04c49a88f772036) (ReplayFast.packedGroup 6 0xa5890ab28864a6aa58c3d3101652c49f694d72156400c67b91ff25364d448e48d7b16c22a2c7ac91f717ba185caae8beb072240e44fe9169203e409463c90ab2536400c30b83d51c5931e64c580b518f22ddc86d8dd12422449464b936120ce47f4a339523063a0a2c1c28c7307aa462c6c283cd228136166c283cd257155769a891c92aba27f4a58900327da33dc8ff90ab22d2407c81286171af62d8454591f717ba4d249979437270a477492e929b2156400c5fb8bf90f2a1e649778c6f1e36436c6d18cfea4bb49747a08f3ea1b747fc67b90ab23ee02d412190db24121bb439a950aaabb52c467b91ff21564a6caae8161070e185c6bd8b61151647dc5ee956b0772541c66e8e45260a449c4c58f372a360f3490d90d4aa3702d4121951b27f6407c98b929f27c955ae8ff9003253642acab58cf72aba04c411793511af62d845458bdd245e333c8429321262e284c6dd83d52492262ca9993e4a6a347fc67b90ab25362024098838702c24d4466e93cca39342ac801929b2392262c30b83d51c594726a588a8b2392433c9e0951b101652c467b91ff21564a6c39980b5114e1cd472c901f1af62d8454591f717ba43d412192091e7e40e45f5934b142652d49f250cfa15647dc86751c9a392284ca9953e5a96242ac80193e519fa4dea9e0d0ab23fe33dca588a8b101227f49e0880b1bfe4dfc93187350e6602d4121920924b24dca931d0ab29624f049bf89fd1bfe2a2c40491f724c64aacab48a1326f9433e30b90ce9af747fc67b90ab1af60ed4043831b23ee4e0c6c4880b22da4b3c8328e1520f20974a2b861905d61bb43705383a53642ac9c190e1281a202c855861723ee4f7c1ea8f7ea7bf33dc85593df23fe35ec8b69065016a1ae46df86e1271a31a439a8e551d454e0eab5929b270620248b590ab25361ccc8fb950b21c243c435c93051d7142ae40591ff102235ec85594b12ad647fc67b8e0326d60f4c5458eef2392284c6d889771e260364a99898b0e662044043831b2226185c1da92af23d2098c8298da49c0733dc8ff94b125364dac1e98a8b1dde4724509953313161ccc70188110372488c88b911313fa45a487586172086479c93290f71a4e3b9c36d8e7f079a3342911d4b1253647fc408936b07a62a2c77791c9142654cc4c58e0322d6488c1ea8fcc9e2747fc4088d7b1e2653f27e6d4b125364dac1e98a8b1dde47245099533131636c44bb8fcd0912380c74a90f09ddf4fb4a588eef23fe55ac67b900329ae20447568d7b26d629846fb83d315165454997943716c64494885938516ee4e0c85589fd20d63f8ca9191fd16fe36bc8ff90031dde52c4a6b898b16ee4dac5308a131e964df45f5930126693ab61e98a8b26d654549978eacaa2b36eca8a4eadaad620449c193ed20063bbca5894d723fe27f450983d315164dac5308df71ba248445b1912522164e143998b7710223c4c8b68ead19ee47fc8b68f130c2e54d41458f8d070a54649dc8faf297e3d92756cfe32a4647f45bf8daf1af6090c7568e47215631ec7a58beb266a47bc98090bb283a4f0c9d7536ba6d60f4c545536ba6d651b487a880aa8db4dac40491ff19ee202c87b926523ce51b4a9a881106363c4c8b68d7b0486349c6c08e4718f63b1430b8e12a6d755ac408936b270640629b5d4b127da400c5b1936b29c655a46dd93e519fa4cbc892910b20064fb4a6b8b63224a202c9cb91ff19ee41aca905397a72e3d349888d2517d5406694d89fd1012284c1e9937d2032262c4bb85d71cf6440c73f54e39426380c1e983d529c54dae80194b12ad647fc67b93ed29ae204418d936b17ba3c4c9c1880913fa45a480f8d7b21d64f9467e95692b0a4e146928beb0c2e441c709880b22da4b3c7238ead006a2c4c87c91ff295233da87ccf4d21f24e8a883d1ff0b1211848834d25901647fc4088d7b1e263d2c96750aba15647fa9b5d36b2ad64e0c408536baad633dc94d89fd10124dac6928e5910220c6c50995591aca463ca2b83d5201d463e30b918f219e4a6c2e483d3234e42648b183d523bd433e8ff90cf1bb6441aaacccf727be4a6c9b586172a6a2044043831b0bae5564883929d1a0233ec64192391c763b049c9553599ee47fc05d80b9101642ae78992cea78352c44fe8dff23920f4c5454c79a962546c80f8dff27ca4cbc1e98a8aa6f74cbc9bd8c789ddf3bbc8ff54b1aad6292a9f6cb272007202c67b91ff20064fb440483d3101e52c49e0881122da0f2478990ab079654d482982c5277251ec74983811dca47fc9f6880907a6203c9e088112a6a45b470a8d8929624adc1ea8ef3248e4c148784ee59dca47fc67b88111db20ed4043831b1d5e36148dc914529160bbc74d4e93a7da20241e9880f27823c4c4089535058a4ee41ca8f64aa6b4f7c67b91ff27da20241e9880f2782204418d916d1e2642ac1e583b5010e52c41ca82932a6a3a4c96483d50e6a0cac92892311eca4ee4a2d8ffd1caa38f48b5940ca46347fc0dd93b906fd494667b91ff0e6a400c1da83c9010e0f4c4078381067a0d1c92892312aca46e411592b71d9e338440e8ef32762362472985292a1239b49148d2f215d516e67b90031022021c18d83d3101e516caa78cb49e273c4c67b53ed85264fb29d1d317274552c6a589003101552c6a5891191016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4004800080a000000040000000000008000824084000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4004800080a000000040000000000008000824084000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004800080a000000040000000000008000824084000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 86, 91, 98, 101, 107, 123, 174, 205, 207, 215, 231, 234, 246] 0x4004800080a000000040000000000008000824084000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
