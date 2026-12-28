import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121892)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da334658c5)) (.fork (leaf 0xce18c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043e841) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6704e)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f80e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619430))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b9370)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d432825) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c436851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12681c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1be35c6785f)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb8d6a236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x124818)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629451883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120810)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0xea1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xced96242)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbfd782ee)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd219c32863)) (.fork (leaf 0x17a2c4568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b1360)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x20220438861) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb6d66234)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd55a3344)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc758723e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c45788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12789e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d636c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x4e01c)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc357f2fc)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b736c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xcad8e240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe45c1380)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1a432825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d479875)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11d88a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb035e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2844f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb5d64234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106605408))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd4da2342)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x6b056)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc658523e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc5388f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e638c69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe0dba372)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1171a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c244)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd7da8248)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e234466891)) (.fork (leaf 0x10a16d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43685d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13e2744d893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdcdb2362)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e27c4d897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb7d68236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x123816)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc4581300)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb836e)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846c8d1)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbcd722e2)) (leaf 0x1e62cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be35c678c7)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1288a0)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de3ac678cb)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xcd593242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d42a835) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdbdb024a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xee19c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb5563234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x6a054)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11f88e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc5582f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e638c698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x1161a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd159b244)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744888d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e88c)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12689c)) (leaf 0x1ae32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x109151) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x124898)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1c234466851)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x120890)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1d434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc05792f0)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2b45582d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb224a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da374688cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11b806)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234467851)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc758730c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe25bd24e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1a2334658c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f879) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc3d802fe)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdfdb824c)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xcb58f240)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x128820)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x102a03) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xce595242)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbf57723a)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d432835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdc5b124a)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb6565234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd55a3246)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc6d8623e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c4578a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12781e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd1d9c336)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc357f23c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b62744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdf5b724c)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e25c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba56d236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd85a9248)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d638c6586b)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xca58d240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe45c124e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xda19422825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc758e3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x122894)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x126645488))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc157b2f4)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c45682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10115f) (leaf 0xdd5b324a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8569236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc8589310)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba334658c5)) (.fork (leaf 0xee1a433847) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a25449815) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x123896)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6604c)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc4d82302)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0x110619268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe05b924c)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21c434867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x102139) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x202384688a1)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbd5732e4)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12581a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x121812)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1a233c668cb)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744a81d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe5dc4250)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0435886788b83071413145bf945a280c4d48a488b7b1e243c88a728b772964047826f01c916e6432885f089116de52f855710ca20da2dac61914b116a626c84a08b1f247c4938a728b13232c2c4458d86820d0c205458b8af222a42c4c8cf0891161e30e8a588b0b042c08684468b07285c50684a88b0321f444084108aff297410a8aa3042115f60508a5c8af7215c530457994c622941bc88a8867f0ce419a840a867b0cfc19e840a8aef3bac77d45218a4234f22bac5211a7515ce2908d388adf148469b45698a4234d226fc4df1899158e26f8c4a8ac3137c624455589be311a2a3c4df188914262848c3e8a8b142461e45438a1230ea2a0c509187114fe2848c368a17142c60e453d8a16306a29dc50b183114e62858c168a6f142c60a45358016303228ac515177514ce28a8bb88a6314545db452f8a2a2ed211ec23d172914362868b848a5b14345c145118a222dda272c51116e913865b384e109ca2d62295c4e116a914a652b87da8a4f295c348403d94a200f2292c87f14c9148e38a86870db9148669880011a65147e438887514e514764a6894f0821146e36e8ad70db5145e5c68b8f0a2716a404a8a628a17304422e8c128a1330cc61a815d82ba2972274cc1f153e3082271cc4f0d5a314226fcc410922310a26bcbfd17f62f4454c8bd280172efc00585070a2a2fdc26b8bab17762f2c0058515047a2fdc26b8bf917be2f845e88bd3178e2ee428b8ba689af2fa45ce8a97173d002e28d851d0a2a2ef42838baf0a262e6c2868b8b0a16137c27184e90a12135c0058ef91dee2c6a005c00b1651135e26b8b368a1314245a044e989d22d3a271c4e316bd137e26f8b6e8a17142c5be451d977e2f3a28dc5150a0e08f45f18be517a22f4c5df8bcb17762eb428bcb95171a2a445c744e189c22d0c2258b4489c313845a34515976212145d94507847a144c5cc423d8a2a145c28384e509c22da45b58b6316ae2d645a98b47047a2d1228bc51116f114562868b868a27144c288850b16f5144e2868b888a232dc40018b728a1b2dfc2268b808a17137c2838b6c89bf138c26f8b5c89c713a42718b4c89d314242748b3e8a1314242858ef71dea2c62285c00b164d142626b8b348a0f137c2728b5a89bf138c26f8b4a89c713a42718b3c89d313a42838ef51de62c5a283c00b164913a626b8b3289cb137c2708b4889bf138c26f8b3a89c7138c2728ef31de22c52272c00b1645138e26b8b3089c3137c59c84e109c63bbc7768b1089c7002c58f44e189ae2cb226fc4df09c23bc47778b1289c3002c59044df965e135e52a8b2a8017294458e400980122b5400544cf80122b4c00544b380122b4400544b180122b3c005449980122b1c005400780122adc0054005800a2a0c0034491800a2a040034485800a29fc0034003800a29f40034001800229ec001445d800229e4001444d800229dc001444b800229d4001444994ae294c537444794aa2944536441194a6295c535440b94a229545344409949a002a203ca4b00150ff6523800a87f3289c00543eb944a002a1f4ca1f00150f5e4e0800a87ab26fc00543d3927e002a1e7c93d00150f3649d800a87871fcc00343a18fe2001a1c0c7ef000d0dee3f6800686f31fac00343598fd2001a1a6c7e5000d0d2e3f18006861f1edc001430d8f66000a180c7b100050be63d6800a85ef1a8c00342e38d42001a170c69f000d0b7e34e800685bb1a6c00342db8d32001a16cc697000d0b5e33b800285ab19cc00142d38ce2000a167c5c9000d0ae62e38006856f171400342b38b86001a158c5c1000d0abe2df8006855b16f400342ab8b72001a153c5b7000d0a962c68002850b162c001427d8b12000a139c585000d09a62c1800684a31604003424f8afe001a125c57d000d09062bc8006847f15dc003423d8a8a000a113c0070a860012112c0070a820012111c0070a7e0012104c0070a7a0012103c0070a760012102c0070a7200120ffc0030a6e00020f2c0030a6a00020f1c0030a6600020dcc0030a6200020d8c0030a5e00020d6c0030a5a00020cbc0090a56002a0c9c0090a4e002a0c8c0090a4a002a0c7c0090a46002a0b4c0090a42002a0b3c0090a3e002a0b2c0090a3a002a0b1c0090a36002a0b0c50d0011057e2858008826f1394004413389220022098c3d7001104b61ea800882570f4c004412985c60012091c2e10009036616e800481930b6c00240c785b20012061c2d70009030616a8004817f0b4c00240bd8572000205dc2b3001102e61578008816f0ab400440b585560022059c169000902c60b38004815f059400240ad82c60012055c161000902a60af8004814f030c00240a58182001204cc0bf0009025e05e800480fb02ec00240798172001203bc0b7000901d605a800480e702cc002406f81620012036c079000101ae03b800080d301d4000406780e60002032c06f0009018e036800480c301ac002405f80d2001202ec067000901060328004807f018c002402f80c20012016c05f000900ae02e8004805300bc0004027805a0002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x200c4a68982862f13241b142a791822992019c03314b908862dc883481eb0c5c5304033804a0a9c014805f00660c6a01bcc89193d00d666c822119b500ce0198037004a010407a82a7020a00a452c8a5f0cae009c01a87810cb2000c225899f0bea298c3b583790d560b7a3bbc8c715ce2302153c2a714ba1c2c5334765915a298a152c2a505a61042255c3dd09550de652f8a590ff2174c41a86170c9a16e215bca590c7e0de430942a7854e2972158ca59056e0ac43094721898207ba37ec6ef0dfa1b6237dc8d914e50a9e1538a61078117f675184b11d490a9e013803314b200d43c080f5008200dc01480250bfa000c34e877b14be29644cf86a705be1b6438b871b14be15b4390879f0ba20a9c2248a650fa21d944dd86fb1222246c30f864514e6225c3bb45fd8526009c2fe87008f031e0c3cb87730c911dee07d87008eef236446347658ada1c843cf85d10eca0a9e15382af0c951dce559825c8ecb11242dc87d10ff6217234ec293020d17f601a8a5f0066296401b800300521e0c35387650e4219fc2fe879f0ba2244448a891b0b0e298c53286510c9a0cec4cf82df0db2112438d87d10c8a231c46c8a73001228d434e47658082009407a8293020d19ee3c182910c9119be14e810681eb03d43b2462b8f0619ba2fcc4490f8a22b207aca5d01ea00a40138a5f006a112c0018033006e17e44cf862a8beb1a6c52f85a30b3617d43e2867b0892104438a86a50db519ee34d8a5f0b4619ea3b8ca9502011cf64f78af713e918ae3158701152919ee2cd85f50f8a104433d84488c57296452f86570f061a9c39e82df14c618ac3b5c39b15820e5a2fcc0250052009c01980370082297c07a85f9152a29723b2c0f500be00a4012831a8ec3374c6f4475f8d5626dc3fd86ec8eb738fc24c8e408e9326dc4c647259d8a1c923a2c29902011d0656184a88e7f0f8c251473d8f061a6c52f85f50f8a168c2cd841108921abc16f472794c2122418b46978d2e3b3a392c6971d990da61b48a628e4324d4532471f900a20ca385c3dd0c1112ae25a84aa86f7297c1bd83a110611c0612f8ab104b51bfe52c87830ba2185a37bc7830ded1bee52f85b90ff620d237bc6b505bf1b6416f86d68c7f0acc31f468b8d6a28e44c4463f8c7e112233bca6109020c62186c30d14b119062e6859085c30b8c17086d48c3f247448583988bfb29642f8867f123a0e62186c6410cfe19bc32c40f5806a00cc52c8037004e00a422585fd14ce03d433b84fd0d56297c4cf86410c3e19bc2f786d905be0c34300461f8d56297c4cf87830bf61b6416f861f061b26dc186467794ce13e453383e30c12297231fca5f0c7e0e04418462b8bba1fe430b8835055e16e230fc3c114c10c3652f87fb0d3620d44c385b905aa0c342c984108c1f12ec25340f581ea0f0453040f58bfa299c07a803514be00dc01980270052112c3078a6709f20fb43048a5c8c1f267c3fd86ab136e261c30e8a5f133e2964320869b061a19dc0e8825a8c13299c26c861e8bfb00d40138033006e028c07a8029089617f43078a5f0dee140452f8a590006267c304868b04b62ac412f460f878229822fec5fd0c56297c280899f1476183a315c3c114c117f637d80a301ea009c37f8a6514be00cc52c844b001a17f4353899f0c551bfe12d8ab104bd1bee1e08a6086d30d9c55c83688d17297c5328931133e1a6c52c80030f061a9c32386d905be18fc31687d10892164c315463f856618fa304ca651262297c30483c50d16096c558825e8d17242c353868b0db11be64db89848def267c3fd86f58d5626dc376c987161e2612374c7170e3629ca371c4b10dc51b9673a84391ced1b8e234843108ee124a351c6e90dee1b62350ceb909963aea34fc85b15c22162345c71b0e2e29944888915123a246c53183990c8a0cec34588c311ba29cc51a87a10d3b26ec527469b94be20cc57f88308d33237453946979d9212cc76545f98bf22962349c99f0ff61ad44c246918e761ce42084671912a19c2347ca33149d1a2e532871b0e2a19141a684488d0b297c43189a31069196632c8a588cff29643c185d10c2919f62eb86148cef29643c185fb0c2a0b542ea84108ceb299449288c48ce7077412d46419216190232dc6ab131917e632b865b0f0617e2338c893082119be3cb81d104b9197e430886314e517d62fa8a5e8cb7296412f81010f2e196630a8ae90c25195e48e890b073519263cb85c08c8f1b5c57786d486f3297c15c85b908920de441846459432286c539464388322ae420d461f94ce072c30f4641922a24745318337073118fe1bc84488c5b29944628b0b117d18ae4db87fb147214744c6462382b6120c0d4462194c2214c57f88508be329643c185f08b17162c531461f896e12a230ec5010a0a18664cf860f8d56181e4db86058ff6261218dca6106362aec18b4603948a20144c2431b86362982273c4b309cd18061e08a608147028c52e45ff8532098a2fec8950baa1cec2c845fb8f061ad42f745f98be22964080839b0ba2247430a45f58fee17ce3df88328be3296448585dd0c2917be2ac899f0dad16ae53084490b721f4442c4093812616ac53140af882a10740578435088d0d3645e834d118517b622e87350d0219e22e5c15b0849172653387350b8f28344f645c58e521cb42c445c388ba) (ReplayFast.packedGroup 6 0x215a300c80510161fec3008396815302a452e47b9889a02843dc413988ba06040aa8138918309b40a481ee8b2f0eac4604591889a165c2c849b1899e28ac5244605933e18124d5c7ed1312123c53049a188ba0f8409f81388fe31c643f8499d889a028403d47c78436050c3e387c0932b07641498501031609923f5c44b0fd5263e22687b8930f2494498839e8d1f11740bf815702710026004868e8e5f29642ea872e8c9328742e58a5c8a331e0c324449384de170221dc47b096210ec1918492890f121c00483bf09e6146230bc061005e041a254ca590c2e2b8c2c3416b84ba2a9c1304145892210dc0a881ab028a05aa252ca6709522b1425247718ee204123c3c78714cd0d361a68a648d3f1a7c53040c5890a03124bcc4a914cd12862508a668f5f001c3d7436386c6298a3ddc0010f7525d625889c4896712cc51447f5800a1fd2428c85114c1143e267850e81cb039452c49738c2a2962309c61314b125a630b8a58915722ac53148c5918a299245fc8bf14c9231e4638a64914f229c53142bb80020aea454c8a914c520ee41d8a5e907320e452f485b90b6298242cc85914c1215642a8a608933117409c436186c2298a1b2c36514c50d9e1b38a6286d70dac53143d989320f624b3c44d00f503a60748a5881c3038452c40e381c62962073c0e714b100c6225803085cb00141724965892205aa4acc4b1092501c600180708a4f0574293467988ba19e2107c20f14b908361068a5c856b001c15a42138426297218ac31514c120c64188a5e906720cc52f4955899e292241bc83714bd0c7618e8a6086270c4c53048c39186299245ec8bd14c9254e4f78a66928f27cc53349418012293a49fc9eb14cd24f64fa8a66927727c4533493993da299a251c4a314cd24de2268590926b002428c444188761104538455d8d56267c36d453b8e36268c36d45318aba297a288c53b0a6230145fe8bfb126a14c460284d717f62ff4603865517d22fb45eb8bbf0a2124d652c81128a6314c449a89370a622efc2888bd9178214bc40a85170a5a139441f852b16a22a1c5a949378a622f4c5eb8bbf0a2124d65e88bd7177e1442493c1c512470a4c13245f59c0617d470248f9875e240c1cd46ff94b2156437f48f199061c7464248ef87ce102a27ac00909ea1462311c065007e188a2a4c44b0ffa15ac2a448eb93122c044c0483f907e2d9225cc4b91d7d23a625c8ebc8a6314c45f945178a2e2e4240ac8151741229653187cb122e229241ac83514bd239e0e787f291cb3a642478e9a91c707b455081f091b7122c23d8a709183298c1d78a5f115b1f2c45647f3889a0ce43f948b99c06234470248b3867e0eac1cf48b1800a111a451cd17052e345243ecce9198a3332433cdab10ce36b243cca6712de25cc4f6487581c22962438c15b085921be52e8213041610b403a87b490d726643f6486989fa0992431ca0313fa29ca2cfc59d0b3e16645318a590756038242fc8cd119229ca42ec87f110616a62d48a6690af27c4429c87f14c5213e52e821904252136244817308cd1b16404855110651ade35886b708210a5e14b8a5c83c309d412e41df83c2077c205453582f60972285c37311a2298a18cc31914c1142636286c70821141e225854889d31b0435d841089bf10cc321423d9b560cbc6d6400b89d2213426f85090a1a30c4285800b177e08f45e3853509ae2f6a005c53509ae141c5ef8bf50016303a426c4e318b513a66378c6d109a13a462e484d8a1a30b42a285630a7b138c62c450d8a7a21342988bf50a1a141c5f0484d981614c45f88be918122ff454d8bfa8a6314345ee8bbf0a2313845e1450d89c208f45e444e18a622134427850d0a2220fc270484f8a2e2e4a426c815174520fe5b0805b16c520be69180071a4920ae6b180051ac920966b88a5f104a35c41778d72904b29843ff8d72878f38cc1e38e348d433a3c2b88e9089731a8475d84b91d711a863508a668a673b6c2678edc8a2b3b8c0048ee48a0f08f45e68515102a141c5d5423d8a66209428b823c904b20545d34517971a145c52c8091171d207e532881f1aae0b446aa481f94c235543ec8d568417082c52e423b99b208ec66d4815973a028c5cf480f97f62ff4400c6690cca11223f9c08700f51fc62a986de8fdf244c4878a728fdb262458189828fd7173c2a685488b9b17342e784108fd31fec4cb89868fcf219c52f443f9cea10fc73b42db8e1a0b6c3f2c27308911f8e53187e1160e22aa3f0c8a314c50b6e38482db0e19084652e815304211f7653389eb160e27ca10ac21514b91f6e4c18af31315129e2538a668faf25144a38410897b282c25e8a668c9f193c22447d387820e6a3e7c1c70392102a30dc61b14b11f1e54981ee8f83086c0a181f08f7b07640c585010526096a261c4c3043e07b23dcc1c900f51ede407881508211ed621a8437088d1ece437887908911ec612e8265156a1dd23d6c8a514c5084610d82128153082c10880a90f57087422347a78cc629ca3bdc9971006260a336c1eb151a07ba2b8c9a114bd016e02d857114c119ae335866d14e51cbe2cd861480671cbc3968a728053200420840258066297c02f8029004a1dec30e831a8f17174c47e46a19d723aec3508a0f14c51e1e65787470ea627b23bdc03314be187453083c08beb238446d844886f3))) (q (q (ReplayFast.packedGroup 6 0x38a257dcd3f0f9a3502561c43315850ab646382ad11792bce2198aee95e31f2c4ae4aef84f209ac5384aeb92762c3c4a9423f847e1c42573cadb1071024e04985a701c119e633c841095cb0a6407e4adf9bf6383a56ece0f1c3d28d60c2825a90b7015c51a4673852619ca3e8ca610b7211243e8885a95ab0eac1cc424b8dae092c36e4ad38d6e260a552caa514c12b462ae8acf95d61b62565ce5f1cda39ea563c3c1072d142e2858446958710c4538429b853629c2560c39d157a0e6255cc6a50d52104255accb719992a965528afd15692ade52f855715652ad65308565136e15ea559c99f156320d457c8836954b29842b289b710a92a7e35686da953716944574a998aa2104223ec43108fa10b254bc599126d2a461d5839c950f096c55282609507155c41a82730db1152e2a585069503297c4cb87cb1066093c41d45f994c6162c2c485a50bf129fe2c484490f8a22aa53eca6703a229ee25d84a2909b11b44264a7994be15644d3883294ef16cc49b447988f2119a53aca59122a156452c85a70f1e25ca537c26b050e098252ac78314a929b614980fc94d7298c50a88a494d3104435c850694b7253428e85090a0d295e3be8a558d4e1dd2529c73b149629243484a5183ae07544a44a4f8a9e141a35cc6bd0d7210420bbc17708152936148826485b7214442a834b05b5292e35986af082129262a8850692a30f841ef840a87ef25441fb8a66948f1afc4db8980948b298c2ce8a1514c61f2c2df4a4194b2168c32685b494771df435a87748997132c25a893a8273076409c45918b5a1642289c51314b123be35a899913190f961f288ee946b00e40b88030895712ac5334a2d83ba2972514ca67096e07542514a2785820aea0aac155093106ae0d581af088d28960478362944712d42564a21852209d40b78264931f020c4c7486b8d6a21aa50fca67140e250c49c494b8bbe24da1d9c3b3122e298a4a4c2f305ea102a486c94912961042484c90d14bd1f363e68a5e8b7f298c48187ac899f242426787910b7d287652c80e9151e038a50bc4470f6a053c2154a0f81160392505ce591cd515567278e2b0aa9271e7038e18937337746fc49319bba37ca451cdb11b8d215e6c28d9a905f36146d04825905e209241fccdf19e520ae66f8cf88bfb17f4664481f9966332240accb3199d151e2a38c9e89c7138c63d47a998c231ea350c4e318e915a66308c748a5f145c4518db28a2f145c4158d9c8a2f1a8428b852f0ad2351a350c81f1b0d145e34a85171372342a34ac641126233d2320c61510ae338230ac5fd107e332a2fec5fd102a32d22fec5470d4232822a3c53f0a8e322a29fc4e30a7e31da271c53709c6318a03dc44d010a076c03d4577912a166422687370b6619021e8c791099e244c4d48a1314910aa63d48694808b0aa4022433387a20cca09ac3d10269010e1e8804289c313844e344bd89c22fb425e8615180514de27085370aee2fba25cc5fd097126fe4df84b8938717f44e14a05937e270a4fcce731d0127d67388e8093e739cc73f49f19ce239fa4f7ce551cc927b672a8e6293d7388c2b749e99bfe38524f3ce011c2527966ff8e1293c3374c6f549df9b4e36f24eecda91b7927666d48dbe93af150c6c8452199fe14824eacd010a41273e66a8cea939b335c67649cb995632fa005c00b192d27260058c94938f2fb429b44e1938e13845e249c797822f6228aced30a29158e76885148a8b3b4c76b453d9da23b5a286c50d18fd14462868c7c801714340058c8089cb1394632450d938e14f42b185450a22143461749c789ca31aa4e2c4e518cd145676a85148d2f3b1c34b44b99d6e12e24e1ceb5097123a675988e893833ac447445fd9d1a17f24dfce8b0bf915d674485748eb73a1c2ba45739d0a15ca2b7ce310add15867178560878f38b43ad83c71c711d6e3ad8e4491473664415c81f1b05150e6a885428a8335342a045399a9214e2412cd450a5d207e2b488251056350c40f8d58905720ac6b34825904a35d2290cd130a4114b6688852c8a573434295482f9a12145a2b4c9b90ad220bc68388a31a3120be4178d26937333c4498ccdd10af331c41fccb1102b3274350cc870a8f31cc29fc4e318bd14de60084bc89c7185427185470a7e308c5ff853689c7138c629461597d615de5e08bd4879b2d4c1e6453396a20f3228ac5770a2a14cc77045158a2a3ba22bbc5770c2a14cc76f46158a2a3b9a2fec5fd1d421a8474b45fd8bfa3aaa2bac5751d3e1a8474a45758bfa3aa22b9c5731d3a1a8474945738bfa3a9a2b7c56f078e38f22b7c75b1c9115862b083c71c7515863ad8e468aab15541e38e368aab1d6c72145438a86155440f8d608aab20ac6b74543904a35f22a0c5410a86207c6af4543905635b22a0c8251af514e629c8541103e35722a0c82b1ad514e64128d788a5f14bc29c881f1ab514e64158d688a5f20946bb45218a4214bc4518d208a5f20bc697452d8aea14b44518d1e8a5b20bc696452b8ae614ac4518d1c8a5720bc69545178ade145c4518d1a8a2f20bc69444e589ca15842888c290a8513962718c56897b12f42aa85410a72309225ec4e318a90f3629788150a2e14b4272852b107d0f2e1e58a611262299204aca0913f212f44ff8a0703d229cc5318095011e29642c383cd0c29202e25b84cd0992) (ReplayFast.packedGroup 6 0xf1a606c0590e89029e04b80a703d9302e03c809903d93026010801914ba0a4c0544c0794b216d456b861a965f1c645974c0585c61122601ce0306ee381256ecbfd17f6045a508ca1112a91f9e6fd8add0ac11f5e6d587e71b591f0e3eb87c30f750ca66d68dab06522afe530886714bd271e6d58abf1b590cb6194832d14e11f9e3f3832d14c115564e385548053201c01441138226199452c4c01886e054c55d4bff82ea05e42054a85950a29623ffc4e913010bbe1778a610ffe297a5fccac30242049c3da4bf78ab21e5c36b4bf58246111a5f9c7b517e307a403e81ee97df33346714b818ab22e025f6c4c9011e07ca5d8ca5917a62ec2565c75b175a2b2a5a7ca0d169d00263d280088f57086c3d544ad866e12ec25640c7884a031c2164beb935e26d442f489194ce13640e584a4911b223444884108883043c08884410b092cce2358b32898707142614be78d522f962a68506888b111453845498d5215223f5ca59121615644b447598d521faa0e1ccd90eb2336a0e0c1c1038629c25f1cbad1cbd037e06f80db03d12f860ac8aba97bf168c2244bdd890610b25edc5eb0bd21042547ca6305862a3a2dfc08f012216fa5ecc0a311792a3e531836b151e0d92393c0590e4d2f5e02787708a271dfc2d38972812302442894bd5809e111a54aca0913ed083e52e8213152a083a5e7c27f03d12f361958a70979720145a54bc9933e26325e3c28303d12f1608782b497871a9c36e45f194b215642f84bc1820201cc07e4bbd82061dc404f804f0f692eee1d5833b15812ee653384dd14ca223c49d4bb781c201e4071447988d211e2327c64d0c9d02b60f480ad03d92ed6087811114e1053e0a7849897671a344cc86d694af1e7c52b473f94ce12d439f47d9813201e40f342d18fb20b445304bb18a6e2d82581c4b7166d2bfe19f8ad495c713f450f49eb9222246c53949d794c628345a849bf94c62b8c45345338a6626fa4e2caff13d515565818aff0aa915ce2998572878f2bfc1e348e591ca2712412cafb104914e657d85388a832bec2a0451195f6275a272c8e50a21138e47284e4879b0f3447284e28a1b2394286451791ca2bec1e685168bfb23941e685fc8c2b23941e686148a5f0f344728afb0a5e371a350c3cd11ca1a8234ac8e5079a1a52320c3cd11ca1904679454791ca0f342a3453f91ca0f3429f453791ca0f3429b44bd91ca0f3425e49cb8016272a502c533140912e629984b8938714cc4e145758a6615d23adc5330eb527be58189ee93db2c0c4f6456195fe15822b7caff1c4a15ba5d7cb031ca12eb65818e528f9b17542ec841089e7246c4aa42c58f9a0b1453142a189b611fc1e282a109e624d25d5c5d50bb214725d4c15909312e9e1498492974b1dfc5c94ba3888e1ed41618416974305fc0c1840a973f056c10945cf8b9e1b042834b9d94c610445c787bf0f592e6e2e786c1149d2e660c5818d08152bb601a8ce68ebb1fc42a9871915d91d663ae875908912e5e2328e82972b01542054b938f3e1afc3ba4a8581ce2a140724b91914e2be44544b8f9112222c20840d981b2111a5c6c6df15db2bb436c4b4f920e2d3a5c5c505147205aa5c4ca63011e13241b04b8784de05aa523ca39148d2e1653183ab06d12e0e5fe865517f52e063c786d696ff0a4c1304b7d879a239429f88f1006d2dee49288fc96f3022410e81f0965713245954b779b3e2dd66bf8d8896e336dc6bf885696df1a5c4e0872516e11fde3fb87fd08212b4e4cf8ad2939309bc27e816a801723944e48b7518e206cc5b7800a96eb144400541b383663172581ce4b07ee3932472cc1f02963082299c8e514c226dc74d43cd879a14c42994afb95f62c0c5314aff9c52389c5b98aff14bd2dce48e8a5896e33b6428a4b6f89ca143253fca7f14c52db60bc8b5896d705ec240846696d317945b3c56714912d962dc87b30635231652c8275007203821c0c48108490d2e1a583811189012e025802500612d8e0c2818713052d865fe811317f52d7e2f085e508212d7638c8b5b8d562b425acc05516a92d5e4db885096ab00e40184b538d021b5a5a8ca630f9a2d3e2d387ac95c72b8c3b24049804a01240184b4d8906119a0b0c417082a05845614b4b933e196a5a4c185168f0a643804b458ab2267c35b82de9363266c4d84b4385822cf25a0c83506b220ca59fc6ab16692cf616682ba923b247452f424f84d2093c3094b3b895e12b2573cae710752ce61928446966f1364256407b814201ea59ac7150d0e148c56d86de966711a45384a35852228d2598c3bb15dd2c6e50d8b1a965f1c542244b2d8dca39ea595c08f163d2ca67348e78897f2b0c25f84e689c3131428744d79bee382a25ec4e109ae12f2206c40d08592c9e298855901c12a966c48d9e8083039402080e08367320c0d98c8490cb29844328aa48eef1ddc5324b2589ba13645754abb88522aec2164b1194ba2c44137826105252c8e72d8e68959f2b3c36d4b218a7a158a11fc23f0e112c7e0a481e8963b219455b4b17929a2c5a58dc9b300112c664cf898285671d9415987ac962f1efc3dd427b84f609d44cf8522962b0bb4173840a962707640ed840a90ab07340e7840a8af7298442a8afd0af52c460e28a5c8ebf267c3af4b079bb23782391cc830e463212581cd3f058a350257fce270766)) (q (ReplayFast.packedGroup 6 0x22aa023c04700610c0e18187709a570f041cb40ff813e03fa694c149096e105208ac28f022a312a693c14d093114be2c684a28a2f326419d8bbf0a2e228c4e3852e96df220c4e18b6e94432c4c5104d23806a330a658cd23196134964cc86b51305348e503808f14c534862b689b70e1920ae415852a9a3f15c44c14d1d828232ca68dc9971286260a5fac0a500c62fd268cc5570891334e5338885188d326e0a48cb2938f36544e38d9691073b043cb8ec28677370419d8dc114ca220c6e1433b94c60cec6e1487d99a621f2393c15d0f2e2aea2dac72714c1161e4cf868a847316d456c8586846b08b452e4155847208d4223413f827e055264ccc9903a6326a576ca5d198a33445764d1794ce12d419b84a28e7f299c27c83370e7d345620e8aa10831344e3d588e287670ecc52f4d0f80c2111a222c4450d212b2e28284fd1279204e7078aca901b2f8c736417d901a204c208417782fa05da3e3c7c71a1d344641f88249a1f1eac223808d03e1343666c822919b5342e1498a869a1309fc5bc4d0790fe2992682c3c10735340e1e0839e96132efc5f48b610a7d22fe53282a7161222fa446c411111a1eea5c7cb8f14c52ec63d582148a6f2efc29b8bb09a0332e46668c0499ff26f46d147e194c624542d387e0959730f45654cf9900620242084b83828e07aa29bc537097a2e0c5f44cf594c60e6c1cb8917112e1d925b4c80716d133ce0c28a4c99e3024404788a699db06040c4858c99d70ee41d3839a815f111c16180ae949f176c5274ce98a56338c67b4ce1893e126c12e4cdf83a213f412e4cdd878e396a2e0c26d0b812bd657a893e969f0714131436b969e298a04bc363012e0daa57dca630b4e335a4d0c159134114ae57d852a904b2bec412452d95f614b24eacafb13a9148657d85208a2f2bec28b452f95f614ba66bca63141a1eb257acaf5127933562e9890b11f9333e148825a80a7014c01847ff936e1ffa100c20103f6238a665c26d1499332652c89150ab225ca2e3ca67110a171a572c05915c9331e0a4826d10aa021c0f44cbf911e24fa65ac147086e106a659c4c903d132c62668a0903d1301601a8ce28497092c60286dc95b736ac6d6823d167129fe36f8adb0db90826104822514fd32b63bc878514e52f7e5ef8a62995328f4652c73314ad02ae055842e9943086c0f74c9f8c260a0c1304bdf97be162a3e4ca6311961f22604c09f1811327610f821914e1325e00b80110b19325604f8c0e9927297410d8153041d26ae24089aa9517298418e8a8b0631324639a87370821322e72d8b28991336ac3d98dac990f29842468059062532062ed851c98ff0a4c5434455891e11544c44c55891a172a56bca67112e24fa520ca5918aa2b5c52040cd8782015401880cd02012bee68282831a05143657d850d155a31e2286c50d19212ab66418c85155a31c2486c5d9149d19e6486867898fb09b40bd892698f7094422440b783d202dc0f54c77811e09fc63ac1e918e72abc0f342c985920aea2e5c4d90b9531be533833d14f52d660be8b5898db177c2f1841098d7298402c83c1062531a62cd893698cf299445e8b05117d0e6647b82ef0731302e1e58396818b111c3d5808d00eb302c053807501893196280818504c91dce13a825f8ee6097a631c3c1162a1daa630c26d10aa0972526c1c51499317e2e8877498b726dc32d48d584de097234cc8d50d31316638a86890db90b461688a64912f225c53247c98f9226fa62bc26f04b9315662a8a58984b0abc6124c558b46193430d4a9383de2a4c0f84c5381062e624e6c9cd198a33424b4c903110a23f2157c969055e25ca628c26f189f07441324bad89fe299a5a9c5df0bc614724f7c1410d1d21de6d58dad10ee297a4f6cb55089600c4208853116a515be2b789ee8a7315bc4f6452b8a5614e2272c4e519212bee2868c9293df2eb44f74543975a39822a0c54115f6150c6c94c4d8a82363a4dec5411b19158671085608f2f137452e448f891e26f4530428385061e5c52c47c383ca1f0a5f9c401080a2fca5d2c5d1174930fe280826f030a29325a1c2e7066a2d0a512ca6309922892004c9b500112b8e2828ae2977313645dc4b9f94ba13745cf4b698d522da25cdc3df16852c5e4018b1692971cc42ce894a8d8b1b1452f487189b221c25c8ca59075616ea174c2e9187d1d664048b9a82e3014c0b845498ace1d62222c5510a9110fe73a8e77087e111258dcb9114c524b64968b1a95632ac452f47a991ca1ea2507ca0f14b12bae5758a669897027c0814c1d983a297240bc819102e1042624c99f1681311e506893a87e30fbc1f8840a988b1ccc49c4c43940e299a620c7cb14bd30fe1f78b3c987b387c2b04c3b89ba24f261cca67129e172261bc56d0e1130d60c18c3380ae00c2618c27104ce29c2617c51d127d30b652f899f0ab220ca615c943140e24f2614c9511686102a613c55914bd30965a08448984721fc5334b9b8ace2e6a2e7c5670b9d30865758a66983f112c5894c1d852615fa509ca1312a9306e20b841d029615c436b4c1983ba2cda0f6c26f03d9305e1e083a294f31f2c53c4a8982062a2408249c5938a27b260acd811b11304e4028a5e82e305c45aa4c1186521f5c5384c039806299445c8a62981f040c545810680eb01bc03a81ec975f382c1e3cbaf1c36) (ReplayFast.packedGroup 6 0x2bee48a8afa8a8b131c6a345158a8a14526e9c8051486261257ec8c315fa0a9a6e8ca430bce352a256c1cb0959355e6ab8bfc942b28546a24dcf8ad624326a2c5a51a89158670585609b9b0a445a74dcb989a368a6e4ce0d0ac136166c28c889537233c54d4dc794c216e43e885650af520562d188149b8b2ff43358bfa9b87168c46788ae99eb0abc2244acd9b1635fc67a456384da248a29ec53d0ac529ee2cd87ac8a27296448a854f0a2507c60f88966860729ec56683029b832b342514dbf897a15a2697cda310d336e4651460f86820d0c60245a98b1a16a2181c3370c1d077e0ef886885fb0bf41814d239afe33d2680c7d5111133f66fe8e0e99eb20bc6b88d3110ce365c42b441d9cf21072448c3dd096e224230accaf0c2a34446918640822b045456140a98042027c0544b6f844608145ef413d82ea04f24fcc5431cda1b9473d89f916dd331e1a08b3c819b0bb406649ef802a003466349d587c207344f7454193aa1502290c5210a8114464ea85108d2f148428845458d2e151229ec6970a79272e69789ca994f34bc6f34ca39a5e3792272c4e5194d14362868ca68a5b33f42964c8f991e328a127c24f14c532a63b58cf48c37186c52c492b8ff224aa5c9ca391725306e0b68c1a827b071c09e4817902e298a104c227041131f62808c7c987f179c65447c383721f0a5a1c3db02e611b45a64a4f838a30fa11cc23914b1201e4038a4e88ab15c422a4b1787be2d0a444c889162d14a61688528907f340452e4825907e2092409cdfb102529ae1d58a6a9b7b07743c94db792062dea6dac50919f226126d9cbb502052f5e0868bd69b6309d43c9455f8142102a2a5c55f0a952676041899c9b5f0cdc1d58ac090032964309820910011fce3f98c629b53013c08c8100942312dc25142c79c1e37b46fd42bb858e0aea3dcc0a101f9026e04387b880ff026c03f491992322842665c16f19951906320882488a3114473a40ff822e03fa6d3cce3105534066628d008fe702843f94da19bda37da6cec44903d600143d54d9b83ba0a4c4344d998eae1122289c51314b1364e41c8b0110612d3e1368b4e9b23175c2ed84109b1f0eac19f8ac09a9724a46a54b1f838a342a184c4b7163d0c1e183830901f925063d28940902b233c4554037806e205241fc5fd006a20fa3c5ca37100a24a43c54b2189fa363a2b9c75b0ae62c8216dc9070ba60b6a6c7c1dd1a15135e26b85609a6336dc6984a9d94ce14746c6499b8f6a2aea474c3f707ba36323c9cbff12451c9616788ae8c9f102c5898ba889e728ac4cd879309e5186e32785cd0c3512e65fe811917f5107625c85730d2e23a42a287250a2905b620e8a9d082d04fe0b6813e9aaf2fec08d8d5698d331a42084d8d94ce28e46224d878a0a13f449c8a0d14cd36162488ada9afb35f44124c0597fe0972458c29d01f908b66028a5c8453336466d81c3045a08a44584d838a8639b26bec877107d35ee6cf8d708b830a4c2e04d79898210cc20b4d779472123c4a186bf11d524ae4958b5f12d104960928bf896db0bb45b64d158ae23452427c51d09d223aa146ca5d051a213a67dccfb0a5932366468ca2961b261458689809aeb05d44d04d738526098a09ec13d175135c66da8d309adf299c5068737127114ae6988ccd1b6a338c2954d6d83aa075c20541f183ee07c26b5cde11bed33de0eb8b148a57367c67b852b1b112abe557820c88a3114473b4cb9806e32e26b4c1c5118121de01b881e90e736ac6d6887710e629ca6b3c57311d21c926b2cd8b1b3d358e6fb8d619b6a34c46f043259b560c946d64b7196e234c240bca07102d357e6fb8bae9abb33dc2954d5b806e32e4666407f80fe259a5b7c75b16dd35665338c910b8d355e08e8a709aab131c5384695838a130410f88c088a71a54412445188a2114c2234d5384da337a6a8c7150d121b6a477ca39128623ba023c04715dd353e35a8bc88b23177c2c84d4d84de249a6a5c903100a23f26a4c411129716cc4a54d47875a143a19dc857067535164678b1a988b299c5068c449a8720144c6423599b208d466d4ca5947232926a0c09f088d12660a084989a7f0a4c12d4b938d222e4a5e4c7fb179134f62cd86b69a7715644cf82de9a732cbc3884d378c9e12a22a9c7190aa61b6269ac9e5138932ae63886a1195534ce48e8907073509961438264998324543e58832964312e44748b20995723c401b4b719b2e362c6cf8b70928324cc4a048178f961eb2384c4dd09b224f20aaccd902aa336a16dc817125223f216bc6bf14c215b43cf892f0e120b6c16b87b6842b028c10a4a7b94ce0cdc53d4c9982a62592605c97712f624e25dfc14913c12cee43f8a6489a3256c20a404789a22cea012c025008d2df64928c0a96431a5c3928b209383270439244af94ce12bc268897893c313345038414914732645df8b7c86770cec45149cb867627823b0c33b0ec10f365df83cc8bfb2efc64c85fc8c2b2efc64c86148d432efc3504695977e326434a4641977e32643204547977e32642a3453f977e14fa25ecbbf097900de64c8036910732644e5400b9932002c6558cc08d2f220c34b472591061c92698c33b1b95329e64c8ca6994732646514d2f8676373a696c4cd096e24e23a4c6bf132e28e44a187fb0e910d662dc857a849f093c2c4844906b2)))) (q (q (q (ReplayFast.packedGroup 6 0xede52f83b594b224542ac861286970164533887f0f6629743cb815b053a1dc46ff80c701fd08ee52f80470efa00c45338d37091229740ad8a6510fe1ecc26e86491bfe031c5ee82d1047600c453380471a6e299443f8b53188908ee02c829d0b0a32543b8866f0f6a08ec1e580a3000618b42c4899f0d4e148a187c147086e105a067c51d1a9d011e02383db019e297216ac7f91b6d0a7e26084e6851b166c66442819be601d2023ca5f0062299c0238a5d05020b5439d873903a629643c183db14ca056c2448cc90ab224544cf80910952049c3288653061e137432280c717ba11f41468e0908660a7c2358401080a2ccc0f583b90f560a6c028831b0fee1a12187c3db091238241ed8a5d14ca00c4533804705020b5452c878319920244244899f0ab2074c43f829f08da11a4235830f05a21ddc465876d0b8d0c3e6fc8435080210140f587ab193a0a6c02883b9063d0b5652c8d3705a71e7c52a4281949e29720efc46b09d60a042a2404787b6011a0c0c149179d04ae0a381e6808f011c52e80cf8782016414e803114ce299443f8bc10ee234dc2018489053e056c09582cd05961ee468781a90d4e051c6ff84370e3a033c3cb8c2b083104ae6fc831f00c61ed2067c57108da11a42358a5f019e29643c180d38ab21b62067cbd7176a1ed4656405394be24542ac80cf0f7e014a067c5d50f06292c3e682d50dad014e1878832808f29742e88a4f14b100c60c08a590f0600c41f1848909f21ad4426818508ce15c452f8559122a34ec2fd872f05a6385467c87bf0f8a0c943e68cf4808b0cbc59c40318062060452c87830bba061435a8a59120e0f8c24484fb109a119c2b88c1318f500c61f18d37091213e435a884d030a119c52f804509f206140238059158e34141e08341181a033c069803103bd011652c8559008a297c52c89150ab215c427c83e30dfe317c2e386250c5228b43e28a5d1062299442e834a808b296452f8915078212241f184f908ce11ac426815719da35b419b8c0d0736012c029812b076a00f402283b683bf0a640ef4047808e0f8c27c818508f2122435a8d370bc61df45168a5d0f6233ac438829f15e5178e1f1848909f20614233815704de07442f1858d00962fcc4388a5c8bc712dc27c83e3166e2972023c4f90d6a18243be85df0bc6299424483e3030a119c52f8571008e0d14573880314ba077443884d90f76100428e8978808f0f8c27c8ceb072e0efc0238a5c8c1318247114e2581ea03041894609896e13e4675848907c60614233846b08f2182424f8a5d053e327471288708c1313e41f1860914b93896202866c9c4713e425b83e31c46072c52e4e23966e29726b6c58d19d9336649c893d03a62e7a2bec57d0415084e269821298df0b343244bcd8ec2279248cc9a512312b366b68c6e95070a8c49a47858106102a14dc7ab064e327211dc173035606a2118ccd919b608ec0aa8231064e2f32093c785024d0a26144829a864b2a0c52f423d9ae22b34192823d02aa3442710cb2f0db116d614185b49c3f1c6436d4d379a6e28e45334e1d85b21b6a705ca0d0bf132b6269842c8dbf32b436f4c7b94b2297c66485590fd6168c16f86d9168231ea6b1c8cd1ac529e652f891514f2297a69bca391a6d171e52c85d10f060b7c2e34d498596111a3ddc7bf1a921eea69bc89114b933767058cdd1651171e52c87831a6d100e17584028233299c3998a3d0b8d01d63d58075088d03fe07f811883ab24540ea4e1b922a156434d4c5f8f06317a201c6b5080538660ad8bdc9a1f0a7402c848907821ee40808bc11a1e06a2704c1850a02119a517c7ab0afd049e4898a2e824304840938446988f179c4948c469ac723242c485571c11100e2808402988f00a44b447b394ce1ccc62343c7878e358c70545b598e62f1a243c0410f55100e1ed8a5f090e296448a87830ab2100c5338a6510fe0b144cf88330d3620c442682df078218042da83510f6528be5178a0112a9385652f89151be930ae6158a66890f293c52e429f89b60a7c2434df982b610aa6a4c2d118a92ca673386e516512b9e1a2894b0b0211742c6805713d9011e0c2829103ba11e40238c648b0316046a44189831237e211bcae714bd08ce11b8233088d384e395885e8f6720543d943d982220f62707c15117b938360a881a89c1300cc36c4ac785d62b1a450c8a11bad01d604480749c0f20c413986da98a3297426c815b04152fbe65b8bef1ab912663d488f1191907562ac872e830313ec6284157830207540ab84989c030b4445e4c958216325205fc0bf01920c526ffc151086e2aea6f9c21b1be51ee60c481810f72102a201c3ed080533b61e08396880713e417584891bfe33b420184669bff297427c81cb096e2cda201ca5d0912100c4384df98302102a6faca5f0ab2267c67c88329be7051c3364c51830a0a646284df190fe29926f7c4ff1472299a6f5c10b1895338e671852c828b05142234de987ee260235cc6b91b9d377e51c894d129e36d2697c9bd1a5d144e52c85d90a25046608c8446961314dc6ef4b0594b22f4c58447e1960a1f826f3cdb9139537964338d809bbf1ea4646400790e6001c6084c41988220ca6eeca611b2a219c19d4ddb874e0eec1ce4dd595b612146444d479a8e2f7a663c2e7198d351e3e289be9317262c37686c10a39) (ReplayFast.packedGroup 6 0x1e3c2d38ae90769070e0e18a5d000634342234b8f9a322dba106c87f1776298a04cc2ef100a1fec3e98a6080e701cc04c820c939307444e4450f8122023c5c7893684f309e4287488d88221f544464b7382f21dca4dfc943137d2bf657e8a6496df1aac5978ace96d717d4001850a932b1404491899503b6252457f4b59962636c2012c2f5004926fe50489468c471474533417185ea05c2038c1af009a043401d862300e1229e45389bf01220382595c4d907ba30020f0cbff03c12abe557820a96171acc5244b0389522aa45d344a794ce37042534aab87ba111c3da8c98907b1f1441e483b84da313a41bca390a3a2c62273c29d00b206a2227ca5f106e20ea10fc21f089e139a534c27f165516b6024840a8b2b16542d68936942305cc5a6408d89920232460ca1114cd208e25b81d11181202e25b880b14cd156e208856714d113962728c830a1a138c62e8aab190911ce2b88472807b296452f855b0079208641087c5104638820f8c1db03e12b5e0148ad68cab1fec5b540cf9472033a07fc65501fd20fe53189151a8d158e0e2856285b721ec16d454783962c0a256c3ed0959083e2a3883e80f3004403c40b394ba054c10780b315752b162a38b72847b08f4530460f958a183a57dc87b1a952b9e3998ba492b307fc64d4621835a18821fac2eb12b10b4e2e882d285ab21ec16a415787ea055a35ec6bd1b9d0c0e1818a66902b20545314a159a8a298a4d4cafb14c5267650a8a628e8308945b744a194ce1d04250494794ce251c58589388e7b1cf4533484785de211a31cc2970c71049e4d4812690b70bb442d49198f2a24620e4c1c91339280e1788b5889e7280c27948919122299a1f9c3f3198d252e440894a8a17142c7014a9191322a5a4ffc53101c1269617382ed16260b9c58a8bff134125564cf86ab0dd924364a188de8b5f0c7401f83128b27164c2d746b99a46297a243c9a513fe121a274c4910be913462478988890f1e544aa445f88be297443f8a63112e0714264848710fe298c2648a5d038a223c741850114be333c4cf8893112a13a444b8559121a0a4c04d8a610c0226dc2b585ef09a228e435c80ce89a3052c1498e830a02297c3de825b129211642308b990c3e0b04268869a890f29641d58a25011e09bc0f682c3090d235652c8041050115ae141878304c1118e4db8bc888bf297c52e888f10fe298c44a88971d0614045738a5908c62fe45dd82ef05e60bd45308b1311aa297c43f8a63111e3a0c2808ae714b22eec44b8bf905ea29741798b1315220f2c22f845b08c615ac1688cc9086610c46ed83c515de248a46acb6b14722352573c88f1d06140452f8ccf133e224c44a84e914ba21fc531889718aa2e042ac8bb3082233e40a5890d052629846e784c90e02026c22c846115ce2e625d2ca39174930a628e844b1851333e52e8c7d1d0533262178aa3085524b63d0892c8def267c2ac86f6995b14242088cf918da292264dc6b7133e315264cc2c302d9316e0a484c918e6326a164c21d059112b627c84d90959142e7028c030a15309e59786da97f3140456a41258f06309c36b411f97f2049408f87b497671e3c5d94c558d022e02486c5011219305e1e080591781118e7418463172e2b5256cc10b141d100e1ed850105d6100a486c2eb1a550d6653089b706b1023604681ea859302340f342bd857a0b2241bcad9106d15ae2b58a60837706bc0dd462190121424486456b8ad626dc3104c138582105a5f9c87b1ba122961e0839e8ca7298c329859d114a34125f0c3ab1a052f764a18d2497632ec452e405788162e8402b81a8908f0b444238312880b3ab42024bd98596315258cc6b51631237e4cb87da815702ac21247919c0a380c3c4879111af235c46f8a72979f13645f04b8d94c21204166831286970d2c2234b73907e35725b5c51d133e316a59cc4470f6a383a59bcbd9020d2a563998a9495e70a7464a4ae785821052572c3211939214604880ac8e3f016c428436b94c622141b5466d8f321e8442f414384fe1eac03a81430cd9041652f87cb014b297c4cb871e80f32e84619406f80de0414052807906c901be037807706c92b5e2088b5f1491292e17788050ed529162d38915115d245e48b8a5e945b1ed44fcc4470f563262035c06b072d25661778d1b14bd20fe29b88e518f2323441f49078d4e2cd2458c559134e1b82443c3ab182d1cc63988936909b26644c144a394ce12dc1ee84a28fef0f0457247c3922a370a320ccc50c811eee05088b08f73020c0c047b197d22d84350478b94b2245439747779afe377237fca590b460ed22d7c5af126d1b7e35386e90dbd194e5318887148919461958958875f0ebc5b94639814618e407e46299216223c3c541bb83761b62312cb13199d138623884e08c1313bc27b8a708bc70cdc56b454585262c4c54344eb90fe299226eca6709f629f2254c26f038a2dfa202ce6713f1100e2368b6a88032e646a643b799f21f0c208423b8aae2e32018c2eb0061011e02282cb062900c669b803114ce011c11d83f7188a21fc532423b94be08ec0188a67008e34dc2448a75076e00c40238d3714ce08ec3998a56876f016414c83c11be21ecc3cb8dff17820404086858506971ed4165842e8477011c3be823b14b2169c1db823b14b217441e08031008e34dc244834b14c9)) (q (ReplayFast.packedGroup 6 0x138c14180dd0d9a17dc24c853717a2138c03c875f14c103763c1816b136101e61e081cd039e215458a839b01ba01e44d847e394c61f8c45482c5177d27760b785fe81bf14dc5e884cd141a2efc06f80bd1a051b3652f84e305061e0c4d889d9133e1b340e28a5c8d9b17fc3668b8b0d5a0bbc1738985136e2982366c9b10532297c0b58c650a0a1b324ecc5011691194e53083c10ca51b364788619191a298463c83c10ca631c22fbca3712be17dc4948a648bef126429b8bd114ba17dc30884e311fa0a4c4088a6107820bbc3c188f10a3232342548c79072631c40e4818302fe194c20546c98d9a1b244c149bf899a22a24d8cc7111e2229a4d4c78319de24fe5768cfa892b1e5c24a893e933b09b46024899875e2b0233ac0a30ce911fe48b871f01f911de23b847f14e1165644c859492f3006401080c492e332ac40f435794be29642ac878314f21e2c67c435586ae0d540f449638b5e111a35dc6bb146e350a274c4e90a1510f621e8e0292c30b2c21a8cc892bf223c532495d896e0f744bc492f93b227744e38da28ad314dc2b4464b925e192a49cca610ff6371a3e8ca610ff61f4248bc059078203f246bca430ead08b61168d5c914f31e464647099a0e1c2244dc4fb1ad9214e2648df2905b0f840a7476594c61d9448b88a690572c545f04361810a259a064cbf50b0a03241b0429f8042008c00e84b5155507ee0fd81f703510a1e143829514e1063e0c78c9d053d20660e2826f04c10a3e1478db28fdf298c43d87648fcb297c2ac8c488e4b297c4028a5f133e1c923d2ccd119cd034e4cf80d28f3b1e743d28a728eaf201446f475594c236544338d7a8e4b296452f890b0ab234ec1928c248dab26dc61b45098a1233e468d46c594722f72346ccaf006a114a33fc9990d1506be02881af035119e66048a5c8ca729841668c868c1f28e453345f3809e0c522dbc8b9160d128653384d9094116a62d48a668b4b153c2d2445787ee115c68f45a59982297a2cbccf91305151667c890c893f29846cb8adb13bd110e2fe8035105511064df8a66887b235c70243fb87f60ffc0f44409828e3282203c5590cfd0ff60a58cb287f31ad462f43eb93fa286461043e9922a17ca1ebc9a70d1a2e021e7c3250891053e09d814e8787225453b43a1929e14743388a76857f156436b42bb857e0aea17cc5c51c250bde52e815b10dd0b8e61c858085c304ec69342dd9032141a167c141175108d6220843d08862ed20e1cd11046a070a139c47708623322134ca67085a29943cb8cbe846f052c0a4864683c308941028223099a12dc2648bdf10a6299a0cdc2e310620dec3f2403394be1f2c01981d30e661cdc39a8a5d19f2385452c86ab04de2dfc28085051a3500ce3558a5f141207845d98ae304e600cc50a8a6480671a345d98a5f0f9628244a181e1100620243fd8a6115c6257411b82691272254c019867908721c9c1ef8407145609cc52e89a914b20b74137825f033616945d98a5f0f9626a452c83e90d1a28241678b730a890b3e0488a5f0f960b3c44d83c30892155c70342cf8f96165c3b28b27121e1ba436d419b94d62c6c1cc83c3171e2ffc0cd806701c109ce3fd8a6114960f02019cbb30ff62984571803314960f02019c59d089a28244a1868d0f9625745d987fb14c22b8c1348953087224e44b88a2b080e0fa411b89a91636335c52c890f104e09bc532899d14ba097c13982dd0e4e16241ef803317fe1b6a139c26f07860714130816b052e34e2134cbb315c609a43fd8a6114960f02134ca5d0d1a28241ee89430f96257421c8bb3100620243fd8a61164a09a433c815d157509a65d98ae305de2824329424b866e288a11bc7fb14c22024402880305de28244a1868d17661ad451c8d8d152a297421c88e9179e1c9c33c844d0ca6318a0f0ca5f0f962824346894312ba2ecc53c8a59081208dc48b8913121e0b3c52f82371206243c489891714122ecc53c8a5908121f2c346894312ba20b41eb824b0b6e09cc1348a6103c20fe43f78a5d05f21b8436a86b50d862b8c3b941e192862ecc3468a0903c21a343c487af0dc20a5c35a86c315c61c020f0ca7307d227dc4a98a390a0a2b0413783430682127c67081e1153d092e3e5868d12ba0f5c41683a1122e296412582e10d1a16943aa877d15c62c42170c44912c60b8c3f787890eaa0b8437080910b3a09fc35a86c301c21adc01c800115c63182167cab1156e0f3c5048bb314b210243e5868d128625741fc82f7059e0bdc3e58bb314121d5c22483c304de33c459342cf94e6257c22485a5059e2c6c52c826f011e2c9a1e7c5310f961a341378093164e1d54678878907d629cc4b0858914c9092e1eb83a107f20bdc6cc87ee846f28245d98a5f14f210243e5868d128625745408c41046e1b141d0824b05ee11242d2872484971f2c504868d128625745d98bbb01222964298824b07fa0f3c2cb43fd84de2c9a125ca0907fa1f2c346894312ba0e845d98bbb0b4a11244b183d714e6167452c826f012626c45d987cb14121a344a1895d0742112416e85c3076e2b8c52c826f0f12299445a89f712a6297451c81d107ba1aac2a3860f049526c62cb8a588813250c51989f70812196a1fec3d107fa26c25ddc3d7115e1d541f583cf0b792ece43f8a64974b0eac5934ae99c36297a53aca5914ea) (ReplayFast.packedGroup 6 0x245440b4adb9912297a55fcadb157d2f1e6f3831913952efe21b8bbe81f303e41894bbf82a6109a5ddc8f11b7e21da5c1c21b17052ece4348a770633271c6cf431586322af418a4ba599f220da5bdc3c117ad22766eb889d1bb129ee531888b14f52dce17584891c1123de47d88f718f52d5e141877d04b900a652f8029059e10425a4c18d0095194e5308017002a2c543294aad89823552386c2ef0e1914de29b8c8d191e2ab42b4425b8532096a526cba104de29320a6c71d029a259259bc08f17492c4601b8ce911ca2c2601a8aaa944b0eac5124b0789c612f462e8bd104fe277257acc8d0366110a578c2ef100a0e7a490c9211203240447e4ae582de37321f7c4c918ed0e061f782cd07012b8e2408cc895b3269c578429b85360cac3d548dd99f6042214dcae5053523664468aec896712cc46e88d908912ade2b488768bef298449285f69557330c43b495b94be156448588348e4329c464e872090e329746628035199a338a134c15b10e209a24abc95712b61a6a54fc81116ad110e2218c8d191e2ab46df4a95927a26c2540cc5d11e22c2249fc883127d273e40f888d139a2bb44e743cd927a0f3253bcdbb194529ae6dd8ca6939736ec4e54a2b9b72329a497cc4d125d26f66268da492f326f4497452d99ca14b2472cce51ab913962728cba9147139465e400b89ca002a286c50d197522362868cbc903f143400547a99146207a29bc5370f5112f629b88e4888712f43d44223844628aa0c7c163031d083e10784428a1f06b428746af947a311a24cc6af093112865ff84a08d77253c35d417d82fa22322adcc6d0ab51b4635387990ef21dd21f3c8050da103de17580f6829f0f9c0c5814e92bb007c4bc45958bc216521f4c95d14cd0b3e1f48a5e838f071c1674a4795b2296233fc9430cfd087e260821e841b223c106454787ba151a11ec23d14bd116e177845a92b32bd45334621837218823fec1e312b11af63fe86bc947f1fe45bd4a2b965e1a1c370493f939a24fa511c7fb148d1d1e5a98ca48e871d1c3a1864693ef12a452e49cf99f6148249fc93f0a412686355897490df297419a8339067e2544589815910dd25d64cf895f946e20144c147538ea61b5a3f4c9b70fd1250652e8cc5006a273a49ec4bd11c924d65d08a4c90d728e44a1886a8f4b297466280350f49237e1ed896091671834223473d899a12dc39e48a990fe299218fc48f063d1dde3bb8a5e88b7123c22d86ec90af297c52c82af0dee1f94224409b8672026a23fc29d08fd0ece52c83b301c920e61e086d28fc7156460d47d388da05dc23347bb8ee229723d7c10107962cda3c4ccf916311c3658c8a5e8da701643dd46d185de1fec5f08a608cdf364c52f41db809a19ba04ec7890f5d0206040809d0672076c4b346cf89b624d2366c021003209bc3d58089038a238a365c29319290cf6533833d14f906660cc8a668d93155c36c460d828e1eac5f645f794c21fe46e342af94b2156415745d3811e32ca191ca6106460c7201fc03f00c61dc22e7c5dd04b515f66b88d31138e215a1e4c3c9091624d22b6ca6310fe275a18bca63010e0c5a281c36706ca0ebc162883889eb09fc3e044a19626268420544998e721e7c62f43878a02315a14bc53d0a0614520e4c2eb0fa5069e14984810792136c27a41a594ce21fc3d941a394be24543f2419987da1282084c92f1afe26f207bc2ef11be297a060c10d009e042203cc783018201e44d888e50a6e2f443088a5d095203dc2e98a3f12be06644028a5e833323f44948a6481ef13f4533407980f21e0c62e816f1b9a297206fc32315c90306060807918ba1e0c06f81c514b9037e6858a5c818303040e28a5c818301e428084fd14ce14140608a6118ba1b4c36580df05de15244c1851d089a269452e40df94ba01e462e80c114c21e0c14189dd1362239429b8bd116da184430586d309fa299c28283c10f2a1e343678ba702ea22cc52f80f701be26d45328a1b1281037e1e0853717a22db40ba88b314c606640ce850109fa299c226888b17fe299452f881707be1f8c06f8beb10be1eb416284190872255440d897481ef298c03c878f05061e0c62e89dd1362239429b8bd1174e066468481950c22182c36986cb0a0213f45338505018229841e087950f1a1d641bc884f091e03dc5ff81c90106299444b8bc717d626fa07bca61059a0f7c2d78961145903063c180c114ce068c07b8078834726c4472853717a22974581875f14bd03de3c18c5d02de373452e40c180f231743c180c100f21e0c62e86cb0d9e0a0c2b689b703a213f44e48261052e1c32060cbd10a6e23944d8816f1aa501e627184990a6e2f4403c80c114cd0376086803b01d503063c189c9136101e624c853717a2183430885f700f2225c532887f14c60eac06084e30da21d7c52f40c194c22f841778a5f133e2894162883280f3138c36886cd093214dc5e8860d09c60a0c03c850501ba13f43c1878f136227742ff8ba1034e113404185cf01820e1c07b89668183030428e875914bd030614c8083034615f449e86c9034a0a6406080a114b90306084858501821d7c52f464b8ada192a368c78313b226c2364c4cd0159030663580c101e915f63cb857c8b9f0bbc2e7851d0d921f6c52f86d10ab90e6e205844d01061474696818081bb071452e407994be))) (q (q (ReplayFast.packedGroup 6 0x13c4394436181420d82236c75b08d9251656f88829027204c26a48f789aa14f2476cd9514c2277c6f289788b0f16546fb89c50b0e220e4f88c3d110313c440688798a2a39ec38f481f938a30f440bc9f1101a1cae2788e7b0e5314f438fc75b09a91ace2fa87291849150e2a189f28c6b150c737460d97c627ca2f1cbe31cdd17666fe8e108b2b37ec4f445879bf63842291c81f1399002e00589cc8a1f220c4e644f19d5a2812276cead1385135675689c0897f3abc502446d9d5e2702231c6190ebe2eb21eac091126d0e761d7850511da0e720b1c163097d0f1647688f68763006c3064227959a299a009c01315fd088e1138222831f059c0c741e383c6143a036c06d14b90e6662c8a5e85ef110c62442f59102298a178c4f107890a6e2eb8a9084871aac23141c7902e298a06fc0df053500ce4cc803282e713b41d841718bb21aca0a2c2f1169104fe5578a5c82731cdc2ca410787c2071a039c505073101c60388a5d0e56299c083807314be04e4001848d02b6299c51c8a65034a21fc61c8c4511d2252c54e864919f22d4c168829102e21b1c51c87330efa00c44cf89450aa22c2c5418a3b0db20b7c1ea86348273298c573810700e6297c028848d14ba056c038872b14ce28e439983ab162e1df435a8291028a06bc0d48a570e3a018402e85df16a629fc071813f0296092417583db0272012457f417182de06ba039c72b14ce01c45738107091a01c452e872b14ce28e4532829100e6069443f8c4511d2252c3cb86490a3a0bdc1668c1e80e701c43958a6700e62d4c65241459742096419c8ac080e701c43958a6714721ccc52b85df00e60f6c09f8a5e80e701c43958a670e6628e452b85df14c60eac52e8291020e12340ad8a5f027e0bac5fc85e30f2e040417b824300e504fe35a8a390b0e2c6438185ed19f1005609f83db0a020bd400a846c820f01c43958a6714721ad45308a5f08c62d4c65240c789aa10b2038ca5d053a056c291807116f620e4579848d122e216c3da8951085a25840fe814480e31cac5338a61018e148c52e89b700e2297c3fd8a82818f29740ad829d0e56299c51c873314ca1c7c1ed8483018e148c38f817102e625ac52e40c794c6069443f8a0d0f2e19240638c0b10f20b440838b3892d709d44ca471f94c21cac533875f14bd148e5108a4f14b9076e24183db0d6a1df40ad829d14ce28e43998a65034a21fc5068c450f2e19246058879018e25ac70c82d1086e161408387b50006076c02680a30ee20f2c31685230b11041e6f5810707961c7a510ca5d0e5628845bd8af314221ad43be8a2114ba297c41c8a63162e2e84246815b09ce1c744cf8a310db128465338a6510fe2842518c26f166d01ee19c807a9443297c530872b0ebe299a508ca67147229940d288e90f2e04023a9c26f166e1d4a4a2c99f0efa28c44a247558e3a1b62395c4fd0e560d041a18a4d14b91cae2a38a5c8947043402687ae82031234080446d88da2524508410b83a2128a03bca630216022c544807717090f361e68c8c8e5317d4394872a8aff297c6bf875480db0284036857e89ab1e5c7008cc880e305cc14e80708793028c6d942a389aa0a8c1e446f194c21bc454f413f83b20f8409f44c585ce0bb43cd42f58a022d0c17a8a20876311ac26283b104f12f9652c85dd0d6a1c92359c6b317c901ce0398a0e9283002c4a04c799afe297c5308d9510ce34ba509cbd30f611d566c48754928b244c509477b928a1dea18cca2b063229aa334cbfd0cd22fea37cc6bf0df112d66ca8a611b9631e2206c4fd09690ffe1ff840c906f188441b45ad962a16b2644c02300422afa102c205040e2b6a112c225044e2b6a642c01900362afa641ca630b122202063c93b07b61e5c0634c7b8ee20a8411a4c7990d237946264bc394ce1ccc5e1482f9afe1ae44178a6a98ef2ed43d748818b3a220458d4c6b94862f6c16a42db94860b6a632c58d0a8d12d61ee84b4915f283443f88ae98c300dc6024c1992162262604c57d1bc12bd663c8af4978728e422049a393461b625a8c73314cd1f866628c0914b91bc63788bc28f4732e4438479b9072102a37dca63122a0b143f08b5080d30f040348b14896b0cdc25a46999bb221a225ac4b51831113e162844e8c7735c4535463594ca1e8c3cd863b0c6a18b434c86fb089131664888861106901a603480fc98ab177462a43cf94c621fc1e74c55947a28fa541c6b5133e28e44c248d39afe33fa37dc8d30df504066ff834a81ff03fc080472b8e5617d21e2c4d5078a2a0a627cdcb14ed31366c48bb2989323c465c4c479bee3372604ccb91811310665c80368e571cac21e4c3795ba2afa386c2eb0e192ece4de8bb2984b1a1c53f4993935a264c4c24107813e042c0834b9f94ba1eac5cf40a994ba006405441db803a006c2c281da947f223c51f498187ee1b0c23089809837297466280351af929de5bb8a7697df00d45f74c09999a301601a8ce897eb155c5ae4bed90f617e211dc9a718b22cbc11d844891bf120446f40af996a02ba1e7ce0b14c5068e0d183ce9453267c2a948c194ce0e5c5148cf71181096e27e825a944b289453149078efa241a157c1851699088652f82af044128fe4858a3e97bf23c44124bdd9b1620ba5e4c46d1a5101fe0e7807e9553098c5548260976329746a08bb0902f) (ReplayFast.packedGroup 6 0x26e42ec8e670dca0f6c72b8a630c2e12b41bb44158316063452f855909922e5c3fd899f08b208dc20a82c5067e187c41943779bda0dda2c3c9e70b0d185e52f84c90c2e06340c58b9708b2192419f861e8c93297c4cf8a61038a156434d82c5082a08dc2b582928c2f1c0414945878a72158403545738ae629843af8a5e821713f4085457394c6299c19b84fd02150be66ec82f8894737b42ca8df70bb2207a21fc4bd136110ae733843f094501364518aec802b005452e804d02de373220ec299182d0d862bb87590a3901ae7338e570dca205a026c04d0ae601ac1fb836114ce161c52e8a6510fe056c1ed8ac9091a2834384842705a230e46b78a5f111210aa1b0ca6300d60f841ef85870ae60fdc0268a670c2e29745328a5f133e10744018809089a1adc6488361128d185e03583db0ae60fdc52f899f0fb5172e1df84f70d9d161e5308a5f002a267c03583f70ae61fec5b18a5d0522124a20ecba1083915ce00a8a5d0522141440c44b59286213214bce5b1cf62ca4276857509aa0a5a244ce830d0d12163c780d287170e2c533447f8b2a27144f88a5f1d06161c2788de10a2a13543ad8e7b101a30f456f8e031c0a300c4708d851ae2367c30c8d9680d700540358a5d0522124a004ca1b00110be66ca8ded05f2299223ec485174511b64cf8cf90fb510b644a8893085733e4569441d891a056c148899f00ae2c542058c330a621aac38e8ad087930d345c7438b946e223c4ac42f99b1212d46cf85950b0e022e4e28de113e235c42788c85040a1454274881280d7297c4cf818700d606140268a67146e25d44a78379030605fc532838b011629741e4804d14ce223c0c3818512ea253c4cf8a3706f2201437684cf154e26b44d9884b12560be433a891687930e441c4408b871601ac531808b14b90e8e166842a87232d7c57d408b933e061c4028185009a299c51b86ed091e25844ba894f06f21c1c04541b793ca06da045c183030e2c5c0458ba1089a2b5a1c5c04d14ce29840c2875e86e71e4421e86b30e5a1b221b0c74f0ea5082e27883a2810b135428a407399f6372a035c0850ff62984401804d14ce202464882ef14ca060c5538073141a21fc6108a5d0f2e12341c5815b0c92082c23e842d059a10cc5d0844d19f2147461c8d87171633ac03583bf15dd01ce3fd8a6110060134533880919220bbc0c1817f030e0614531833f075601cc5cd8ba1089a33e428e85c30e0623aa042c99f030e06140268a670dda29940428a0d072214141e88b63079205fc0c18a5d06e60e445308253067e2c5c5d08360879326bc37989b505f20bd428e8551159d0e4600a8aa7103229721c5ca6703a62c4c6378c2086e7013453381850ebd02164cf8187030a013453386ed030605fc531833f075602140c2804d0ebe299a042ca611582091458b8ba1010a2c9c1b9438994c2194c3cd42f9919223342de82f886e71bcc567436f901a39ec3ad89e7175e271472d85431cd210721b4ce830eb50abe73d8574855b297c3fd8b1c80e3399c6f68c4f15be30f42b78de11bee01c2134c8cd14e508d6623857283b728ac18c8867182901c65d78d830dca01c20dac36f06e229c208cc99f16dd01c64f8846c809b272400ac04d023200540188a60802b01c400a804d0bce299452181b4836f27144a24015823206dc00a8a5c836f01c45328119009a00c4530892510f6290c3be848311d229740ed85cb036a0b4452f899f036e222444841b797b61a0437841b585aa297a08cc04d00e2299408c8bf314bd06ae5338a190349046608c81ab0532305a08cca6100e201340da8a65148621ec5338119187225346358a5e836b06ac52e809f053a077462841ab809a06ac52e81b516f628420dac04d00e2299443d8a611022290c0d5811914ce253461c8bdb124a23f448288ff034a1ccc35a89930da219120d5c1ab00e22994026887b11d229745958bd916f6111a0d5ca6114be01c435a8a43136e18120d3c1ab1c1a111a026c36900e230fc0268a5e81170a6464a8b7b00f62c5c2238b13174220b43cd404d809a0ab4244807114ca0da41ed888f14c62974148815b030a05cc0d384e701162f5c0db861707960ef40518ac3018d022e64a896100b204043da84470f2e134c66481b505a231da03bc68114fd01360388a5d0522013403b83891bd501de1b4807114ca2984156888f124a0f6c52e829114c605cc026850107220e24157846900ee1c7c3da40778542056c2418e19018e134c1e4404d94ba0ab453183690e6601c451e829114ca2984492888f18aa0eac1ed815b14c605cc0c285010542022c21b8431086a10cc11a80770a02120c0c2804d0e8a06a41c581b706e501de22380771662283a045c2a10906056c53087f914c6332470c8269018e0b443cb84d30146132c045810f06e60e2c4b7847e8e3f013463d47059bda161a25fc9e719fa14e444144a393e222021e6c4f110f10e8e38f851486ef165449885391b92205a1b9cb4d07460eec59942ad86d21ccc0388a3d0d6a267c4ba8dd306f2253c5ed8705147506ce22181b30799022e5308a63118e0ab43d784a301160dca1b4ca6709fa298c53383dd03a2345a045ca6301160ddc1b4437380b621642dc8491088e0dcc547446d897e39ec236853c8d0f27d439542f99ac61a1c17c8a7e8bc7396c2a185e3165a)) (q (ReplayFast.packedGroup 6 0x297c4cf85591342242c40289d30526117c25d856b14c61d0416f81a2828303fc52e83f1195e2f4421f8cb7097a143457688710a4615044978a5f0ebe365c6e5864d1c2e297407f88f114ca3a0c72b8c711172117c6f68dd713ca29dc4e28adf187a0b6c07f8e1714be299445c8a5d1bda117c6eb875f1b2e033c6578bd1087e32dc25e850d15da21c46e58a7715be30f472b85230a8224bc32689e5138a21fc4cf86ab11e233147418c7114b21e0c09383f917d212ec11a8c5d0dee28a40698de1082a1c6c5b889d313f61a340a0868a85b733bc16d8c1b16e2378411a43f188be298a0a0c9b51b8903fe35588f1195e2f4421f8cb7097a143457688710a4615044978a5d14ca3a0c6388a5901fe33bc0e28a5f0ebe267c2ac8d971b9619340a089a1121620144aa8b1f05260b6c2b58c1b145234ec37e8d8b16e217d44038ded06322b7c253851d1bee175c6f089730b3637620a0ccaf17a210fc65b84bd0a1a2bb443885230a8224bc52f875f1b2e372c32680ff19de23c452e8e831cae31c470b82db1836362c5b8831909ae23c46578c1b0ebe365c52c8559133e1aac52e80cf07e237846f18dd70d4a35fc0a043f18dca385c74183f089af37646f086e51cce128a0a0ca5d038a296419d8c89190a1eac14986c90fe615ac55f87b5028205360a686d88933279c5d789c509ad0b6e5e88569163e317207fc6ab019e296451c878301fe0b6c5318a5f133e156406983790782292c4aa8b190dfa1bac5d58a5314a90b6e0678a59195e29945e8843f196e12f42868aed10e2148c2a0892f01fe1b943c186ab1cae22e452f875f133e156448a878b1452365c7338dcb078219346f689e505b617744d088051ba61bf452d42db94b21e0c51c8e831c2e207c56f8c4f1bae1dac525870d1756215a07fca5d019e126452c878314ba299406785e30bba0b6c1e081c504da0a4c52f89a10ab220142f887eb0f16255441b83f70122123c02d87c112c203fa2f1ca6511721b946578bd1087e32dc25e850d15da21c42918541125e29747418e57019e385c52f875f1b2e399c6e5864d0d4a375c53b89e7103e37b456f449994c62c5c04d85e285b728e424c82d30e760b6a367cd850d93297414981c5003e008433c86b395462ec2352c26d038a1a9225dc26d038a052425b83dd0976208c26c8bf105da05e441d804b03ea266a352c14918b60d541ad8ac08d4713244f789a50ed51a6e5fe8bfb15ba19946c2464d96ea2f1a325c7611bce375c6448c850f8d0fe63cf8a3907f21cec24c87591749178e0e2857e8b0f1d644448410819f297406788908aff09b43c9440599261012296cce3161214b2202c679157d076e45c8baf0809075662e88f1156d04f61ee84fd04da04f4632800d1b79033e0ed8a3914b22984067878314be1af40ea86548a87250c2b945258a02063438044fb8316041a26bce5b0a8512ee1ee813d18c9076e53081db0ebe297a256c147086e27e2253ce570b0d08d672b86e50c1a399c4068e7b1bda08d20edc3db0a02076c0678a6114ba07141498c7d1a7e098436184590506149452f8a59122a15644cf87fb1a7628a411b84a70b461bfc15c8b1b11560b144f044a78b7220f422444158b1220fa1f8ce5714ca37b445c89e515be37dc4e28c3d175e178a0edc1db14c21d7c52f408d843a0232014c6a500510a5e72b86e5052d076e0ed84ad14b9076e2808ded019e299445c8a6114be219c5e884bd195e143421f8cef127e2bb467d88ed1b2a35fc67f8de713ca32dc6388a5914ba331401a809b038a0a4c63e8d3f199a33a45548c5d031a15fc14188f106ee15a41f881db082a395c60d8adf0eee14e46f184d700d50dde52f87cb134e2ba2067c0cf094e0ddc531864b14ce29844db86bf066e297c3fd83dd161a37bc53e44a794c6192c53384fb03a212ec19b84a68c97033c1bb8a610e92297a2d8c5d10f3e16c4326864a8ceb2ebc6c186e50d0d0dde1bb8a6314ce074427e83028cb712e433484e88c2f26dc4a18811146e266432d45438c6a0f362a183cc8ae72664355898886ef297c530875f06ee14040bd826d04be29721bbca5914c2033c53186ab14ba07142808a5f0ab2269c69f82930f7a06342328aa9067e187c4ab8bf6819f033c30b8572819f29841bb8a5914be1af4067873b15ee19521bbca6114be1d7c28080cf03a60ddc29ac26d0a690dde52e8caf17a210fc65b8c7118ba15a467788f11622376425e850d127e2bb467d88ed0ec20ddc52c46498e2a3874387461789fa299a2b9ca6703a2298c2648337094d13760e28329190a30c4062445f866e151a17cca6306720c5a067c573019e299c1f18a63066e1372067ca5d019e15cc63e40cf9bb2297401a8bd1097a32bc286843f15da31c462e8569196e23c401b8ce30ae6298452f88671b2a35fc291851113be1d8452c861714ca1b9452f88f1006a35fc72b8a6314c232bc62a84ad1c2e117c3b48767198a21dc6d380cf1cce0be222fca610c92297a1acce17103d033e3c18a610d7a156422f89b70ff6267c37b80cf0d46164c1ac46498d7a26dc51c80cf0baa295230bc5730a0237646388bd118ba15a4657843f196e23c401b8a5d006a33bc6748573097a14345768ce314c2297c4338d951afe148c28889df0ec229641bbcdd90afe37846778c7911e232bc60d87771bb2) (ReplayFast.packedGroup 6 0x8d423183951342180c53283f7091e26bc4da803f12c21eac3648c1d0f6a111c0518cc9028e054c10889650e3a031c168879701a6247c08988be81ff385c01a8bd1097a32bc286843f15da148c4788cb718e231742b480370a5a1504231810901fe375c3b084fd0d5614147338d97133e15645f48e830dca395c45c8cc50282369c6e58a77097e37845b88c1b08a633bc56e84b90f061bdc0698237101e1c742bf411d89fa299a089c79504d103fe0148a5903ee025c27e85051cce2f4425e8caf0a1a10fc576852311e232dc6388c5d0ad200dc296854108c604246cb899f0ab23a0c3728e57019e047470b8a5d038a299404d88b91bda35fc67f80ff19de1e0c1248259046e041c1aa8cb3162a0d6c45240ff8ad232bc588864d036e2fa46578d7f1b12367c41783190c2a03fc6b88bfd17f612440898ada823b0f04355899f08c60e544d0860307ee123c52e81c5007e25840e586c9088d025e53184c9012e27bc01481f708c6033c58b84ef09ee0f0452e8d69023712844d2832c812f00a42518dd917a212f4657850d087e2bb429188f1196e31c462e8569006e14b42a0802903ee118c084876114c6267c52c85591d061b9472b80cf0a0a13f458b84ef09ee0f0404b8a5d038a299404d811b19de1e0c1248259046e041c5498b15065a102a08dce171cce2f442b48dd91b2e2fa46578a5918c2372c53b87051bc22dc430a8bfd17f6196c08e811b13ce27142158c3d1bda2b7a251c4fd14cd0cb606f80550635025e1e08a630992267c355855908c6242c1ca8385072620144d0860307ee123c4ad8833058a0c3c04b832c83ef140401441cb89920c3c1ae8b8281ff35fc6c48d9f039500fe027803f01e900a652f80cf01fe00a41e28a590ab229744cf8b17080607dc5f282da878b0bac186432d808a2a2c18d82cb17a902de20b80b7058a0cb44184365858a024444f8364861b0f043b542db838a026c5cc8d3e822f045c6d4844683ef071426487810ad62e6404388e703ee129a033c31900cd0a361e0876a80cf165440f84a30b6e2b7a014c02907e22972014c0cf01fe298c03384030052297c52e82eb133e29642ac81d1096e13ec632818d00961aac3c0830d1a7628a411b80910b4636720e5c5630d71019e14680ff0052296452e81cb0a8e325c033829309f615ac2c68be50a490a3606783c101fe0bac52c802914c629941ed848114ba072c2a384d9192e0d0c3e98a5f0ab2267c33c84fb05262e642b5889b0ce61aac51c828d01a608dc0a2805504861c747128a2c85b3062c0c6889a852f1f1416d4029805203fc0678a630806297c4cf829714b2297c2ac89150d5625bc4a6894f12ee1d642e68b410a3a29042cd8b2f180e186c28d82d90c92189c3884297819e03fc52f899f14b2297401481c50806298c1e0829314ca15ac146ca5914be156411b891507b61aac4bb82df1066068c16286ff03c219945de8416805329645328029051a18a452f428d94ba033c07f8ded14c6299445c8dd7195e2f4421f8cb7097a143457688710a46150401a8cc5199a296401484030282369c497876113ca31c462e85691cce1b944788e571c2e27144f88a5f122a35fc6268d8915be30f440686ab0eb20a5c5d78df71bc21ae460d8cef0f0617445148b931006215a014ca6314ba033c07f8a6510fe0bac52c83c1080607141498d330ad6145c52f8559133e0a3401483c505be154c20a89fb140229642ac828d00521b6438b871b05be20145e581a3136a1e9c37f451794ba033c07f8ded14c6299445c8dd7195e2f4421f8cb7097a143457688710a46150401a8cc5199a100c0a08da7125e1d844f281c514b20a4c2b58c5d17d2399c37288f11cae31c470b89c513e2297c2ac899f046e145c67786a705be35fc6268d8915be30f44068a39052e090c5d78d971bee367c6f086b91ae2157422945179bda1b9472b8dd7195e2f4421f8cb7097a143457688710a46150452e8035198a33340a08da7125e1d8453188b91a22362c5d989e7138a2b7c61e860d18ba2fa44788c7114b21aac69d80d30e3a35fc35c8de11bee2ebc72d86351cf613b429e84d50aea39e450585551262145c2eecadd0972203c2bfc0051459158e6b88c370c81045e08b8c4a8053297c2ac86a900510a3652c85d705191576112880e89af1ba44d18a72897721fc53244a783d6238c141823681ff297407f83f18e16299a1bdcb2f0ab90b6e1bd87f4846b1aac3c6871701a505564348a77191232140aa8ce883ab13243b589ef162e0bb442a899c80cf151c0e2826d0ac60c240338bfe81ff32bc5e8843f196e33146668a5d006a03fc6d381d5028209b4493817502f231920eacbd1195e331452e8035087e32dc66680ff1b4e05040e280cf03aa29746578bd1087e32dc6628ccd006a03fc67481c519de369c53280cf18e2296411a8a5f0c5220145f48971097223c44d085f112aa21dc1fb8091091e15a44b08c5d04da344a11aca65117232bc5e8843f196e33146668a5d006a03fc6748cef019e369c25e850d15da148c43885411d06395c6388a591c2e297c73386e511e21d7c1fc88771b2e04245f48569078225c462e8ded0d462ff45fd8add1bae19946c2876113ca207c56f88691afe33fa0eaca63099227bc58b857e828331c40ea40ff94ba29940678a590d5603fc0e58141111e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1405f840f088e054401e82ef05da2c54616833f10aa021c60c81eb015a02c412281a8807b1324057840f0052298402c83c1091a02fc52f8299025e267c52c85590f6a194c4ea831b061a04cc27b84ef08e611d4021803d186a0cfc2058855114a021c0f5891d046602da091ca6707ba084419e407f867201fa080ca6314c2111c1658e25062a0bbc1768b15008a048c19f80870a0502ee52f8a5914ca18a42828c6301362972037c029053202ec0378a630052299c0808a3914c20f043298a5f00b2296420e812f054617ec35a899f02960de409a8255048e04c45d0413594c201641e0812f0ab21e0c4ea84c9026a095c12484f709de07bc6598087162a0c6c06f8a5c826b0c34631870d089a0fdc0b08ba28263021c659412f93aa1324530848d03960e72080ca5914c20bac1ed83c10a020a7c3b540bb80de299c0148a6100b2298c264848d14b20a644ec82f10ca60f0460b81d5017609141298ba1010e02b422382c31c4a0e0c17c40bb8052298414c89d5182e0f0402c8a63099212341ce806f14ce29640148a6314be276417881d50a0a267c05d83f7072e0bbc3ed40bb94b200a4531806f14ce276417881d509de29841e089d5181a0a6460b805909921234057810101760e0c58a806905f2021c20781eb174602c470640bb94be298402c848d14b20c6c7128c87026204cc223842308e612440d48475017604d4199812f066219945b2439d93de069c58a8e24872f15644cf8a6107820a6402c848d190e10840d486ab0e3a1b6433d8a5c83ab275453083c10532297c02c830d03aa2d1c5258069030e267c2ac856b0dda1bcc36c42f194b200a4531806f14ce297c4ec8a6107820a7c1fb89a0853f298402c82990992123452f899f12162014616895b058a0c3c023426794be2964543816b050625d4640872482c30a6402c848d02a206a455c875480df298c0148a6100b21234133816100de298c15184fd082505860378a6307ba00a427e833c808f29845e0804680df29640148a6300de0584530848d00b2099a0b0c0b914c20f040b0426785320a7a0b0c2a3066e297c4cf8a590f061ad427e8c19072e292c5d5839e80df298402c8a63091a0a6414f8a5f053207441ee8a6309922984246816114be267c0e883dd14c2016453184c9091a201448583c1185a256c162830f04ce126c037804684cf0a641ee8a6104b6305c0c3856b073a2e8a0b0c2f1066e096c27e860118322b040c3816b0ad630b41d285ef04ce058214fc1d10992052414f826d02de2fc40d34047808e111a1cec14b0bdd0a8e52c878317c902e61ee802914b213fc2298a6109fe0a8c1ee84c9146e28e419d8a5f030e072c1e0833703a22b041ce8601181a2e2c1d28559133e20cc05c816117ed114e19e8a4308270f7453083c1066e230219ec9d50532104c19e4161858a052c0b0443b995e317429b8cb70a7e32bc4788b10880f101c52c442b968e0f045258b62872f1c341cb442594be200c16740c594b2297c48a85590cb2166c2d186b708490236010801f0032132404680c502962fda11ecd9711ca2a9411e442594be267c69d81a28827060c380439f864a215a1adc26d13b90d56124830c867714145a3432d85de3892134ca5d198a00d40a08da6805300a452f420b8a1a148a0fbce57097a143421f8aed19f624fc65b8ccd19d224bc3b08d97189e16544e28adf187a20344fa8b2d0415041e2138ac90849025e1368149038a132458b81cb13de257454989a50942086406f804b0f8e1ed416582c308260b9423781b4805300a452c80cf03ee025c1088a5d1d0632bc5e8843f196e12f42868aed08c60fe46778e67127e33ec0848269020e2994136814919de365c27e81c5006a296410885050dca395c31488b91c2e33146668ce91b96192c2e081cb1bae313c4f389c513e213c428a84d50eb639ec4068c3d1bda2b7a083cc5d14ca033c5e884bd195e143421f8a5903ee00a404b821107f233bc49f846315da33ec0848cb714ba23c4638856918c2365c6e5864d04d2141473384fd038a3a0c3728e570c5222e470b8c1b1b162dc418c84bf1bc2378c6eb84c9162e0a4c04d8d7f067632242028107190a2a8c12284091761041e1498a59122a1564083851908162c5432c804b0b461b3a134c1f70052296404b821107f2033c52e8a6304d2072c2e0426994ca00a40fb84631b2e2f4425e8caf0a1a10fc5768a59012e08441fc8cef19f6376465b8a5d11e231c462e856918c2313c49f81090ec2141473384fd1d061b9472b86291c2e1c146f08c1b16e1084627e8a668397132458b89ef17fd06de6c48adf1b3e30f46b88d6b0931046e36186bf0b8103fe0e283c104da05242648b1713de046c54940978052025c27e8a66812f2994067809714ba03fc34a803503ee00a427b84ef09fa141473384631b2e2fa474186e51cae32bc5e8843f196e12f42868aed0a4622e40db81c507821aac4cf826d0292118c1ca89a10c060fdc2478961007e1b246898a2d012206542f885c0836f385c0898dd71bda33144388ccd0a8204243b089e5138a27c4278851509aa1d6c73d880d187a2b7c6278da712e2355c3eb88691afe33fa08ec43b1459044e0e283c104da052404d8c5b06aa26941ad839e81ff00a408e8a6514b2033c01481f7012e297407f84bb052607141e086ab133e) (q (ReplayFast.packedGroup 6 0xa6432983c11bda01a40c2818317423a0c42a844d00de0a0c4d4856b171633fc27e8de71cce27944e289f109e2145426a875b1cf6203461e8adf10d2375c04d8a5c80df296452f8559133e109448a8659018a2d142d182ef108e11242c48b65052d01ae0148a61008e01444ea83c1181a018c18d84c514b9011e023889114b9011e5328a5f0052011c0b7899f14b215640c3801d122a01bc0358407048e09542e38a5d01220014689406b8052297c52c806f0c52385c00e88b91afe2f4425e8caf04161434023816f18ba14dc5768511196e06147418aa70306061c3728d971cae33bc67d810919fe01ac52e8cc5006a07146668ce91b1219346cf807f09fa09147338ded13ca27144f884f10a2a13543ad8e7b101a30f456f8a770632375c6b884c912ba102455f407f838a297c52c86291c2e22e42ac899f084a275448a8d7f0dca365c632816b0ad637b45fb8d3b018a1964404859b0b460a9428e8adb128e228403f406b9b2e35fc5e884bd195e143462e853715da33bc67d8cff04161444084802914be29643148e17003a22e465b855913aa245472b85051bda29746628035038a31946668ce90ad636243268d3b0cb2367c4f285a3138a2b6c6b8831915be30f4035406f8052011c0c189d507122972023c02914c201bc00e8047080602c404b404794b2297c53080310ab2267c3c184250f160fe402340b194b20fe452f409794c22754246841d00b20f0414c81a71c4a131452e404794c2123420e805907820a640b08047088e0cb4558406f80de00a45728a5c80df00a4034ca5914be15644cf8a61091a29740ad867b09ce1aac3aa401d803a299c53183370043042c533401d803a00a40108a5914be298c5308b17091a275403481cb04aa091c5d085fb010e0ff2034c5590f06267c35a81bb00a213242d681cf13de021c47385fb029607ac0fd8a5c803b29640148a63004201a40378e171bb232146cb8bd1097a32bc1058d7f19de1a5c4ef876113aa298458b8051003a1b9428680970162072c0c2818317423174741833f10aa021c29b8cb715da33ec67f8869016e0bbc05c83c11afe297c72b8af114960ea427e84f7048a08c473388e30e0a037c6f08cc30a5502e6530831b078102de5308a63016200a458b8ba1089a025c52f899f14b201a45b187590a3902c653184c9005229840108b1713aa16b44f783c114be00a4530899f14b215644ea802114c602dc19780b905de0bb458a8835089e0cfc05840b9816e00846428dd91b2e35fc6778bd1097a32bc2868c5d0a6e2bb467d8cff10d232dc5308a630052275458b8a5900d201bc04f8e83012e385c105869713be1d8400e86e51cae01243b5840b09fa13dc27782311cce1c146f08d711b3e36246748ccd0136330a05bce5714b200a4531802100d201bc70b8dd9190a365c5e884bd195e082c6bf8cef0d2e277c3b089d514be29844cf8ded0a1a2bb467d8cff10d216544e2809f1d06299404b8051091a1b9407a82ef05da2c5422680b709fa0e0c73382f913e20b142788c2d0a2a246c26a875b1cf6203461e8adf046a262c4d789b5087902de5318a61162e00a43128a5c8163247418b409f85d614043b5409794be00a4530899f14b21564531802100d201bc4ea8b1700a2000c264848d0a0a025c04f81870396060c5538ba1067e21542b5808711ce30645608b8b0cb20afc16f86d901460e940a5863f03d602c452583cb077e18b41688315065e0cac3378c31026e0d92058ca5f133e1bcc376409f8a0a00a4380829114b9025e2828a5f133e275458b83db05d62dcc2018459028a25f44bd876b08f211ac380833f10aa0ee41448c19171630b45fb82c5029635e2037ca5f0c522992034cdd9004232146cb8bd1097a32bc1058d7f19de1a5c4ef8761005227545308a5f00a2006c24686e51cae143452c8be90782276425c8299036630347418a651bda32dc576806319f603d467f8069098a2c54434835b198611342ca8c5d087633343d4899f1b1208f46f08df70bb2025c7418a630dca395c05c8e6700dd025e04b8e17187a027c0c383791cce11fc1b784fd16d615ac5a2409f84b6399c3824097853227641ca8b47030e099a046ca5f100a267c4ad406f8a0a28dc1ac403d9bda01fa010ca630042299c1ee81d10422345a010c02114be298c2648a5900de00f40a4826d0592297201ec99f0d6a00f452e406f94c62984010802914be01bc246808d14ba0a4466585cb09de025a046c7b514b213242fd8559133e1e0c35a814b14ba1b640218ba307b60fe203fcc4f036d010e011871d13f100f60e2808c8043298c014812300de00f401489d514be298452c8a6314ca18a403f8c630ca62e8470b8ded17a212f4657820b1afe33bc34b84c91bb21b9472b850d004214dc62e8dcd14b9008627e865300fe2e8419d8c0319de35fc6cb8caf196e2bb467d810919fe1d8469a8c030042007c4ec8e83053233bc27b8e6713e213c428a84d50eb639ec4068c3d15be21a40aa87d7199a330c0e2815b043a027c26e84d3042d00f652f806f0052298452c8a63091a275402c8a650c5227641e08299099204bc2ac899f0176040401e83f700860bbc3ed404394c2267c1fb842b0086073c04380ad048a0e5a021c65317420e5a01ec4c9061e1324057802914c201641e082990ca6275452f848d14b2) (ReplayFast.packedGroup 6 0x35bc2fa87870de6251c6ec8ded198a1d3466d81f6817700845338a5f14c621fc6b785c908d9022e1498b4f01362ffa03fcdd91b1231346cf805301161c12033c06714c200940108a6714be296427987fb136e299443280bb00ce008429a807e817708d43c785590ebe1aac4cf8243167e12142f783991466046438d86e9029619144318a5d1a7e11840c5845908ca063419f864316fa187c49c82b1087212ca03fca5f14c21d7c533406794be296409b85590f1e29940108a67133e2cfc5ae8119078a04dc0108a6714be1d7c6cb8e8314ca33bc6bf8bd1097a2a0444685230d2e23c462e8a5d004a395c70b86e501762fa409a8c710ad232e443e8e6719f625e46f687e11afe33fc3268d7f19fe297c6c48d9f00ce331403f40bb94ce297c52c86ab090a1c6c3c78b3f133e15643fe823509e615dc3ac8cf908da19c405d8a3312221914431874312a504de52e8d0a826b29642ac878f0fee34fc1e080a1030e05fc6068c63162a34ec5318b3b0cae169c40040258042297c532802514ce28242828501128e1cdc09a402594b2297c52e8024826b299c50489470e6a1512099cde115be37dc61e856f0ce904c658b84a0817f28dc3ab407f91e201fa012cd0b1a7e1ab41eb402194ba008405f8a3911210086012802114be296409880bf09fe297468541318f1e2cfa012ca5914be00840128a650262267c2ac8a5d16ba103408c40bb94be267c52c878f064a02ea098c0bf14ba13fc685410b8b4e162408540bb94be29642ac878f0fca02ea091c3a904ee138208bc2050be902fe52c8a5f0042048c2ac877f017e1e2c52e840d14c502fe09881230d4e045c0108a5f017e298430c8a6507c613e448380770496136452e407794b21dfc53181190b4e24542898a0d076a2e7412880768263045c010812314b202fc5308a5f14ca29743a484d907ba04c427c824b14c6245445489d7179104c635e87330efe288c27987fb0d7e274c28e8bab0df21dd420682f5132219b4531412394ba13f408b80bf14c2008452f8a590246297459041238f1e15642068a630b4e24544548a0d076a0f4458d85790f5a19cc15c86ad166a208422485b90aca199c0918a64825f1524208412394c21a142bd89bb10bd04665318915079d045e27e83f114b902fe0108a5f14b202fc48a81170efe144c0918021023202fc52e8a5f14b2299448a840d0ada0fcc09e41238ab21cbc52f85590ffa267c21284108233224452e41178232297c05f802114ea29643c78a5d0b4e0ed453283c109fa0a4c2ac89151656103426c83dd022e21742c180050e82267c5b7411994ba2c82085c7c5115d041652f85590fca0462080c6ab0e49031652c85990cf902fe531840d14b902ee22485a10cb102de3fe899f0b2d01fe5e88a591ae21ae434d8824804313f401040718d8e20244c1406b9b421762029cded0b29008652e84d914b20074010806b07d2297c029809104da0c22035c45f14b9014e53188a9038d00de38a86890d4e22c2010c4fd016e297c00e8a59004217ec341830306ae298a010ca5f0042014c52c801d14c629e448a8559020a269c1bb8a610f9620c401b897f14b229941778a63122a00743e589a70ab234ac0358345057e0b7c40a8070806f3a0c53282ef1a5600dc1a28647102a1aac6a880718d06093c1428cf880a702dc1814021816e007452c80210f0602ec0294021803a02fc53180bb00e202dc52c801d017e298c05d802106860d045cc862a80e33a0c01b40538606298a01bc0b714b20074531837714c229e41778a5f122a15640828ded1afe2f4425e8caf0416143462e853715da14446778cfb12f2375c3b08a651172279470b8d97196e34ac029856b18e20a4c4788569198600dc5888877047a01c2035c07f00d502fe05b83028177296452f8559134e109448a89731a7a296452f89150f96269c2ac8973057e166c3418df481730ca43eb80b91862102205cc7d71912137205bca5f14b2156400e8a65016e297427e845e816f298c04b88a90f9624545038dc30d061f241bd40b19286268204bca5f14c629e43e58915140e29ec67c407f85d60b62037c41514c501ae141878319bd014e1a083431742096a028c4fd18c901262e2885e808f32141198c108053286449d401d803a00964488a5c803b009400e875f14bd0096012889114b900960128c7d14b9009652c8a5f004a2454023801d0ab21e0c3fd8a390dee0ab402886b5133e068c11082b700a61bfc155898d1086210431640258052298c0248a6700de00a452c804714c6297c00e804907b6299c19b8157099215643c1873f09f2075c52884ab0d6a267c16f86d7029601ac1138189004a187c3fd8c2d0fca0c941628449061e11f2037c73f09f229445a1406b944e107c609404994ca29640238a5f003a3154531802909060f6c4ea82990a0229740ad82a1038a33cc04d8271129238243b58469077632741098c30808f00a40238a5f003a01243af4069908a20d2024c02913b1011e53384b709fa07445a3818302fe0f74297401d94c200a44ea8047003a299c01083430b1a2c540c18048803b0074532405194be1564559401d80522984035801d080602c45728a5c803b011c00d80191afe2f4425e8caf041614345768511093e29640148a6114be007403586291c2e22e40288c85000612343728d971cae))) (q (q (ReplayFast.packedGroup 6 0x251c52c874905de2984029805714ba0c3427784f701fd015e4a18a390d7e23ac4da89af0e922984486880305de08d42fd80570ab21e0c1aa814b0f9a025202bc6830bf500de5328a59004a00dc0108a6714be31545308403054500de0108a67004a28e452e8c7d14ca29640128037003a00845338a5f00ae298435e865514be29640108a67004a1ccc35385590efe175444a85990da229544b987a11236244426b89fd14323082033c4e915bd015e0128037003a008452f8067080629643bf85590f161a9c48383c105d6299c532805700ed019e17583c114c6015e280876a80a7297c5338a63122a21fc03387cb140e29ec4cb8a1f18561ce445a8cf90b4a0eda01bc03714c200845338a5f0e92009201bca65004a1a9c52c8a5f0f0600dc0108a6700ae014c38c88b10d06025a02bc50105d60c32029ca6310fe281c20a402594ca009400e805314be008453380b100fe0084029802500ae29842808a6714b2297c485801d0ab2029403e82c5010e0b6c52e4087866a0ba203fc025003a014c010861714cd014e52e80530a02009403f8a35019d01fe012801d00fe29641bb8a6300a614041e2407f80a601fc5308501078901fe012805714ca00740108a6700fa2962029ca5f0042299c3af8025003a008453389431d06297401a8cef195e2f4402b8c5d0a6e32dc6628ccd19d212f42868aed19f635fc6c489bd04161a5c4bc8bc71c2e297c4d38a590ab2021c2828e6714ca014c52c802114ce009400e805714ca01f452f80870a0a250c52e809b0ca62e8433d86ab011615ca029c141046a1aac6a88573047a26d44d7831900a637b403f85051286297c2ac891510fe281c3e589191596370c3378a190c8a147c436844880ff37646f0806b1bee1b9461e808d0ade10f45d7807e811b246c243408b8de6034a043c02514ba00d46778caf17a2015c62e8537196e33146668ce9097a14345768cfb1afe36244de820b0d2e25e45e38a590042299c00e8a6500fa021c0a0823d0632014c3558a5f0ab2269c6a88a611d06385c7338293078215ac525875d14f217d46ec8ded0265021e52c802114ce009400e805714ca01f452e8a611a7e05fc3f9407d9286297c4d3855914c6025c48a887f140e1f2c3e186830d622b640cd851a80cf298c50388ac80af015c0bd826d0a02097202bc02514be0084533801d00ae201451b890c808f32240234057804a015c0678ae514b9015e02b806714c60094136814919662c5c0e58a9300fa021c13180b514ba12840fa81f9134a0a54025825f0f8e1ed427782c30596109c06f847b036a0b92033ca5f004a00740108a6712863a0c5328e1704da33bc6bf8bd1097a32bc10586970a1a22e4503814906b610fc0458aed196e365c67d8cff12f2297466280351a16044c3258ccd19d214146eb8d890e1231346cf840513ce35c4033408b92861aac3f4407f9b061a1c28283cc80cf22e46eb8de119fa37b461e8df70ade076a02bc5010a69009652c8a5f004a015c530802114ce29940458a5d14b2009414985db14be242c033878f0ab2031402b8a610ff21a140108a67099e2994447861d0b9e1b0c03f85a1193e198c33082b90556191457e408b946e28fa03fc78f166a298449287f90b7217dc34f8ae10faa16ac20886810fe1019e532802500ae298452f8a5d0042299c52c807f14c224943fc85db0bae31fc28285010a3a1ffc3ed81ff0faa019c0be407f946e28fa033c8290d3d015e0128a5900fe015c3c7810080af01fc52e802114ce0094532888f14b2297c4858d75146e201431488fd0782342c1c983950116015c22687370536028c45d8a6d19a601540988a6280af297c0108a67004a296451b8a5d0a3a019c02b408b921618a41e0844b0a9e1b0416e805b14da0284098840b12a215b459e407f804200945328a590bb6175c03f8a5f14ce133c52c85590f1e242c51b88050a3a2d2c11a808d020a0e2c4d785a10c8a0f4c309407f94b200942eb85db0042299c52e8a3714be147402b8067962e022a02bca6714c60dac3df8d58807b042c2244025804a0fdc0108a6714be29644a1803d14c2297402b8a5d14be00f4530861d1a15015e3c786ab0c3a1d7c59f8a290bde052c1498d3f0542098422c846514ca046432184df0ed610c41dd8c30807b008453380250dca399c4a18e57161e0fdc70b8cef1afe297c5e884bd14b229941b08be90782297402b8a5d004a296452f802114ce29941b086e51286395c58783f71c2e2f442018e8300ce31c421f878f0ab223c4355899f0ebe088c6cb803d162e022a01eccef1afe2f4425e888d0a461a5c5f48a6714be29645318dd7023222e4102866911b2277c3508cfb0ec21f8401e405798ba2a043c7855911e21aac4cf888d167e28a436c85ef0a46046438e814b0d2e2c5c04f8e830ebe37b46cb807f0526123434786d302b6015a03fcc710ad20bdc43e8cfb12f201fc52c8a6714be1aac4cf878f0ab21b6438d8b3f145208d427985a7122a283443f83b502162dbc3a186630c8a2baa03fcdd90ec201fc2ee8ac480cf0a4c246816f00b210740ad8961035e069a012ca5f00ce009430e8a60804b019c2808e830042299c28280251c2e33bc52f8bd114b22994733813500ce14142808a6514ba02ec58b808a826b1ff43c7861d0d5611b42168b3f145212142f788eb0e6e) (ReplayFast.packedGroup 6 0x138c4d88c71009a29746f688f101ce006400d8c8516f6056467789cf19f6127c0e18b151afe05cc22e8cff1cae033c4e2818b187a2b7c31d8869154a37643f0856917a61564167805681cf299c0668a5f12aa123c52e8029027a25841d58ac1067229944cf820d0d5605841768b15157a05cc0cc879701ce1df43998a3902b2132c3658293088e1ed450b813b105a0c1420b824701fa0d3c59381fd029907266eb811917a600d42b487a31ab615040848bcd02e6395c4e2818b187a2b7c62787e11b4e33bc0ac81d4838700a41864199827a00a41d58ac1019a297c5338955091e2974437829282e729745328bc30951058609e8029061905663a38a391631053e5d78df71ac235fc552413d94ca00a4533820d019a1aac51b8a5f133e257c4aa8379129e26bc4da80e70273299c2678a370e662f6c03f86d10b1e240453940e78952297204eca65031a0eac4a784cf133e28dc3558b690c522d7c09c8c9112420e8450c8a730dd21e742de80910dba1b643a58531013a197407340cd94ba00a409b8a650d560bac240813d14ba299406681dd09b20fb452f81c3033212942668160819b29745328a6714be06340e28a5d0052299446f8a67041a2c5c0ac8797071601ec5cc81390d960a4c49180cd08162dec0a7844682b329740148a6702b22dec0a28c3f05d61ef410541598052297453383db162e12040db86cb010230fc5cc8c56827b33ac09e81dd09b20fb46d78a6310ba160c52f899f17ea320c2fc889911f20d0c1a08b9916ae0844233846b16662b0c2578ae3179e0b44185858d111227b209eca5d038a299452f899f17ea00a45338a5d027a0f3c1d781c8827b0bac675813717f2004c19a8b9907b605cc23c821114e2134c09b8ac307b604f455d81ef02b2051419f421184d6099209eca7104560dd409e41c3881a06365318a0d02c104e64cf8a6512522da428e81390b660f22014c02914ba35320c5ce671cae1b940c5402994ba00a41f8406f80de2f4a014c02914c21d7c52f418b901a1222097c12f14cd014626a86e5026100a6014818d0316014452e402994ce11945328a5f042229744cf8a6114ca299c2328461031606344db83ab15fe0cfc51b8bcb0d76253403d802917320af40e1421194c21fec43289b714c60f3c506887f11f228541e587d0825f1ccc51c8a5716a6363208bcadf022e04ba105c33f110d07fe5e68c4f02dd07ee5e68c4d02df271456f816e83ef070c661416f987a021673386e5010901ae434806a820318ec080812f02dd07be55d8ae302a635220edcb131ae5076662e8bba82c3267c5fa816082bb057436a416182c2298a0ebcab517a610fa0eacbe916c217f20e5cbb9036d06ee355899f07ba06ec4c241859b7e06120e1c26f038a16ec05a85848377123c0db406b8202358403541b798020d2a035c06b02dd06be21f8c710d4206ba094c12912c506ce23b8cc8835f23c46ad41a98aae387a0b0c90317d902ee3f3863b02c202ea0d3cd6102c205aa082ca5f100a242c08241a3952a31c462e88f11b7e356a0cdc22f008d05de1f2817705c106463db88ee831f1e5c4ac418999d2372a0c3cc8b055d002e272800a828f228c0054043826a228a00fc147003e006c3da8042830b31046028aab11c904be56f806b117204ba03ec3c100f905f656f816e82cf27140b3416f938a30f4042405380a6299a0b5cbdd18110216406860d024604c4042416795be27c461e8123101a04c447b416387ba160a0b0cc89044a070a089ce17187a37b4089412f9bb23582089c80d1bee04c45d78113164614f473c812e82af044c097853c820337b40804151988214b2021c01b003e010a09ec19102ce058a09bc48b052a172a009c00d002504d654a893d15e904ce73d84ec826339ec1b4412f9d06359a091ce8309e1044e74185328217379c2ca41019396165207fc7610b29033e6f389e4818b272c4f240bf997221f205dc57d14d500fe01f8a60816b008c1d840b18322063a052c4ef0245025e0ec8d74801324cc00440958a0a1252046c5db0119019e0338c3c811b153437e8be6810f1f34634407f87d6299a03bc0190d91015e2bb812e80a7222c6b7403d836610fa01bc915007900a66c88a3e804b15643c7899f0d56088a010c943017d007600e81c514b90076532802114ce00dc52f8a59003a13cc01287330efe28e40298a610ff61afc5738a230d7a26dc37c892d1756253c52e851d0ce226443ba8599152e1e6411c80a300ae27f4014405794c2197c335857b00b61a72029ca59004a007401b802114ce2b9c1e08a5f00a628e458b877f0e661afc52e805717561dd403b8d7500fe112c310840b00b60284536407f929e0f0428e8671089a2a5c03e813080af00740108037004a297c5338a3914b21dfc39986bf00fe175452c88eb00ae11b203fca5f004a00dc0108a6714720074399894713fa296435f88eb136a26bc3bf87750f321bac4f58559133e1b843a8897280fb015431c40778d7e1ccc51c877f17561dd41fb85fb090a267c0a586eb1506377c525844d112a2a5c12c863917522e5202bc559133e170c34086e70dc1014e5338733147229645318a0d0b4e144c0d2887f128e2c6c28e8bab116e2a5a00ec02114ce009401b8a5f003a250c46b8a65003a00845338025006e28e44a18a5f132e01c448688030d22)) (q (ReplayFast.packedGroup 6 0x13f4533888f0119027603e809d007201ac5318b1700662972066c1a1033e190a04eca6514be000c27e8a670a021414355809d0aee0d8405b409d94be005403e853100361c5438d80cd0006140428286ab09fa299c4cf837914ca0024402888f013a25d2066ce170006140427e8a670d5614144cf8379019a33bc6388c5d09c623c445381471146299438c85f50ebe365c6ec80931cae37b45e98569017e33ec2908109179a27140428c3d15be1f84627407d8d5601f2070cb6d006501f60358a63162e01f45b6803314b90066674801881332d4c1d0401999fe1b947338aa500320814080407d94c6299452f800309fa299c280850518ba267c5fa809917d201f444b888f112a0f9c70b86ed0fb614742a8801b0dde038c677824902e20382071cd7f002a31c427189b1028e228c4788dbf017e144400184fd14ce140452f875f1b2e141453280931cae37b467d81090fc2006203ec09917d2005462e84e31362297c4cf8bf50006140428284fd14ce0de43af88f11afe01ac5318a6501262c5c72b8ded18e2023470b80e319de0964124873301c22e0424287fd0f9a052c51d8a5d0dd601ec4758db507ee2a5c03e864e81c7051c4518c5d1b7e02fc2888d9719f604243f0801881c3298c1d5808f01c102366bf801518e2317427189b1028e228c4788dbf017e144452f80030a02141427e8a67133e0de43af8d971bb229940498e571bda201426789750c06253c4d789b502720dcc6778cfb014a042407f8adf0a7202142b08df701c61e3c082808d1b221474648859281c72d8453183ab1bb200546388bd3158a2a946b081a7191207dc2fe409998ba299452f800309fa299c2808505002a31c404c856917a61ff42bb836108d9026600a80030a0213f45338a5f0a0a267c1bc80cd19de31c462e84e31362051c4518bf50ebe365c4788d7f14ca024c72b8ded017e144467d81090132223c70b87e100310266001850109fa299c52f8505133e0de40668cef1afe038c4cf80030a02180c4d7809881c7385c00a8c7118ba138c4d88147114623c405f851114be267c5fa800309fa299c280875f1b2e141453280931cae37b467d81090fc20062066c99f0e8e32943be8c6d0d0217b453f86e70d15006667f8dd90dca399c6278018814b317427188a7114636fc05f8cfb0fc2313a04cc805000613f4533899f0a0214143ed894f14ca00241bc8b6916be027428e8c91074209ec2cf409394ce2434220880910063242035c00309fa299c2808a5f0ebe2982033c0e101c60d7c1ae811f02d9015e70b816e806701ec2504029979a21a40b74019954a03fc03589c5190a019c042400394ba006413a800300520d041a18dbc805329742a38003802a000c3918491040e299c02b801918e229946f6820d00522fa454a814701261ccc51c8bc314ba395c73386cb16f6100c3728abf09d2297c04c8a631bae28340d28d8d187201344a680a50ff620144048cf91afe365c70b82f50a22277c01988b710d2021c67f8bd30f621e8a052ca650126000c248802900ae29743658b7b088e299c106809914c623a44b0848f0032297c2018a8281332974066409394ba12a2014ca6700ae299400c80930052100c0ac8a5e81272974254404b94c6299c51b80e718720e42001c09314ce015c00a8a65041a27dc35f8a3900520f0452f88090132292c1d78a63079e28340d28d8d11d22a740018a5d12da167417a86cb116e1ed439887270ece08fa014cbc314ce015c1068a390d7e2b9c52e8a5f1006202408c8b01100a015c09b8019012e100c177827507562b545258013066a2bfc0528bff0072012c5aa88c5143a2edc18582ff069e0d1c1a9811f05ca05b422383f7031e00a208cc2e314c5024e52e8a6514ce297c0668a6300ae006413a820d095228e462287b318720fdc3cb84031802024c3658b7b0696123c4aa4093929a298c506894b0232156c2c483cf0a622c6c1d780928233253435f8b530a961602073ca631206299c5068889129a1efc1c588b50fdd033602b8019162e2db403d8b5880af297400c8057019a0d041a18bff04ea366a066c0570a8e297202bca5d038a29745338a61136e006413a8b7f124628e40bd869314bd00ce5e6816680332974149801914ba297c4838818805330045df83f709a1006e4cf8b5a8033297453280290032297c4cf8bf5100a006c00c8a5f100a267c5fa8a65005200cc6d783cf075e0262019c01914be200c4048c9114ca00a4106899f17ea1aac03f80330032297c40282ef00520c32019ca63079e28344138913121e30846418a1b19f21ba434086da8037299c0ee84d91b5e298c0b18589190633e422e868107ba21742d485f915f2209c323828316ae009c3b2401994ba0fc4532801514be267c5fa85f514ba006426c80cd1cce317427189b118e201346628ded0052051c478875f1b2e10343728b2b14c6375c0c681191baa385c5e980350ad21e8c6ad854102122f340198e57138a27c400d8cef147205645bd86cb0375006e70b8ce9189e2b7c61e880d0262055c73c814f16450066066801518ba138c4d88c71009a331452e8ded14ca051c4788a67027a385c52f899f17ea1d7c2fa8d97039204f401483ab15820ce400c83e118c5006652e81c5027a00a41d58ac10672033452f8a67002a1d7c6cb8a65133e2fd42fa8e1718ba) (ReplayFast.packedGroup 6 0x9619b8dd71bda299453188b90102000c6578341068601fc5d08c7109ca2ffc62e84e311e2229c576800b1afe144452e8035198a2ad46718109179a13f42548a610782365c5cc8a5f0d5a074424e84970cf202cc55f88b918e2139462e84e311e2229c5768ab519c633fc4348adf1cce28e4372808d17d22dec01281b70376369c6bb8805154a395c6b0853913e2044a046c8b918e2139462e84e311e2229c5768ab519c633fc4348adf1cce049c51c8bf307f2385c5e98c3d028215bc6d389f1154a35846fb8baf1b0604c40ab8e791646395c3e58943140e19fc07b8ca917d6233c46587790475020652f8341068601fc5cc84fd14ba1d7c1f8404594c201142f9844680ff13f46a68a5c80fb299c503819111de1cec4458c0a80ef000c00e406f90aa174a035c44318e223c40c2406792160eca02bccff005101466c189f50246014400c4053800621541cd404d94c60b04512404b839a3472024ccaf127a143454a8aed18e231744788dbf02a1011e51c8a1e807314dc55a8003195d00de1d580e480672ddc062402598e2076200dcbcd02f9006629e85050a2900561458bc4800f35fc0b5400380d6299400184fd0032297401c86cb14be299c43f8a0d000e28546c28dd7002a31c45f48a95009a1414280809316f61ed449e8b61187222e472b8ded0d561d7c4cf80331b2e0fdc00d827516da009467789cf19f604245e68037122a169c37d85590f1e082459786e1029610640ce8d7f03b633fc1738b3d10d20e4c02b4037802a000c28284fd0a02297c0358a650032297401c86cb16f6001c0128cef17d22d846628bd3006e001c6eb8ded14ca006445c800309fa299c280801514be1d7c638803917d22a5402688f117a61ec43d189410a8204245e6806b14ba1b2c282887f1b2e283450a8d850126395c6278adf0a7202142b08df71ac235fc5524037835e08b2012ca6710fe30e401983f7133e1aac5068a150f6a297439981a5164a1c9c60081b7088e123c0028ddf165e167417a8711116e1d9c49b401b8a0a299c532887f187200cc1fb875f1b2e267c4788dd718e22a540268941198a297445c8a0d0126395c6f68c5d17ea006c6df87a31c2e15040848bcd138a021461e8adf014a313c677820f120e01ba003ca65000613f400c80390a0a140452f809300d629743658b7b0f6a299c43f8c39141a011c00386ab133e00cc5e98bf507ee2454012878f006e2a6c16284c90fc5001e00184fd14ce140400a8a5f0ebe299400c8c7100722fa454a804d0f6223c43d189410a820424282887f187200cc1fb8d9707a2024c0358a5d0d962dec5b08cc5117228343728e571bda399c27b84ef18ba17f41078dcb0036385c0248cef0e6606ac0d28b251436300400381011afe2a92024cbdf1aca03144e280851afe02ea023cb1701c1006e4cf8bf50a0a1aac1bc87b514ca21fc50688050c06123c4b081b71992111c3cb8bb905a2124464885890aa2231c00d88f30dde292201cc00309fa299c00a85050a02297c5328019001221fc029894d18722834355875f133e0f440248a65003222e46f6800309fa299c43f8a5f002a141402380390096385c28080931cae375c5e984bd087e019c67789cf18e2013467d875f02122f344e28085187a2b7c6cb805307ee29740358797180201f403b8abe80fb21a46bf8cfe80932bac39b8c9119f2262c2b385510a0e26bc31986310c5e319c461834d0a52233446480490fbe16f438982a90446149a033c00309fa299c532801910fe04ba029ca6710fe30e4019404794ce21fc61c8a0d0aee1d641b085870822256418088b5148900e603580030a0a13f42808a5f14ca024c58b83ab008e09d400c8a5d09ee13bc02983f700ce00ec01c84a101021ed4066405394ca000c27e80190a0a140452f8a6710fe30e40194047802a31c4532800309fa00644a0850514ce21fc61c88b90a02297c0498e571bda317447886ab0ebe267c09784e3114e365c1bc8cef009a0e4467d85211c2e0424019836117a6011c00a80030a0a13f42808a5f0032299c532887f187200cc1fb8c7118ba138c47888a7009a04bc6778cfb128214843af81090d56267c1bc83911c2e365c1e8800914ba283404986e51cae37b40358e6709ee13bc5e985690fc2372c02986ab133e0de41e88a65001221fc39b8c9113b633e44c585670aa226bc283801b0c6618bc02488c280a701fc5928c01000e04046bf8aa4808f15a46eb87e103fd001e0038abf08660dd4058403380a611b200cc01900d6298c58b807d007200cc52e401994ca298c04e801500fa14c452f801b008e034404a83f7133e1aac5c0814b011a385c00184fd14ce14043af8d9718e22fa40218a9518ba36fc47880bf0e32051c03583c10a0a024c58b8e571bda297466287a316f601ec11487710346150408480550c9e09646bf8cef0031025652f899f0d5601ac1e080030a0a13f42808a67016e1f6c2688737112a0f9c52e87bb012a2dec149805510dd011e0468e17002a01f42988a5f00361c5453287190bea000c27e8a670a021d7c6cb8c71013a2fa40218a9518ba36fc47880bf133e051c5b08dd914c614140498e571bda13dc2778bd30f4615040848bcd138a021461e8adf189e2b14677825704921df4264808f172208dc08781f3008e234c434408d94ca1aac04e8be90006)))) (q (q (q (ReplayFast.packedGroup 6 0x9bc0018a630992023c1d58039028e0f04682805504ae02b40f4814b0bf62e44064858506360b2c18f869280bf085c57680730051013600e8a63066a013201cc02514be00741378a630a0a023c02580e3031e29846c782ed051900b60f7815702ce33e2010c02502c2266400e86ab0042076c3f6850514ba12a2010c01d04de297c0a380250006297401a8c5d09c632bc28687a5198a143c0e2818d19c615040848a61004a29940108cef0c1e051c01286ab02c226642688a63003a29740e28003011e08a40b78947099a0684056814b0bf6010403a83fb12c100860a38025000632bc6628a5d038a063401a8d97031235fc53083c1198a29740168021028e00940018caf0d563174271801d14c605f4118805f156a00e44d8844317a61bcc5f4807901a5017e00e8a63004a051c0108e6714c237b453286ab133228c46a881c5006a365c70b8dd902aa33a407f8aa5022e30f42b78051016a017a0c6c6ab18ba138c00e8ab5007226c42218bd3032e2fa403c808b0461017e6ea8b6b078d00b65308abd003a00940108a63133205840c68a61011e1aac17681a50a0a363c137804a805709bc02f831b005a00ac115418d8d561fb410282ef02fb14143b54021804a008452f4171879624a45eb416982f605640b4416f82c2265c038876d0ef604ba0b4cbdb00c5051e00e8a63000629a40e28a5c812b369c47888768113115c1658cc880cf26145868de91a29018e00e826f14ba07140318a5f036605c40f3848f14862c640ac83f7133e1ad404a800302fa297400e806714c202245bd814714c60eac04784c918b6174c0a585fb11a9051e1c88a64811300741408d13099a02240e5406394be06cc0b88a43163205644cf86b5012a000c0be8a5d003a019c53081d302ce05bc0b9812f031a15440b484c91542298c5bc8903156209040a38a6100c629920a3c4471a261244048814682d300741408a6502d2018c53183ab011e23520d9c80514bd05f635a817d07ee05c40ec8a5e82fb297c52e806714c225842478171100a079a0b8ca5f02fa2994001801d00ce29845218afb14ba2dec0b8417d94ba0074531808f075629940338a6102fa2dec13781a7008105f60338a61038a237c3d5801d011e13240f6417191be00741ed84810a0209bc10481c5124e0b346298d1282d3297c00e81a716f5053e62e84e3136223c46388569188209a2096cb9f10160a02033ca6514ba290c03382d514bd019e0018a43102200741378925017e23f452f801d14c6023c35a89091216019c020814f058610d45c4812d01860dc408781650426076424783f7199105960ef83db0365053e3d58220826705c40be893a81cb132402080e50fb2053a053c0a706c504560b48165022902e60e280030171006600c8025026504060128100828312040a041f1800607c2104c209003902c635580b08463150c5334037806e2962108c1c5042108be26c870914cd08b626c8c3a845709bc075422987560072046c4ef0119005613780148097000c02541ed800607b20e7c1cf12cd089e00184c2844b000c366422380061a52110ca5d038a238a10ec003195e14342728b0718e1085e576893f11b9084e3fd899f032501a64248068841f2ab414042098262332200cc209003108365cc83868007000c00e420b80060072104c02509a9081e533873b0b21025604a8a6681cf039c533406380c6299a023c04714cd014e0298a66840b1bd453340998132299a0ffc4b514cd00860108a6683ef12ec53340098012299a0f9c3f914cd07be3628a6683cf2a0c53341c7838e299a0f1c9a114cd07765118a6683b721ac53341d992ea299a0eac45b14cd07462848a66839b0f0c53341c98a8a299a0e1c1e314cd06ee4aa8a66836b30a453341af925a299a0d5c4eb14cd069e3148a66834b0fd45334127824e299a0d1cd0114cd06866588a66833f1d24533419d92d2299a0cccb5314cd065e5c58a6683271bb453341919112299a0c7c75f14cd06365298a66830b0de4533417d9432299a0bdc94d14cd05ce4e88a6682e327ec533416f93c6299a0b5c9db14cd059e39d8a6682c7221453341619286299a0acc94f14cd055e39c8a66829b35840a68a6482a31dbc222414f89922e8a0a6cded1172357a0a3c58b14c9050624788eb14bd04f60a5826f011e27fc2dd88750b0a067c0028c26814f02b4053413b993a238a05dc0bb0ee104e61ea88e28263000c36687b48233297408c876f160504be3488a668233297458185e707b617ac0978a5f02321e5c47d802514ce04c45bd865514c104c60128a6700061b3452f87b503de1954530412f8bd22c0a08cc11911f623d42f485eb004a048e6178a6682332c0c52e40dd829209fc06e87ab01c104560cb8193051d044e08a87b4820b074c64940f782920fba031cb7b0d5e297a01ecbe916c200f202fc05f00c603aa037c26f14c6013403740e7909e20244aa40e3946e299a070c8e303ce13340e9893a81b326dc4c040d1891a2582066c99f14bd031616181b506d902fe4478a66817738942c240b784de17fa059c6ad0d4e0972053c3670082029c06c40b190122d9a052ccf9013b2a642ad409594720de2049cb2f01a50096012801c811b0eb413c4081922a0eca012ca5d004a13f42a3402589fa297401283f080ff298c6c28abf119e0acc45584cd10a1) (ReplayFast.packedGroup 6 0xfc0aa8e5707ee003453288b917d224f40e18003195e1434291802b1bae32540e680350782131c2608cc50f4a37b4025806b0916123423d8a95176a2ad43b882fd19c60c446d585411b2e04240148d7f19fd016e05a816d0122032c52f82c50ee2040c48a805b01461eb43108169010d01ae52e801d01462dec3da81c3029209fc1e081b7199225843cb84db03fa080c1688447145a038415381bf037a032c06d88d10e421dc417d83d88097007452e8c9507822dec08a8c0f01ae032c08888db036e25843cb80dc807f082c52e801d140632545bd8a5d11be05dc2234033803a29743b880fd01960802015c01d01ee2972012c13b14b9003e70b800781c6007452e800f007e001c1488493030605fc012801d14ba003c01f81c5000e2e1c1c98395070a261c532402594ca24a41c44007803a297401f800f038a09bc05f8261070a0e4c1ca8007130e2992003c01d14ba003c6778003195e071410e8025007e021402580a704de02fc130838507260e540158c5d15da33ec10b8d9718e2395c6eb8a6311e2299445c892917d201ac6df8ded1b96313c0198c1b0192001c03d402b803a297453080c30796298c0ab8003038a05e45ff895114be2cf415d82c5005616fc266814302e22992015c01d14ba071413780030056344a061c01d14ba071404180a112cd02fe52e8292814f007452e800f174d0216025818b0d56071a03dcdf70a721584042403f94ba007400781c504de00fc1ca8b7e807f297400e800f038a09bc01f838d16fd00fe025818b14be06ec03d8a5f009600fc2f085e503dd00fe00e8a5d009626dc530848f044a00945318157038a00fc14987b503560fdc4b081b70f562a8c10a80c680f7062c0128a630312297a025ca5d003a003c581402594be297400e802514c2003c0c78b02804b007452f808f04de012c012801d14ba003c00181c5011e09bc4718219009613241d58a5f14ca062c2268b1500f6297400e844d0756003c05f8003011e062c0e2826f1252178466a8189001a029c19a820c80f72dec2548b030782344c30e839309ee13bc0dd82c3018a0db424780c30645009652e801d001e12a4581807b07260e540d58025036907be0b581aa8317201452f40859cae062c282808483db33fc014405780ae00720f3c05512a1005e61e80790ade0142008c01d0022005c1798afe83c709bc00e407f8ff629846f68a651bae01fc01441dd99c62ad454a82d317d1076e00e8501080105de24083db02ee054c21b83a2818301543e74041803a13240478a470082030422341d989a6087a0eacb170136102a08cc4c704f103063d5812a80c7007414e8a610ca60f042af80c0801f00740318119001d05de00e87cf09ea020c0bb840a81ff009407f401b804a006a056c025015907460128206832700940c941bb804a06ea099c0250265018e012806280bf009402f4151804a0544533402d804a00b20d1c02503450736012860e81c700940714159804a05620bdc02502f500660128018839700940ee418f804a063a073c02501cd01f6012807c8247009409140e1804a038206ec02501b901460128050808f00940234053804a014a014c0250051072601281fa8133009404c4085804a02120c5c0250315071e01281fe838700940fb4009804a00220d9c02503e506be01281c6835700940f141a9804a076a0d3c02503a9069601281d0834300940e6419f804a07220cec0250385066e01281ae833300944a34197804a06aa0c8c0250349049e0128126831b009466c4189804a06720c3c025033106160128196830300940c8417d804a287a0b9c0250fb905be0128184825f0094097416b804a188a0b4c02502e502fe01280be82cf00940b54163804a059a0b0c0251845055e012816282ab00940b0414d804a310a0a3c02502ad04e60128b5080f301e45314021995e29746628035004104a65098a58822f066c55f410b864e013c1de831a82032f5c3d540c981922992055c42f015604a418e40fb80aa03f207cc0fb01f103fe0c78a5e803700345328ded1172006a007ca5f1486009400740cf803a089452e406994be267c034860480e7372c03940c991720b1a05bc04d138e00ca026ca651bda013205ac14904fe31cc0c040ad801a04bc023407f9b5a20746d6881b00fd02562ef826f027101e66eb814c80eb14dc03c8bd280e72a94080406f8d7e181a02bcba1016d0136067810b11721a62013c02701d500664f88d83033e006472b8186807329746628bee80432ad404a400d801a298401c861914bd00360068a5e801f20140b48b18801b009400e800d007220144cf87db04de1aac4c2848f07ee298c10584c9011e0eac0078a5d038a2584010400f801a00e4402899f0fb6298c00e820b0d56261424783f70992003c52e402191aa069c532400f84de07144b08b7b050100360068021003a297c4cf8a25058a013453184c9011e0eac001826f00de28c442a8237014e184441983e6801b00740108a63001a003c415402194c60cdc03984c9003a023c1378a5f028e31742718003195e14342878cef1bda299452e87a50d56071467d81e90a82052c6bf8979028e267c531801d14621b6c0108225000607144298abf1c2e00e472b8dd9031e06a438a8d970bea015a039ca5f14c60074047807304de012a039ca63009a0ce42058b15003a)) (q (ReplayFast.packedGroup 6 0xe4552801b006e395c0a6818d045e045c1ff863b0ba6032400b404194ba32142568abe806f00740078a5d0dca399c137800d117207246eb808f044e132405c80728063297400e8a5f038a09bc0c286ab133e181a016ca5d15ca000200fc01d14ba03b407780f1021a3894517401b9bda02da000c04114ca0004016800114be267c35a81cd0c0e007452e801f14ca000c00d848d00b20f043298031006e11342ef81a104fa0674137813713aa24d40428b1509de037c07a403794ba00c400d80010ca6299452f848d02b60a7402c81cd078200dc0b9870d0f121e5c712845d027e0284022840b030616b2022c1c5173d0106531800d000e0f0404f402d839a05840be802d14bd00de00e8a5d0ca6073414e800307ee05ac068826f08961f3c09689d500c500c652e80010d6a0734532801b14be267c0b7848d02b6033c0b083c1003e058c0a3812f0f1233e4656855107ee059c31e86371562034445e80c705a210dc022401b94be007452e800f14ca0584000801f000600c400d8ded039a22e472b86b504de00dc0c3815902f632bc638800b007e00f42a081c5026600240d9818f024e267c36880b1014a365c08488730132074413e819d012a086c020801d075604f407240419bae00a46bf8cfe807f31c427287a4807b297401a8caf039a3314019403794ba003c6578c710016139401a80cf003e072c0b9803f1b2e33143d2879718022afc6bf8511093e00dc00e8a5d07560b4c02040379bae00a467f803383ba075c671401b803a297400f8a650002000c018826f195e31c400584e50dca1ad401a8161039a0f041fb83df07c223ac0e58cc50f4a123c0d9870d133e2f4c038843f156a338c2a0801b003a053c5b680528037006c6eb83ab03aa010402a8e248063007c00081cd02c6051c2368023828e058c0bd80a48003000c00e800714ca297c175850119d600c400f879f07b61ad42408161039a00cc01b8a5d02c207341e0801f03ca06e400081810346048c1688797062603040114037806e071452e4037806e007452e801f04de077c1ed82a1030e25dc0ac80b1013a0264226827d033a076c01282cd04e500de00e8a5d04de237c0ef82a109020bac1e08d2d02e60a043cb804f006e090c07a832b004a020c0ed403785d60e040ae8b8c8067297446f83db09020bac1e0801f03a600cc0c081a305a22b8c01185af01f210dc3594033828e058c67c809d003d008e07c80a90155007e00283db003a001c52e800505d60f045bd82a103be237c080801f0a02001200fcceb158e044c57182cd052601b40ed401b80362992002c01d14ba00cc0678b7b001a007c3da86b5039a0014137803d1bae2c5c264808f006e043c0888023015e15c402482ef05da069c04487cf1165012600e800714ba2dec05783c117c21dac1a4835102be0c3c223896103b2236a011ca5d003a375c1d58005011e27fc532809b001a070c35a81cd07820fdc1f0895111d2066458a805500822274011814100d202ea01eca5d003a00cc1378b7b0d6a07341e08003038a0a4c532803d18e220e402c848d025a275458a8023019a297c30380ba807b007452e8a65000a2f4c01e8be9127a22340018caf15da23c401a80cf16f6003400f84510a4604a46208ce30a82008400d4033803a29740678b7b001a007c2288be9127a00145e9803d111a148c09c8caf198a23640f18035156a338c2a08a65006600743b1813903a600141d5808f0ba627fc06682368067375c00d801d14ba00145e9803d198a32bc55a803516c22fa40108da7160a25c462e89d510b603fc1c4401b801e37b400688b91cae399c0e6892f003607246278d810c32365a002ca5d0526001200fc1c3039a05f40b18147039a067c52f4005803a29740198c950096007452e8b7b003e29743538a6501421e0c002804911be2972024c0cd00b6007452e800f17d23174221893d111a000c576800d038603340e68b7b14ca008c28586a70a460f040478a8d01961dc4606805518e201244a88dbf0a82258401f848f062205540c98a5f1b2e04240e28e570042372c03f405b94be0074001800d0ab2024c48a823704de078402d401f888e297400f86a70f06034c52f404b94ba001c00e806b00960fdc607811101aa032c06b83c1022a000c4b081c5091611ec1838025155a34140af808c810b007452e826f038a238a03dca5d063a0c8c19080df155a07aa035c01d14ba303c06a80cb16f6000c0e28d128097007452e8033181e035406583c101f632540258a5d003a303c08883c101f6045464a8b7b0f6a132426384c114c6236c0e1873d0f2e04fc0a98447059605946648951039a03342268d2d0fb6297c0a38cf88097012c52e86a707be1f3c00181e9019a052c092404b8d4e000c0e6803f0095016e63a8a5c8097297400e83c116f604040958446807f29740a089608067007452e803f001a07340e180030096016c00e8a5d009600fc532800d0386000c35f81cd04fe32541e08b7b014201ac2668d2d045e041422382cb0282041c0db81e7006501ae52e801d0142070c001802b0d7e2dec3da81cd02920f0405a809101961dc402a895100f611c422a806a80f7106c0d78a5e80b7303c06580b51a5a058c0a3846d14bd012e52e801d007e00340e18003005632545bd87b507820fdc0ac817b02aa016c52e800f003a) (ReplayFast.packedGroup 5 0x182464e8014803f007452e8013012e2db420582cd12a2297c0048017023614146388003195e002c0158225038a09fc0988209091e23ac0aa803f1cae33ec2a08025017a019c6bf87fb003d0096003801d14ba025c5b6840b059a2544104847b044a088c0a48d0305760e9c2238a2d037a182200fc00f14ca003445c81611b2e042467f807e800b2974007801d04fe005c6388be916f600145d383c1095204d40218cef023605e412681750a0a13bc0018223026e297c0ea8caf1bae006c00f808312a2102c1668209091e11ec4758bb502aa1dc417e8e57062236ac6cb803900bd007e00e8a5d16f604c409b8223038a000c0bc83c1010a344c165801f14ba0b2c23d832312c21fec06c401f9b6608040fe80a112a210a200dc01d14ba26941c780830142073a009c01d14ba004c28281cd0951004e52e801718ba138c4d88c71114600240018caf15da004c52f818f1b2e35fc3558ded14ca06440008e5719de04dc10b8cfb004a00da009ca5d003a005c6388c5d09c626c445180090d56299400688b902c2004c282800119de000c13781c5044a32bc576893f19f600b472b814d02aa266411689ab0fda00e46cb81091b96006c017800f14ba00746cb81c504de000c004800d1cce2e9c1e08405003e35fc552863b019230f42b7805100f20eac0478d1d004e0752017ca5d003a2dec1e08c93036e02ec1ef83e107f601543c2402d94ba0004677801718ba138c4d88c711146000c6578aed19f624fc09b80130a0a00246f68a6514be063c6cb8109004a35fc01b402598ba138c4d880388027000452e801d095100260048a63003a001c1758501002600b2004ca65000e297400e816103be237c175800304de07142018501026e33ac059802d0026020c47180251a26037c2588b7b14be1b8c004899f00c2017438e808101d208d428d80d30f2a217c0a585b50c1626fa016c007003a297401682cd05d61404675813709f60714137800307b6237c2058b99028a11e4108820e805b001c00e8a5d038a1404137801701660bac675813703be12041ed8cc9041209cc2198ac3023e2dec64e828714de0ad43cf80650e3a00bc6908676802f007452e8a4f0002297400e800f005a297c6bf8a65001a22e40b08ded00ee32bc62e84e30a1a33bc13781c5052208940c28b8709de13dc733815b091a00c46cb8017003a297414881c504de098c0bf818307121aac4cf818502de011462e80750a6e022c5e9404581ce194c2268056802f2bb410b801714ba00740aa8e5700ee00b453281c504de06140188d97170e13dc6778d7f1bda32bc62e84e30a1a2bb410b8cfb007200da00bccfb19fe))) (q (q (ReplayFast.packedGroup 4 0x26940418085043207143dc84c709ea052413f80010012001452f82ef091e06ea000c001003a297416581c50006004c00289a5010602144b083f700162a1c0e6870c80031eac01d8001150e07c41be80eb00c2048400f400b94ba07d40fc8106800b001c52e801d0026071400a8ceb004a297c0138013002a00946bf801d14ba00240e680171bda299400688b900260014001802b1bae04dc1128223006a008c00540278ee629bc0ca801e804b00741d684710231007e00e8a5d026e089411181c50006052413f88db0e422b0c23786510239005600e8a5d0026000c0158dd7026e08941118ded0012299400688b9000a00d400b850509de297c00a8cef1afe008c00540158012297c0c7801d14ba04dc2778003002a021406f82190026297c004811b078214140e28ded14ca003445c8005029209fc18d80ef009e03cc00f8d13131e1134165807b06fe123c54288eb0eb205aa011cc89157e01040de8c10801732bc63884e515da1afc4cf816f001e31c4657800b0a22299400688b91bda01bc6cb89df004a06c40d68071034a008c01e8e5703d900960078c71195e002c28889df14ca003445c81611bda02b40978e57005233fc6628032802b297400e8013012e04dc5b68a5f00120f0427782230106102c166801f031e16bc085847b0382) (ReplayFast.packedGroup 3 0x338c67f8a5f10ce148c28889df009a271452e8013001600240078003003a001c00a80051afe3174271850d0f4a33144d88ab519c633fc52f80170d4e049c43386e51cce07141378161033600044cf87fb03462a940a8863b0266032461e801900f2174c518814b156214ec43086de801b297400e800514be293c0c740018006002c62e84e3136231c4010814f1b7e2f4c5f48005002a00044db86b5039a1e7c62f85b102c60b5a003c00714ba00740068a630a02004404d8400802f073400ac01d14ba2c0c002818f14bd004e01a8a5c8017000c657400980023652002ca610003004c002801b14ba00740018013000a)) (q (ReplayFast.packedGroup 1 0x264db8004800700040038005002a011c0a3807c8003299400280ff14ba31f4009800b001e00240028d7f18ba138c2868e570f4a331400689b1156a) (ReplayFast.packedGroup 0 0xc000801503520012001c0070012000a003c197000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000040a00000000000000000a0084010000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000040a00000000000000000a0084010000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000040a00000000000000000a0084010000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 76, 86, 91, 101, 103, 173, 175, 182, 230, 235] 0x840000000000040a00000000000000000a0084010000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
