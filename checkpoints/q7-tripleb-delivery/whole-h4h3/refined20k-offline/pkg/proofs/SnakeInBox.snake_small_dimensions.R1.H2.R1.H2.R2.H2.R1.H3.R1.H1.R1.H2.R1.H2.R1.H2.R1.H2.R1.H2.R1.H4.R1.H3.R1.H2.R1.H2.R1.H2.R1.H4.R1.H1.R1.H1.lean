import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x20220430841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xce595242)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439833) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1111f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d452825) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbf57723a)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbe15c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x15623c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd5da4246)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeddd4254)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12789e)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xfc5f13e0)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434865) (leaf 0x131832))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd1d9c336)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdf5b736c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf95eb25a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x15a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239462865)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xba56d236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf15db256)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x108a0f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c668cb)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10e1f5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe45c124e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xff5f725e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c69857)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x122894)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe618c29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe7dc838e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d44e895)) (.fork (leaf 0x15229c52889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e43a839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc157b2f4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf75e725a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c62ac51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124898)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x85)) (.fork (leaf 0x1762744d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12b826)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe35bf24e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f43a83d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xc8589310)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12f8ae)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x107169) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x123896)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22e44c889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12a824)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe05b9370)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd618c2582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdb5af24a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0x109147) (leaf 0xbd5732e4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe5dc4250)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c69857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xcf597242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3345688d)) (.fork (leaf 0x10f1a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac3184b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x15629c51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023f460881)) (.fork (leaf 0x1762744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee5d53a8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ba354668c5)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe2dbe24e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc758730c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xfcdf23e2)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a432829) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd2d9e33a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22a452889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdfdb836e)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc3d802fe)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12581a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10c175) (leaf 0x126645274))) (.fork (.fork (leaf 0x104147) (leaf 0xbc5712e0)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x17627c4d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac668cb)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x128820)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcb58f240)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xffdf825e)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd159b244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1298a2)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdedb624c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf85e925a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf05d9256)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c678c7)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10114b) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xfedf625e)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba15426845)) (.fork (leaf 0x10e1a1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd4da2246)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5563234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc7e881)) (.fork (leaf 0x13e2744d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xecdd2254)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe0dba372)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11d80a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16a2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe65c5388)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043c871) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcd593242)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda19416825)) (.fork (leaf 0x1822844f899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xced96242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728e3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e638c69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbfd782ee)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15626c45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd5da4346)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee5d5254)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a2334648c5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe25bd24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x103163) (leaf 0xfcdf225c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd259d338)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722a452889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdfdb824c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f2fc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e82c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da39452865)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbbd702de)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf1ddc256)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c668cb)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe45c1380)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcad8e240)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xff5f73ec)) (leaf 0x1e636c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x129822)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12681c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x13a2544681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xee1cc2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd7da8248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x1b62744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12b8a6)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be35c678c7)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3945a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe35bf37c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f42e83d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x120810)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1b435863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd45a1246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe0dba24c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10c147) (leaf 0xbdd742e6)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61d439833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe65c5250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043e879) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x121892)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x130830)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x122814)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738e3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x114197) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2844e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12d8aa)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1d61b435863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1662ac51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5)) (.fork (leaf 0x1b62744d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeedd63aa)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668c5)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe2dbe37a)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x104a07) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc7d8830e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12f82e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844e821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19226444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x123816)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe05b924c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4581300)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x15222414809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfadee25c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc35863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x114a27)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12589a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc39857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x105147) (leaf 0xbcd722e2)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5b036)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12c828)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xee1d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be36c678cb)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1288a0)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c244)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe95cb252)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf8dea25a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1b23542c855)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x142854))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d81b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf0dda256)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16a2744a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10614b) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235464859)) (.fork (leaf 0xde1b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xea1942a845)) (.fork (leaf 0x1141a1) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668ad)) (.fork (leaf 0x15623445883) (leaf 0x141852))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd55a3246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5d64234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc78881)) (.fork (leaf 0x17627c4e89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xed5d3254)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da3ac568ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12781e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1341680d)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b452825) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d88a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10d1f7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe6dc6250)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4c2394605823a047c23d460392da256c24b45f7897e123a2f4c7d30fae11da2f2c48f0bc70ccc1988472883b26e43fc841d0ff914863e885208b930c34187847a8b33392472c45158a2a329a2cbc5151949165628a8ca28b27145465045918a2a327a264c4c91785163e2648bc08b1b13245df458b89922ef22c4c4c9177513be2778bb48b0313bc5d9457f89de2ec22bec4ef175d15b62778bac89e713cc5cb456989e62e522b3c4f3172515962798b908ac713cc5c7456180162e1a2afc501166115762808b2e8ab7140459645598a022caa2abc4f1161d13e627c8afe8aab13e457e44fb89f62bc2282c4fb15dd13ae570850509d62b4a2a9c505159d15464d486428a8b26b42a242b393560aca04fc9ab013d02064d380808a9720c453b88348a8f25e429ec737119514a64d7809b0a4f0f2408745238fce1486432882e8a3f16e436c451d865a11ca28dc4890ae61f742b54519822626ba28bccb90e7232ea28acc9b00023272289cb990c7e2e6a288c1bf136505964d5816302c9143e4d7810f00ca0452286c4890fb61fcc4dc807b00ed142e45088a308ed142649688d28a070c641b682ab06cd13f65838b0909eb15f44da409d813a26da279cb8b09162e32277cba91756058e4d98163136d13a65cc8a051735139e5e28bc7099b06644d944c9976e12a45dc410b96ee2dd44ff8b4a820f2d7c0838b608017002c5b88b5f16c20a1400584ff0a022dc40858b2116622d0c005850109e22dc40858b7316ae2d645a58b3f165e142458f4285966a27ec59b410b96c22d7c58b89ef1631002e285810b0a022ccc27f8b2509fa2c5427c8b05050a133427384e909de13240058e571caa2a52005c00b154513262648ab089df13cc55d44e989de2b22273c4e915b113362668ae8850b13d457b410b8a0213fc27884f909f62d1c5a48b35166e2cc45908b23162e2c645888aff15e2042c27584e715a22b4c5668ac1050a2afa085cae115b62b7408585028a17140427f84f116b62d745a5850716862cc45918509961e2c1c4f48b088a0f2d2c59a89f7166d14162828abd090a2afa282c4e71581140e2f189ae8a032c9c2468b2889ff13c427e8b1289e313fc28084f109d6139c5718ae515ba2b445698acd15820a0455f450189f62bca27fc4f9160113f627e84fb09ea2bd227ec4f9160513ee575800315d913e657c848915f513d626684f115cd133627484cd15ad13a627784e9158d13be27984ef157113ce27984f51caa394c54944f580162a82279c4c9155d13c626684eb15a9133627484cd158913a627784e9156d13be27784f11ca6394454844f180162a7a277c4c9155913ae26684e71585133627484cd156913a627484eb1ca2393c54744eb80162a72274c4c91555139e2668ab309ce13a47268e4b151513a60058a9889cf132455344cd899a139c7278e4d1519139e0058a9a899b2aa4264c9ab1549002e4d38a968013002451f800a898f002451e800a896b002451d800a8967002451c800a89630024518800a800f002450d800a800b00144ec8006895300144eb8006891b00144ea8006800700144e98006800300044e88002891700044e78002891300044e68002890b00044e5800288ff26b44d489c488f726ac4d389c288ef26a44d689c088e7269c4d589be88df26640054451932e002a223c995001510e64c6800a885b26240054429930e002a213c9850015109643d800a883f1d04003441d8e7e001a20dc73d000d0fee388800287f31c3c00143f78e1a000a1f9c70b00050f8e384800287c31c1c00543cf8e0a002a1dac70300150e9e380800a871b196c00343778cb2001a1a2c655000d0d0e3298006867f194400343278c9e001a192c64d000d0c0e325800685e7192400342cf8c52000a163c62700050b1631280028587188c00142c18b32001a15fc595000d0af62c880068577163c00342b98b16001a15ac56700050a862b1800685231584003428f8abe001a146c559000d0a2e2a980068513154400342878a42000a142c51d00050a0628d800284ff001c28c800484fb001c28a800484c3001c28880048423000c28680008373000c28580008353000c2848000834b000c2838000833b000c282800082f7000c281800082f30024280800a82ef002427f800a82eb002427e800a82e7002427d800a82e3002427c800a82df13c4004416d89de00220b5c4eb0011059e263800882b711cc0044159858e00120abc2c500090556161800482970b040024147857e00120a2c2910001050e147800082830a34000413f8512000209ec287000104ee1408008820309fc00440f382f60012074c1790009038e0bb8004819705d400240c382e60012059c171000902c60b78004815f05b400240ad82d60012055c147000102a60598004814f02c400240a5815e0012051c0ad000902360558004810f02a40024073814e0012038c0a5000901be051800480db01cc002406b80e20012034c06f0009019e036800480cb01ac002403180d20012017c031000100b60178000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x64034803b0006009c24283f9136226cc363871f1362245c42487070d460ddc17982b5136a15bc3168476856b24b415a43f993621a8c424891707f216842e887570bf21e543c98a6308fd0fe636389b287c70f8c1fc87928dff0afc15e85cc8b8f21242e346dd8822271a363c9af04e6046233ace010966380a319c8490dfd17ce50982428bdb26bc13681188b8b09ac36743739ab20dcc6ad446b9ba2374c47488eb08fd107e08c89ae87e70c6c24a435b8b4226ba13acd2d1a81027e6cc84b11b3500ae711835a803300640348027005226cc04f89bd0056138408988490eae1ac2089c9af04e6044a015c003005200d401d8039006e0064013802b00d226cc13a83f31362245c424874f0f2a1f14373816908fe0aec2d685d087e700a4013802b00d611ac4db42cf87a6124215ac73307e6233a13ac9b10e3e1b1c13989ae813f027c0148027005601ac0348037003226c413a809f00d200a401380190dea17ca13ac7050db904361bb82f3119d027e24280030052009c0158035007601ac0348037003226cc2f989b1013e09d436389b304ea26c431982cf021a0ad2167c46b136d027e014802700d200642f9886b013d0ad648b88950e5504364d982750e1a18cc42489b10dce043415d85e10bbe196c399872f08fe0b3c424810d0bc2167c32f8477056a1cc2167c917067d027e01b89b1083e245c013802b00d626cc3a782cf013d11ae4d9826b03920804120441f806a000c0148027005600ec0358069007200dc00c85f30cea107c4db826b1365107e04e85ed109226cc4d886c7039218a42e2816308d626dc1008241021a0aec48b841e8dff1d343584677862e26e220fc7070e12107c396837708fd19d604d89b68be726cc4d782730225171e2d6874d106512d625a8e2c86b712d471543558e2226e200cc71b00320d5433b89bc86ab26cc38d8019006e26c4035802b004e1bd437f82cf84d626da153c5a10ba105964bb897313910436373859f0ba1006638d886f0072212401b89b10076245c1538003004e00ac01d806b006e19d4392835b003204344d8891713661d3c04f826b136d04364de89b1122e0d544d985f302ca11fc0b4810d04d626da086c71b021a0274035802b004e00a400e801b001e003438c81c8854f1d5c3c9416993621b9c39e41658aea26d2050c2a71375027e3148931112a240a00cc003007219d41aa835b0b8e26f401d80271366212401580371362245c38385f30e4a1c8423f871b021a0274035801d00361214007800d0e821a8c135827505e60ddc19f809f0bda0284384801902d205940e2846b119e0b3c39f4741800600e433a835506b6171c4de803b004e00a4424802b006e26c448b87070be61c94390847f0e36043404e806b003a006c242800f001a072431987410e331b3c38c474182c61c1c4d886e706ee0cfc32f873f119e1ccc23b856f13691cfe1f984770ade26d2390c575136917ce390871d137626e4252834a8b8f1cfc4d9826b136d17162e285c70be51cfe01389b300d600dc0158035005200ec38d810d0e4a027401c801d0036003c00681c90c5211ac39f884913621b9c2cf85d10576245c4d886e702c621240018707083e1cf423f473f8482080438cc719013d1cf6332833e8e7725dc37c899a867f26c433d833f0cf11cc63a6883a86ef0ddc4d8441f8e5e107c396c8cd1512233a316c9b10cc218b433c472b8cca2402179c2f313611ca62cd856a8e4b1c6c01b89b1006a00ec42486a30cd91c8e25284928cef1384381437786ee0d1433b471f90921a8c336471b93da26ba38cc165014211c40b447158b5a20d2388c34d143e0d3a387c47f0c121d2c38a87968e1b26cc23486288e17385c2578e188e131e743d587948e0f1e4c5388790896b389c25a8e288e0b26cc13589b68bdb17b44d742f385e60c0c33b47039092168443786e28e03212435846ff8c5224c436b46f589c621243a686b08daf245c3a786d68d331a6434b84768ceb19d44d7803509ea00dc4d8803b10921a8c33646e38eae20ca362c7ed0d8917b62f68a510bdd1b4e2d385ce8ceb00dc369806900d600ac013802913da1b8c4f68037136200d427a8069007600ac0138029109219d413989b28dc726c44d982730dbb1d3c48b85190c5224c442486d7137a138435846d7912a240a369c6d300d200a401389ed0dae146427188490e9a1ac236bc27313651b563a686568da700d427a8037136201a401d802b004e00a442489ed0cea09cc4d946cf83d60902363c8490ceb19d4373864c8d8b1fac23b41c9839226ca358c5a10d5f21ac41946a38dd626d234ec2bf068611fa34dc7c70f92272233ac2450a321bd4336c5cf14a21732202c403143e101232ecc47042a312232dc7b914e21eda32cc6e70c99151e30d85468caf1f9c43288388cab1fbc23b46538eae23fa265c4b509951946139824a8c9726c437386650c95193e38b87928c9b21242d685ce8c9726c429b89170cf1181e16c86068c93122c34986310c55190e4de86930c83256c4a3463d82a218d231dc48b0c62198431546398496285c122463586e20db423d4633926a18a60e189b28c4f255449189928c4b00244998977133518764de895312e61872311c6b10c1118863dd8a6d0f7d187e4ad895f069118764a689bc8c37227444f84768c131f2c3e2847e8c0f) (ReplayFast.packedGroup 6 0xf362ac878509fa155428285530f610d4643b83cd135d05060a089bb137204f40a183510c7a0ffa35dc4ff0e5611dc2a086ba8bcb26f425f85e48293122c0c9816102911d1639787448e2700043ae87330e25150e2638992880f26ec4af895b0a86101a385c0010ebd1ade24486b6893326f418d84a50e16285c24c48818e1626f243fc4850d7521f6244809900ed1cee244807b063a01da284c0090e750ac615885088df709c437d4335937a0cd42fb451b8b7e1a3428d46ad8ba2292c2eb46ab9062295c41c4497936a1ab452686aa892726f424b8a2d092521ee4de8499142e124a202c405137502d624680b490e7125c4de448f891e26f2437c49913791aa635489b48d4f1a9c4da48598d5a26d233fc67f13610d261a489b890af000438944ed898e13b23fdc7fb137118964348624852700041494585813a26b42c247fd8ffa26e2429c3ff137521462458148868f0d1c4dc434b869626e21a6c34d1371213e1a889b887a312c41e8434f869e26e2421c48900ed00ce2428032838b07144d9462b880e26ea1fec3fd1375100e20189ba880310044dd4475896611d20e0c1c1136506d60da89b0835f06bc4d84075800601d20d5c1ab136106c60d889b0836706cc4d84283891618aa104c209136d082e10589b6840f081c4db4007800e0a0a106c20d136d19f633e89b08cf319e44d8483f898e264a413c94d13791fde004899a8d4b25144de45f58d4a26d22f8c94f137917be4a589bc8ad7251c4de4111822226ba087c10f135d124624889bc8acf12242b5455b8bea26ba29dc5ef135d13ee2f889ae89ef002427b4049809214ec4d840bf8ace02fc5bf810b16ea2ddc5c08601135e2d845b28b4f09f62cd406b8b36850b2cd42de8b36817f1fdc2ad8b6116be0a142ad8b5f0fee02fc27d8b51167215643c284fd0aaa14143d8855315962774566428596962d3c14284fa817f2cd405f8b36904b0d9431a836f06d607740ef89c6903b26d42bd895b0c7e1a920d6c1ad1361206e42285ad0a95206616e82e308e5205e06980cf08e52056370857b0ba5204e4d9819302c21442408c82f14e620d2407c9b302be07340e44807935e09e402d810e900b0f5c23948018012136427b4115822a26ba3ffc90114ea23ea3d8c7b115bd156e2ad8b68894f129c70e47f9894e386a3fbc55b16d513f627e8b0a8f0b1e1458d47f3936e026c13c82048fd737dc4978df88623342c1888d0c8faf356440e8d5a8bd709c41e685eb02211f0e424870510621d6423b47b38a1e11ea2edc76b05be20c22e1c00508f51586640827118fd157662b8c351879155e68587cd1a19150e15289b880c7018c2a189ae8a4b0354270824c838f071c4d9450792aa254c4e4450188d2060c22044ff8cc2199c23b427184e226da279c1f503e611ca278c6690cd611da277c4850a4913a6055814308e513263ee87d908ed04664d7851913da0462083c36f06d6271a081c83314f620ba005c4e90f66132427784f9174e13cc2ae8557001613c427f8501170e2dd45c48b350a0e040c59b8b770b862c22081cb0f1646041c59b8b3516ee2dd458b8b190206176c4d7410796622c7c5978b4516ae041c5b645578aae2cfc2b0810b16a515762b0810b0aba2d5c5b7800b17111ece2738bd089d32f945f187b317a613a45ea47b389f22e8c2c0858f0ad3139c5e744f98ad21ecc2ad8b6f09f215745ac47b3970a156c5b48b5f16c22e0c5bb8a0116e9156e27c8b5516a6141c27dc4eb167513e62758557168113ae2ad87b30f8613e427d87b109d51f0e27e8b0c8f671e1458e47b18f6226bc56d854315b91ec656d806315b91ebe6468007191d1eae663800519911ea666a876b19ad1e9e3d389af1b1e0f346c647a79b1a21dc6c7462d9bda24646f744a7937618b470c84a71c2d18b631689bc8f3f38e42638e3a8abf39040048e428abb155c5a2855f0f0a13fc59045578aba1e7c27e85568f3f1e1458f4205840a26da3c4c9b303a201543144785962e027458c477996ea2ddc30a860f08fd1dc66828d171a32342c6868cff144633da026c539134e01323b7c9b906320a6c1a841c38a56173a0dfc9b3037e02bc0e142f593720bdc17a83508edb123423d475f855e0b74149475380020b4414e82928e93240453c88fc8e8f1aac4da474591d2234a205cdd10816374a35dc59d0a56149235bc7e30ae215aa2cdc59b0b3a11da359c6b70d661a6a35bc6b70d7618223a1c09308f51afe6238c490d7e26d23a0c9bd128a29f44a6451d86521472107c20f136d129e25389ba892b12544de473f937a25e444a89448e7b0d7c0a583648cf719ec4d847318bf611fa227c445089e271a395c75f0eca11da031c06313651c964dd844d07aa0ffa1efc0c1018a11ca1eec3df07ba11ca391c243049a286436c47218ff226e238fc4a507a6126a38dc81f104211fa38cc89b11f51c46139817f0c711c2e18d8722843b311c10e8c488d13185c30c89c88d0b1a1434489c88cab1fc432a47098ea611da382c7ef0e091c1e70f84c31c410f8e1f187058ea620c236bc5a110751a8e2d387f1106118b670b8e190e1625744dc43f98eaa228447e42f3940e071215ac92d0dad045e397872d11be238c4e4403b9132225c23b40399802305a01bc5fd0bfe059201ac86b107500a608b89ae803300a401a80370072))) (q (ReplayFast.packedGroup 6 0x2ff24f6c9b102fe27624f5c8f70ad527a64dc807d06e20d520eacbfb03aa2ff24eecd5906fa356a4ecc9b108f6238c021894e93af36dc6e349d5935e274e04d810e8e3715a42c742c19ab21c6c6ad42bd85820af43fe49d18e2e215a4e7c2e105b611ca4e6c1e703d211ca4e5c7bb14d61ef24e2c25302fe09124e1c325071a1cb24e0cca9014232aa4dfc00108e526b66548727195526ae12b8251138d26a604e835e934b29143cc4345868a1d1a4d1c9af04e6043a4d0cd511acd267e139899d832e09024cdc26d0d9d26660ad89c69217242c48a89c8932f13fc47e49959b76264e6e48dd893231cdc49687c0931f23743d384b5112615a4015858e931b094c388498b84da26ba4c4cc291879261e3ca8a650f2d261648b89b0930715bc2b345358482282c12342a18a6a1e54150867a930314cc2fd85d492eb113428049718b06159a22fc45f088125b642a853712d125ae2fd869c92d315ec37585ce92cb26bc06a826d021d12be4b684af137125862fc85750ba5257e24784bf136d257636f89470db124d649a84690f6d08261048a07041525660f58930924f249c4abc9091205248e2528922929f26c40d78a03036925364dc82a306da213a4a5c52d09dd06260c4847292930f0c05e839a928f198c32f84768a5f14bc27748a9902e22a24a2c5770bf2174a49ec47f0c121cbc3e0493b937215e435482c10ff924de38b87129263032444541dd897e130c35241d783ae077431a492f83ce0522106c9b7041a27c410742f393660bcc3144923895e15aa402c3d51009248625f89b685370a6c14940c7807a031c0c08032923f26c44838635123b05440d9491b83d626da488c9bd097e123c487c1f103de11ca486c29f0525241e0e681d10c6923be0b08850835706ac50481ac91c707340e8847a91bf0354454c3c307351d2633289170e91223e1ed888d894a126a445c26b04a605fc12644af895e26ea444c9b1008a07440d8403f807e066c01948878b62159a376c2e505ce11ca1fdc769105d0fde1fd83f71195189e6b38d6906e635346978d38898f211c26386ed0c4d22166da8dc48b1736a46c2858a9107357c6b848799a6a353a43bcd351a911ec66888d248a0b141467d47af99ce33ea3d4cce71a0116462c887a88f57313462f479f989a31923c2cc2518711d7e6128c3e8adb15b460b40c181822fca394cbd917e51b0e0608bec8ceb2f645f645618ac2223c6b945618ac222346b045618ac2222c6a545618ac2222469b45618ab2221c69345598a2e1ebc68945178a0a1eac67e45058a2e14142ac85611961145e28b8ce88a0b18b4282888518ed18b62c4888318c116262c48877189d16262c487b1187516262c4879f184d16262b68785183115b627385891805139e060856d17dd03062b184e717b501de24480c100f607a403b454f8fda15bc24486950b061ca22a6c8790a9d152649b854c89cb26442a444c5931e25c2238c98f0d8510662388418856f131415b4083898a020a027c4e5009d13ae27588a887ff13ac5b283ff0ebe2df22b1c4eb0ac619d45b344a78c5a129a448c891094d229631688a491bb224445248db9b9a377a46ccdcf1bb9235e6e68ddc91ab36bc6e048cd9b5e36fa463cd7d0b25230e6ab8d6c918335546b648bf9aae35aa45ecd551ad522ee6968d429173341c68d48b79a12346a45acd091a3922ce2bf8cf28a2b31ac28a48b198da1452457cc4518b122b660f8c308017002c60748ab80163032454cb650ac513ae45484eb167922a659c8b508abf38c42af458f9c5e157a2c0ce311c6915a67178e34817f02fc5fb44fd817e2fd2005c0bf00162fe227cc4fd17b902fe45485690b1e160405f84f9174922a627e8be0914f13f45ef455f9c66157a25ace250969129e70a84a6914b384c25347f99c221fe2449ce0f0ff118b66f5862c912337a431645979bce165a3d3cde50b2d16566f185948b27362c2c9458d9b12163204fcd87013e1e9c6c9409f813e367a447cd5d111b351c445cd331113348c443cd0f0f5f33e43d5c51719c915fe65b857e8afb32d42be4565996615923d4ccaf0ab1145e2b087a90f5632b428b8cbc8f571eac66547a98f52336228acc7d0a29155663d85548aa731e42a9459198ea14122b0c8850b221ebc639856119051ebe3d78c90910b3174441cc4b10ef30dc3d8cc230f3f30543c2cbff0b132fac2b6c4e717ad158e5bd83fe89cf1d7c27385890ada2e745bc856289cf139c5e4475f96c619d659c8b4c879b2b341e6459995960f322afc5990abe1e7c71f455f8abe391a2ccc5990cea1e7c71e46758abe3912316c6751bfe18b46fa46758cea38222cbc5971bfa18b46f945978cea381a2cac5951bf618b46f845958cea38122c9c5930f4e365a2c9c09f1b4516362c687a71b29163604f8da08b17162c3d38d908b17027c6ce457f8afe162c28b8cc48b171eac669457f8f5233822bec57d0afe145c661457f8f5633422bec7a919bd15962b2857d0a2e33022bec7ab199d15963d48cdc8ab315642b28517197d15963d58ccc8ab31ea466d45158a2a15642b08c8a8ab31ebc64c45558b2e15542b08c888aab1ebc64b45538b2a154c2b08c868aa71ebc64a45058b2614142b08c848a0b1ebc64944fd89fa163405f8ba10afd13f62738bcc87ff0ffc2c5857d0aca2e7a1ffc4e71795) (q (ReplayFast.packedGroup 6 0x226c44a8490968b06545a1c05f00652d0629b8792967f036c2394b3d883611fa107c9b704d60584107496792ce20fa59dc3d907b611ca59cc0d910852cce06680d108e527864d7811513c200a2598c59911992cbe05c818114752cb6422883493c726bc08a89e3083d2cae6b18b29954a35d404f45db9082176a593cbfb0d0a2ff2592c12b0c0226ba089c9af00c2044a104c209136d29062e98a410ba92c8e5bb8b7502562a4c4d74b218ec221ac4174b159636152c4208b14963f1d845834b1d9a161f346864a239a16288c68648839106162a58dc7df063626e258cc9c708c6074c3144b178ece13c258ac31b13711c263ac87089627371c6d98db6945701840884873937a1244515887295db26cc0cb8aec962317042df803a961f19a444c88fa961b21ac422883a93bf1d3c48c8902836b26c40da89df036512be25789b48b5f16bc59b810b16c22d7c54980bb1696158a29ec9af04da04520c5c92d0a79061e0c3818b08e52c2e18d89b90fbe206a546c9b10a6e2a32584c0d90dd9265642d899495a321ac4d74a538b5e2b42291c52314a6195a583c83914a620ba513c95b144d087610e865d138d2c163f287e908ed280e2248a028e3f0c6c25f871e960709244fa824096030abc18c890c95ff1bac57b4afd81a200ca53dc7db14f52bee29584ee95f30d44435850e95ef212429b85d095eb1f6c579c84510611b766e88dd308161b72565cc470d72312231fc9b104a606ba0f2c61b1595078e0f181e5138d054e0a9863f13612bc604b8842816f02dc05c847295af104c23d88e915ad2bbe42d8dba95db11a42884aeb8b8216fc23b4ae993720a8c4f349f3821e27cc0884a2186ca28841b149e79372213c4f3834a95cf05841024ae581360d92571c09b135d2b86370857b0b9d2b6e4d8845315b52b7e347895b12a12b76001837b08f52b6e02381ac95b3256c2fa4ad7800611fa39ac73510ad2b562308106838b26cc0e289e1038d2b4e2d68ad1909220c2567c91712092b3601881188cb314dc32c4acb92f22542564c9b102a606c2372c6df0dca06ba563c09b02212b1628c8071021d054e0a989ba95832b04287873d08f52b0e4bc86c512a125c62ab8d148b6716cc4b841ed83da26da560c9af023a024408a445f8886117a55fc9bd03d617da55ec31701920efc51f47318bf21cc255dc61f15730a944dd4ab7835a030c0d74ab58e9a2ace424883295571d84555473b81321cea167c9bd094a0b3a558c5a30ba52abe0c581ac955b16d433185410a5d0d1e4dc8347144a0d22555c86b0b7220ba535c84b06a20e0441c4a69895211fa4c7c9b912b628b2463c0a114d6215a27cc51317d226cc4d88bd503aa13e45f88c048fd71fac4c748918fd622422ccca69118d162e2cc8a690b1516563f58594813f29a404f48a78a26229a2c8c9ad0b2115964d685648b13144c1e6858918c915f64d6857c916726b445944fd8a2613f2554c51309f103061e68513018102fe28980be8a2f144c4d683cd0a2d14161e68513135a14122acc3cd0a2626b42ac8d248d870f3428986c28c5b144c1e6862c954f0f34289858918bd15b628983cd0ad9139e28983cd09cd158e28983cd0ac5042e28983cd021522b600588ac91bb1fac46e44a78fd6129a452c7eb1149165e3f585968f4f1fac3d348d58b322352466c59911991636534858c8b2729a46bf8592954b16646d5485b8b3236b22d2c5a50b5211da393c85b107d028639380a113712a8e2d987f1105d01ae0d6806b03652a860c8819508e52a7e06c80db10092a7612489fd04952a6e4dc8477152e1c5c390419f833e06842394a998d1e26dc1358a7913fa0922532c55d184230a235cc6bd0d7211fa4e8c9b104a606340d647fd8e6627423fdc7fb14ca1ff254bc7e10fc611da506c1c1141a072254ac9b9062e18d41aa4a27908a289a549cb770c022dd24f7c9b91a620dcc4f74a91832e2a3e1358248951b1bac33c4a8b879a144c5f4856c950b21142d588309507219441d4a7d8eb229ee420883094f31a3c4db81ed04d6092a539c31119fe338c6754a67896a224c0158a6694e324b4465873314df29ac536c4f111f529ae3a5875108ed265e48b899694c70efc18b835e91571b7c4da400b8a2622ac5358be71382298c0054a6b89fa002a4e0c1d517a516666d2889b1b4d144e4dd8b991736166428989b48b33054c4d843cd879a14e42cc49ad935a27044dc4a699b0621746c04a679c6e157a531c4f9017d29764a189411195296e0c58a3a80a7014c00c803294b3065c0cc88fc923b073448e4a57876e0e6a527c84b074a1aaa4c6c0bb131929364f4894d08f5292e1a8886706d1292602d886b135d28fe1d2839a947b16cc2db8476947700f40194a398c6219e251bc4f50af60d3a4c0c5fb0a662604518ca490ba128be2fe85ff13911f3e3e789090f3528b64dc8727144f15ec3904a1f89ea15ec1aa4051803201440194a1d8dd614dc33645439226150a20dc79508361e4a50dc5390a6e00cc0c589b0868717d41a186a8943301040194a0b896e281e24e849a940b09cc4d749a5934a1e6a501c443138d2676135899c9403376c6e18dc683c32fec0f08bfc93ff2fa433a445788ae27da4fdc4ab099527de25684ec93df34e4275cd4d1ac50ffe4da86a714b21aa2085c4eb02160ffa341cbfb0d06) (ReplayFast.packedGroup 6 0x1aa424b84af172531660a985f498af099c0938b6282bb05744284999908a16b454145598b5a1b621c6c6e1108a16b434e4325864a0e3446741678806266442981670805145e6088b7d01ae145c3d88a230ab1299e38388a514cd313e48c81ae989b18d44dc4c4b90d631163b088329887304406b86c3007227042b6479f8f3e154a61fc9470a5d30ee5d287db069d30e63038bb6986f0f1c27b4b53937a1f6c5a94a23944633da383c707136d1576621855c9863306461241d9937a225441341d783ae07640834c27894a26f42578923151217ba612c5d31486175a1a2c38d06891a7e10d89b68d3b1a7c40a85cf051a1a72611c185136530662fa869d0d51304e0a788ee982330440f68c1294cb30d46208a64982f26f42528321092112564de832b097e123e4de8495091d305609881109793358c5e44c0f95de3722606c75d0ec611da605c9bd07a622064de84bf1101302631a834a8313063c0c44803908a200a3d5c7ab0b2130064dd82a5180101de04c831d00ed115e12a8456980709b45998534980312943154bff8b5621243ac88328097012c2e74bf984aa041a5fbc87711052fd639787bc97e70d9c4f88368966b138c59a4bef988e08646244bed819205fc1298a7897d709b406a853497cb09b40c682530176137c1264be391c62f860a881b0966f12fc3f94b3581aa26722b1c0d7135e2d7c54984e6850b158c06bcb35166e0a1406b89ae972b30ac61e8b9487e712fc1f94b8f81362e3a5efcaa51a050b3e25283d3059e28544374bdd8eaa1d6c23b4bdb88e602641af4495946a12525ecc68b0d1a11da2b1c56302162a4c5b04b558a5a1d644248798955f19a41414315825e0c541e84a69950a2d5240fc9b1007a2aba1bdc37b103e29a25ebc5ab12952f462de884914a620ec06a8ad0979f154c6288c62979b0c642394bcb81c611ea5e4cb291b6d289651e8b2086c30d7c51283608be317c43524bc793de2ca2513ca2713712dfe0a7885281470d24051884e8e4326e42bd87208aa72dfc2a943cd96fe0f322c8cb7f0b2115565bf855491632dfc458451596fe145228bcb7f0a2d14165bf85048ab32dfc2ac47219372256c39045f194c217c2586c5a116192f1632089b497871684424883a94d329a423d4bc1935e02ec0928114977f0c645dec2ab05252eee44a8bb9925a240a5dbc805089611025dac36506c60d4439c87c08f77018c02f8a490f752ece05780ad03652ec64da857b16992ebe1358240971321243518b8910612eb625184ec9757137c4fa4ba9935e2e9e04d853c974b0c7c3ef89b897470e8418b839a97431954245895e973f215429b85ce973b18c45644b9b862e0c7c2a54641937a1f6c3204b99935e01844d14b978b3e1b8436c46b98d7226d24faca9113ea2672343cbfb0d0e2ff25cacc5318421e125bdc8410e9a20e2522cdd71b66221233fcdd11ba623ac5bd467d8cfe291433e4b9390a6054e0a989b4972326dc136820b016208125c7c26d04092e360cc85c493c7023c4f14b8b8d261a5423b4b898b56142a5c3c75714f52e164c585348a431d842904b83937a27e43524b81895e1294413461181360f0c1af460b8c1618442354b7f98e21bc463740bf817e2fa45f84b7d9a42347c18f87df13712dee6e88ad71ba52de62d4894a96e726d4347895b0af6054c37085f4851f0a3c23f447985460ff21d4c4af08f2209a1cfc39b07520e7c4e345b59366060c28845b18b6216d423b4b7183a6073c4e34b6f8ae2159a52fc90314be23ea5b6c9af0786143a5a6c9b512b61bac3498b4c89e713cc59d885096d72f5439489b1180a301c0ea8be70ce92cfe06482530be717cc1224af389922bca59ec31b16362bcc4dc4ad5800227344db4a3b8b7a195441747d79ac635943eb8d4510ed28a64fc835114522c1a4fcc31f0fb626e243fc1a510fd077e15d8b3c83b307640ef863490ff13fc43f4243848627e412448af915e30d46204a3989be0f74247487b9676129443d49ad94a6090246ac31f062e2042466c8410fb620ea42dc76911f90aee2e882bb0b9d1ece00880170a3a0abc1df835e8b33119c56a4593947626c4242803308ee012451c458b935e14741e1873d0f6515862cc85608aff164c2b045658b2623322a9c5530ac913f627e8c08817f02fc605456190b62352289c85b1b79027e04f8d5f1aed0f362c589ad079a144c2b0457d8afa26b42bf8cf4961715f46784aa58afa33ba04fc09f154916366bd858c9603036459f45a381ae168c4d745bd81ae16f44d746f18de226d22ddc0d70b7626ba4afc81908e62014580493b927626d24acc7db15bd24761958b0a8ffb24744d8474b8e961ff227dc59f0dee17f427d488789c22562348c68f137a1a444af45738d1a15cc44349378fb224da5b4c68f136900fe16c803e92df12bc4b74b2f80b62cba2d9c7e90b652b5e20a8ad696cf0f5418c829f0e151fee3fd89b8941b28344d94a5b818a296a4d3c1e901b20cb443e4457875e115a03fc4f5134e01fa040c4f501011ca6453872896cb21142d0883496c726bc047811496bb09b44db4b5b8ed21d9c23b4b5992f217c2014c9af005227e40884a2b935e09cc5154b57922e106a5aac6a30a152d4e4ad85ee96a31a3c2b54b4f937a137c2484b4d8c6217d2298c53108fd2d266bc858c8c8726f44518642968f)))) (q (q (ReplayFast.packedGroup 6 0x15aa60fc2790a5130462de8b86978319d401c40498092011c3c94b8f8b4e2bca5bec1610fe52d762d88dd296a300e461542b38e720aca5a6c0390f092cf618b89dd8c6a1d0a1bdcd591ab627741bd4adf8b2a1fe40154add99da33fa1bdc82106f52b6e68a8c6d1a71299e5778e0d14cd1d0e1b48365055a1d0a567cc630aa52b0e04d8b9095172d2446b8aef14cf37246ec87a714cd29a64de8b8b0c81292609a89c69327026c40347d7855e0a4a1e6c6e1079918b631685908e0f359c2b2858d11ae2bbc4c987068b63104c20a847a8a432bac290442d9a7635343eb842d1ac5096612c81ae817302444f0403f80b602e401f44ef8b6211dc2a084ee8c8f22543328a068c5f18bc3238aae948b07bc60947b1813627ca2c1c8410eae20ea2b9c4770b0615ca282c5050a2e1ec41888ce28f5f22544bc8ade8e6b1ebc3d845798e2e1cd21ffc0c9017616f459089ae857b26d42bc82bd07fd29064f989ae90df26f44ad8b50886b1cac437404b809616b421a493b988e1a7c62444358096168c2188435127626f44d985c5136d24ee02585ad127525660f68b5d048124ee4da804b0b4610d4218893b112a26dc4cd826d0c8207b4120493b809616844d7481d927611fa3f1c7611209012e422804b13621f8c37589b490072e3c4db47e392b2012c4d8842f084222544da87e303da207442984810fb6256c2b547e392b226cc5208431112a012c4d8892d100626d42bd804b136225645d887e310e1200e4d789990cca281a3f1c7e30fc22a5c2428802864b1ccc1924a418fb6152a50ac6bb08ed281e3a78ace8d77121435d492191ae09d449049eb936214dc48b833e93a718ac20184af18b1266606a899e8bef0cac2fb46b58d6a27224c5c32b1679261e06a899a92b310c421789b7137a25640f583350ec2211441889b3166a31924acc9b7137a10bc21881eb066a26ec3b0849518b9248645e8b3091eb16b42d0899b135d224e4358836851b0a342e9404b809626ea3e7c1bd021d190e2cb8a668c471a7c23d44978fa226621c6ccf719da1dc467f8c6b12e234f41c642c19ab2356c4ee8add05810e366a88c6d1ace34e41c6404b8862012c24b862311261f3c42287db0c86125c3e787db1126188c2d18af511ea1d9c3b48b8b1369190e32188f514d215aa321c7db03da14d44da86430d2a2d6c4db86ab1315239e1e189d28f9f188c24b88930f9e1f6c47348f591ea15aa473c1ed112a15aa449c95b136921c63b08b0c8f9f1f3c02589b3086226744db47cf892e1f6c3e74803969a1aea3e7c4970c4626d44ad889501aa26bc2b586430d2a1cac586471d9482175438dc5390359188e0258623086a10c44db85c51365188e24b86230b4621143ed854a8c47012c31189b7086210d42e289b28d6f21c423f469d8d261a5454d462381aa26bc24b87db0ec22c322c3c4b9140d128628287b0892f26f40258435086226dc31189b7085e125c3ab84a1137a21542c3814f125e26ca311c5c51365161e3ef85a3106e21ac1988b33135d161647088e7139115260a981b2894312844db45438b5614b42e744a1885e10c455f4497892e26f40f589b6893b1ef452387c0892f10c424a89b6888f15044a5435b9492016c1ad88368873093c131c263048910b61b98d2e884b370c6e38a44871b35345a48d6315de2ca46e48db71bb2371c4528dd5096a165c38d82b9912600aa148c49d0942271a0dbc7d110ce2d92025c5ad036e26d44ad88550dc2150c5c3857b0d1e10bc210843308621f6c3ab883b092e17d41a8804b05721b64114825308de0e9c612869d071a109438e8803087227245d187ce809706dc3ed88550eae20ec5b989b50dc21a3c2bd895b084210d45458291036e2dcc4da895b0d1e1b842bd8757151621542108435125a012c48b889512090a4614886d904e20d4442a8539142a17642f089af1782026c4db4291835a245c29b841b130e0a442ec43cd8af625b450a81ac85731f6c42a875710760d444ad86e10a862e1c2bd868f125a23dc33589eb079a25644d9842d1242111c234832b161a1d2c31189b7135e13c4135861101361adc39c82b90b0a1ef42c380630a9227cc08885450c2a3092148c29118312a2e42a8421086a23c433281ad009614e420d89870bb21f2c60c43cd91ee19ac3348ac2809706b456d804a81af2df406b8c1107991fae60880d715151c1e38387ea8f632df43d8458981ae30442c448bb96fa22ea13acb7d04e9030606b80c08a0b035c60885048d87035c361462d81ae30443164aa781ae3044553456d81ae30442b644e781ae139a085c0d7021500e66088038915b3044456400b9822002c60f8c32896b1c1c25a402b8e0e00aa636cb7d1a5130766088c1c9837304460d4c6b96fa34aa632cb0d135d285642a85390b9d26663b08998836f26dc0db87df085e10c455f48718e5e24f452387bc90df21c4359c5410f6d06de0db89b686fb26f424e84b710dd06de4de842f084210cc21a8431097e26d4370857b0d66206c19582cf0d22124425783430bea054c42a87fb1276107423f80030a6631844d783c301361cf41b2864d06fa252423d80ff01fa26cc0e681b68d671d844cc46238d66188c34d4491937a21bc50a849098c3167c39885d898bf107460c469d883a1a7262ec8450b5a20c25c9c08f022121460a78850892f) (q (ReplayFast.packedGroup 6 0x2f408981971346042419589bb07a61374234845f135e048405e83c5199a0e7c323837c8b0f137c2c34723913e0a0a2c3c5870b7226ec1e9891b136e336c63245878b7226ec1e9846909ba199419589b50dbe065c064891b0db2117c4db872304e2161c1288ccd077e0e7a66fc925120932ae1948caa99bb09d445e4cdb8fb60cd266cc15f08f5334603083c919a1335e341868708fd335613c8812996f1dac4208838867f2e7c29b8af70aee0cfc33d828f88360a3a61bc9bd0d1e19025c9c1ed0ad52d3e2608c3687df0fbc4de87db136a2a2e4de868f12b632fa52ac9af172632da29dc55b14aa14ea505c19709c611020edc1db08f5230e67587711a0a2f4445a8d511176230c54543ef87de26ec4da8cd5136e332c16f85b907a621043b586ab14f61f7c6578abe87df137c1f7444390d6303408143ef87de0f4c4dd43ef936a282c2348443137616e466b83ef18ca2e1c48d87df169d282e66a8ccb136d110e22183d31375110e4da866519b211a44da86df06561a442dc8cd7077e26ec2218cd5123603240cb872304a2087c5058ccd073d336666a8ccb136d335e0cb844099ab15ec32c45738bd215ca663c19b198d334e4ff89c11809332e4d7806104f2332a668c30b0e9a1f343cd4ccf897a271a666c4bd186d1406229850093ff1ca44ff8bbe991f26bc0df8c8e93c726bc08e89e2999726bc1e487b091c323846e84cc9935e018425f8c0301361ecc40b4cc7832611ca662c3bf0735330e2dc8c4a998322743a54cbf8bde2a242b54b63935e04745b14cbd935e02f44d7827901360f0c5604c8d935e205c6464cbb89e231d2644cb7716ea04c46444cb9913623ea644cb2319122922634caa518d1324e3ec87dd09e21c622d4c5a9192532de098847a8e6b215439a4cb5808a338a00ec01d0036007c4ec4cb39a2e22ea658c78f1205271608589c504e62d7a657c4df0fb626f2656c6f104a615ec2a14cab85b61f5a39ac54309911c8667b85570e69157e42a8720896b12d42af45598dc21562654c4bf0bc6126a653c4af12b6124264ec32b193932963fe89d8994700f431f4a4994922dda650cc350aa5327e39c87370c211ade30486b6993b0f0c56840358b7200d249ec609127a14fc310458d9ac6163264dcb010b893266216858c992f063459f4b7d9616340a572cd650b192b4625f8ae491271684449458f8b7a2ccc568883683df26dc25f81ef16f915a62b4858e992b2b242fa49c5850a16bc4e28b4a992721542968ae098d7042c33a4c699a06307668b8bd0983702544214a8f82fe2a3a3a8cce30ea1301e18d810706c92dee4328b7a97cb354c6b34b8f878622c2459caeb192122c604d89e08f53205c40347518f52155c619402b9baa00aa317c17b171d167644c868b0c5d111e3a8859d088d15f6458857c8a2b14542be45818a2a22ca25ac4b50b0115a625a8568917731ac45d4bd798d634fa5e8cc6b1a7913f627e8c1c817f02fc60e455598d215525dfcc071835266e26189b689e713cc4cd4403880626f234eca610d390af615e89b8976b1d345e84b3794422ed243dc87b137928e651c89bc90e31f6c43849598d1e2562323c92d0c8d23d62de88f495332cdc4db48c783d62f92167c2cf13790fce1f989bc90ff05ec43f41b9837208444634a4583da2a62175c76b05d50ba63b582e884bb1bc412e43db87b629123acc75917ad2ab614b8bbe92cf1d4455644fb89f626ba2a8c1530aa110b621689ee8b23259c2c84c7f807631fa1fec3fd137532464208a828b0b16146e942a990aa2b842968bd885270aa41494c8f8c0a1462646c9b7135e0f0c04d8c8d100e243a646c9af07861f3e4db89af04f2026c3e78b36954f2a9c2c84c8b936e12fc1054c89881e103423d4b5d96ba3742470c8e11ba52a2e5988d6715152e4e4d78b251725321e3b088fa98a331443cf4c5798ae26ba2c4cc351729154e2c485528f231e6453a8790990b21944c844358e6e10d2641c5a70b5611da640c28708ed2c7e25288728d7f219458f458390ce160a35acc4718921afc35a4c7f97ba15e423b46ef90aa244c377403980721d7a4b3cc21154d1bbe37789668daf1d5c43386d698f7138463d4c7d8f4e00aa63dc1eb17d513ae275858c98f313d443e49db8366276c0d84c778de2253a27cc4f918352dae5b58c1a903b26d420e869d068620723fcc9130dde1c9a2cacb7702622dd2015c4a70b2a12d43fc85810056157a5c7c1a9171d078e0f1847a98270d7c5608739095218243de417d82fa304a524cb750266292263ac03b0ffd307e5178c249807307c4d744f383d6300c0b084f295e301ec578476d9ba2374c235841508261db2279c0cd01a22ccc0a784f2956327cc4d747b18f6226ba311c5350de22ac210ccc47189208643114a4582fa2912639c3c315c913a613c810e83e326f41958495122207c42744c71937a07ac270848e93e7026c13c89f28437311c6248acb043608642e14259839e096260bc5131b9115160318544946b093c12644039676305a1fec403146a0ff2146c28d0b9d31b639c836082cf11ec0a8816695af23ac56b4bc197aa26c44d98be903aa2f024b8c97118d931be67f8c3298cf2dc44a74c6590821d5c4184c6384ca092a62ecc670aa930166028c1a98b3116c4dd4bdb8a3a2f6a619cd1518d91a564de895b0d2a) (ReplayFast.packedGroup 6 0x293425788aa809b013c02641138caa044a0f2c7db108200d44d7809b04f226d40b0868f1a3e0812032c2e705ca0b7c4d9838b07060e3c1cb876b0dda122404c884309ea34544d789e1012a09e4043806300ca1cec28689b9136a1a3c4ad87fb1a3e0a342e0882b03ca2f6c2c583650e7212a44108d20851b26cc4d78279119a32446738821125a304a032c099108613d468a88490b5a346c4d98099108613d432c85ad1092278404a806500c626bc2448b69136a1b842a1864d0a720a344328869105217bc3df89b1030626ec22682dd19ce227c0ee47bf88ee1ccc49687bc851b309430c8849051a26c40c1883b0fce26ec22682dd06ce1ce43df865b0f8a1f244998d129a3726e43ed8d1b1369348630487be9a3f266c25f8b529a3b130425d8b709a3726e427a86e112b616a4146881c9a2b122443585b9119a26e439d8b69136a21245e18cef0dc21fbc612854308ee17fc2fe8d150df2177c31087c50f92141c60c4d15936a19a45cb47c78c6a2fca2f7c7cb0f921f143e3809b136a1a3c68984f50aea15ec30489b9095218d41b28ad1069a266c25785ee9a2726d46128c310c2e141a688c7330226327a687c655178534364d7809b16d932fe1468c5e835706ac4d84bcb838e019c5e54ae7936e09ac573483f997e26f2379c6f3107d0a5614a8bbc8c8737547058642992f138c64b4d0b900a25d20b4c9b1122e14dc0b44a8d936213fc48b8a8c99030b146404d0987460e745b84d078efa18243bd82ba88f316c423c847a9a03238c4d9459b88ee2f742cd852d08361cc42e84cfd936609cc3c44b099612036406d8b01100a2432546c63115191e5e52187968eb71d6c2788b7899f709b44e68240886b24b421a42699366065c234826b19b1049e1348127000d336617981c700b2336267cc89519f1019e0e380670a212c462dc886b02052a1e4968b11190d097e54388fe838328240e0425d86e20d32041c25d0106097a638c9bd065631c2449c76b11251fa63f486be99f324b467ac76114bd005e00b80110bc612fc1af45d78d5a175c2e884f510ba0d22679c351078620ca54dc9b51372256c4b6857b176216ac2d38a9a829726bc06a83c3065626dc1368611193a026c287814b19e32e4423d4cef90922602391c7390e6e0d8a091c9af02460ef408a465f8cbe1c8a674c9db159d339e1a8886506c922ae27a88ab0be9339627a8348806301a40188110818702b40618a0c95b32b644da4ce190c227221f4c7db13720a8c1f440b7935e02dc239805b023133563ab8ad2816326cc23d88e301620712525c36d055a292a3dbc0630f6d16fe2e085bf19a1334e55586690cd61952668c61b08ee19543894ccd8fb6206a4fbc18313ed32de0e68cb6944f26e43ed8a2681fb03f407f81ae996f057c0e34b7f96fe26ea578c0b7165e2bc42394c8f9366060c2348312958326bc4db809b04f21a645604c7d9b8636e46e384251bb631f263fc74d11992f864d9846900c23352148c3b30521194e3298a87950e23f2053c6f104a6173a038c0a700e20d925e4c8a713662fa45f88cd295671d5c5594b9f8042006c048863506c92e662bd88450ba52dee43287610e6e1eda58ac0a9011a0d2a575c477147a14ba553c3710122047405a49f7889a1ff2277c72b09dd276e14288a717e230142c4425984b226c248dc9af078a03545cc47fb89ea01ec3fd42c185822f22488c77d0ba102e64d7811d0171161661a8aa689d316146e84095935e025427447a593b626c2390c09d02211b5e671872083c326f432a856a83b72fec5fe89b303c2076a079c0f30166081a34cc9b702be1fca2c9c0ad018607122c3c99b136e15c604d873c897b2e9418b86aa88bf26f43f3873e880321243f386d687df1ef43bb871287d327e41b689e6873f18d44f3437d83da2ebc4db435d86ca0d443db433f87d2241c0d8431383a20164179430d960227345d742dd936218d44838be0852311644fb419b8e9e24642268bba832709b44e68534817b26d405e889b186e0f4c4dd40bd936a0a4405e82cd05be1dac420819b106232dc0c987170f4a2692148c9bd0fb62a2a0cdc0bd05ba0b8c3ef87db136e137c48841938b72066c2dc89af00c216ec57589a30916064a0cdc3c9135d064e04b8818817b02f44de89b50fb62a2a0acc8550a6e1732089c69903b904262b88b9e817b02f408489b50d16044c05e89b5136e1a3c0f689bb09ba1252089c8450b5a25a42958bd90ece2bca084c109199626da084c0bd02121f7c19589b50d161a3442087090d55042605e89bb07a626d426f869081d317a463f40bd9376066c2c389af017619940ac80e9136a1b7c05e8587135e018448b81090b0e0f244d741099346044c084819308bd066e37385ad032e199442283d308d2137c4ba84411232112c3ab833e8327027428d884100c211a458a835d06160c34668871715d6164c24585e282b303a40cd81930bc503a62c389af017602f42c389af00c226ec1f78469073e065c4d1811301d2048409181090802117c156830b02ae0c4c1b484bd052103a64d7806107a611a44d181130242048c08480e90c0a0df4156830b02ae05641b4862b096e12f4501445f935e01842348c8e88031f445bd40e981d2100406180ad03950e7e2c383c9135d0df63e88b7a81d303a405981ca817b161c4d78061078a))) (q (ReplayFast.packedGroup 6 0x2c5a2f7c9010bdd16263f58c210f0a0a144ff8589136a1e7c2a9893b159600140ed493391de26da2f7c9b10bde26d214cc299177902964de88950149248e4de8923135e03546664923937a1f6c42287610069248637b851e9203032405d89af11f31d84588415d897e26da0a6c14d02b923c64dc84a5149909764dc807d04b922ce23d88e3008618fa2c9c5930f1218d2458c9b702c22a62455c9b9095e2ae41a346498c361922001c93b000516d62da820313b90b664d9890710850a7614e87d6831f063c16c8a1890eb266c4bc848e81bb032406e896c82b325b4375857b14a20562001cacb136e000c5f7847a90b705ec384852e90a302f44fa42ef912e0bba415c7571055210e4d981c713ca0722415c66504bd200641084ff10021da412f4821912e1d9c481480189fe00ec48047fb8fde1fc432a84ff10b51fe63f387068fc31d9c3b48a68899b19942668baf136513b62668665136609ac125425784ae13b23e9c86b0e9a2f0a3dfc9b9074a2a521c6ccf71a0622d4490838c811301e404488428f5f015408c47a596e206ca3cdc3cb10011e5e2308467138d11d63e58620828f051c23a4771933611f45cf8cf08c7b11cc40288508a9326ec4dc8319053e152431e89e6830326bc05b8473030218122a4c9bb053e1c92141c2830c9215223adcb770ace2dd20c0c9b3030209e402d880e8e83225439dc92d11f51c760d2817b112a24b4536470792f2029453086a48d3f2ca41b98d628a5f198c29746979362308c4a78907136501c64d784bf013609e439e811100e211ea33cc60b09d1197e2d68869156918464d889470cf117be2cf896c8b97228428585410985170605e89b08a1326e42d688450dc215ec65f881485a324cc16844f790d631fa26bc4d701710c7e2b78c2485a321d428441ab8f2e1e6a07fc7390e6e2fca072c4bf03ba19544de40b9878213da024c9b9009207b44da868f181626da024c8f91372012418f831715a5012633289b31362308c22681511372170431a88f711e223e43358669009219944d989b1184611340a889b90b8223dc47c866b0cd202e432a89bd094a03fc52640b9937218d44918a4d15d2293c0728a6b017101260f08a4d15d2279c42583a5076227640508793009206ac0a985ef136a0b4434f86e10b9621622f7ccc3135d12de25b8cce83c312bc25281e0817302e423d45c18cca26c461189b304a600720a8c9b102a207343d245b3937a2a5c437458b8042006c4fc87db189a28822bbc59f0aee21542fc85370dce17622c3c3d3137513f627e8bfb017e2aa45ea8bd314222ff22c1c99b12f911e623c89ba8af333644d9456d8e122baa2b3c60114a9154e2af855289df13c4277455f8ada276a29dc56d19d10a8615089b08a1b210465645018fa2160a108c211151910d60bd8434898705ec3ad44818fce27e43ed8b9f137111f64bc858687df1a5c32f4313862626ca1caccb713650e3e166850086bf157c4dc42ef8fa615e2174c7d50f5d0b5e4de8827150215aa168c07d154d0a4612d8290856f27dc4d842b38a7626ba0a1c7e11981044e4aa87f8814b2d644de404f803e006c0ed402f805e013c4d9838b072a0e3c1cb876b05a226bc04d8279021e018c03082d708fa02944d7892d112a2eec58788fb0cd619540898d1107dd02964dd89b3009e00bc168839707160b5c24080a50286013c16b82d1135e26cc1cb838b04f2026c087806100c60b941c7876b125a327c5dd8b7b0f7a1dfc1af873d05660ba2052c9af040a09e404d810f00c233e44d8817d00c60b94052892d16f61a642c542b385660adc1774481935e026c104447d97d633e44d842d7805e0e5424a89ba85a300bc1ca82d1005e26cc1ca83970ed6225416b876b009e2254435892d11f62c3c335865517850b5e5d78a5902fe2612168c49513750a36436892b0a1107c64928956828303ec0d6413d8ba61bc438e402f809e26cc1c58395072e1dac09e8485005e0b8416b8ce305ca155c67b81ed1bc226cc4968141125a2c3c43581eb137a19545e141418b8a26f44da889519f223ec3208db31b860a3209ec395071e27340a18abf1366013c4e6813f05b624b41688ce319ee04f40f6838b07060e541c783970ed611f444a8a5f13be26c40a08dc3136624b452f8db30aae07b46f08481000207b40f886690cd613c42dc84f50caa044c2b385b3135112065c68bc5051905064d78065013609e4087806316f6184400b899b0e820ea40a0447d809e24b43b5889511f50b9e44d81ed095e11f40f042e5932626ba146c9b906e634c45f489b31362075427e800b17aa2aa45f88c05185e22bc6118c5b171a271459f85f30b02382c22f8bc1136a1bc445c8d450b12299442485a104ea22f42aa8acf12c233bc5528ceb08d61dc467f8bd1186635444f7870683e326d400081ed03e200040f6809b112a0a34240892d002e0d2447d87e70cd222ca146cc371372187c2b588270fce130c30841f1935e16e44358c7f13720d2430f8481112a07c2102c8b1135d07c62b587f109e224b447d404f93660e541cb82e505ce079417382e5072a013c0f889ba83cb27344ce4065935e09e4686404f85ce0b944e689b307060e3c1cb876b00ca122c0f289bb07ae05240be89b502a605344d8868f04d608146868a95009e13d432c420590d6259c687404f952a) (q (ReplayFast.packedGroup 6 0xbac334866b0caa0ac2175c25f135e034401680cd167626f4402828f8ec21d0212fc5bb1092312a11ec9b513721f6c4ad850882bb26c422d815c845f1d84117423797de170c565415d82ba26c2117ccd30e8105763fe89070c6a01144a7402d82ba0e5c016422990aa193a0dcc61b08ee1ccc42b87770939013644e8733037100b60ae876b14a608fc5d2802d0d2226d2016c9b5109208a40ae8237047e111c4dc838d0fe21fbc026802c845316ec11b823f02ba111c4dc838d079a26bc05d825f0ed620cc3f787f1045e0284152829f1666122c2028655029e2d5411489b0845f11f42dd8237047e057422389b9071a0f344d780bb04be18aa114c7a3187d01ae2ba8c24809b1dac27884330e8100b62dd8237047e05741da844713720e341e689af0176097c016823d0452191c11782a5053e0fb4175806b035a0134176422f846e08fc147844713720e342dd815d079a26bc05d825f047a191c4d8876b08fa20cc1a88ba5045e214c5bf8b33027e26dc2c98bf284bf066c12f447d8dc2111c4dc84af094a26dc23e899b03b112064d78055182911f614785bb079a26bc04d80bb02ba1dac4198351046e08fc22389b9071a2e9411e822f0e7a339c1b0813f1666122c0a686550c6a14b44d980550ba2159c088444782ba1dac11f82370b7621044188cdb136d0ed60ae876b0b760ed422383b502ba1dac11f82370b760e3442486a30e0a13c2223c9b9108220c43ec87dd09e10f7e150847e876b0ed40ae802d0ed608fc11b83df135e033456984470ed62b4c1c6874117421ed43ac44479372336c4db43df90d60ed60ae876b0b762124419438d963e26f2178c91710550a3e0ae876b109216ec1588a7f1065097e1788919051e26d20ddc65515a505762dd825f135e0354559815d137206ec25289bd136a1a3c1588a7f13f20d44257823d046e08bc11481d9136e266c23e809b09021dc40188647136234044a742b18eae294a0ddc25f135e035415889bd01762ed43f787f109e227e42dd8ab310be212432f815d13721d8429183731a8a382c5b0810b114e02fc0058d6f169634c411f823d046e24b43238b470e8226c45ea8b6b120a36cc2268441185e242448988af03760a7c38587251b8626d461081530dc21a3c2ac8a650c3a27241d383cf076a2fa45e08c4910b22ddc2e88bfd186a2e542ba85330aa618b42aa846b161615f41c641bb9362113406680d1047a08dc1148b330c7a053c0d981bb13650ac60ae89b9047e08dc27e89b684bf05744dc823f046e097c4de84a510e5097e12f83df088e1d3c319815d137208dc2dd83170af216bc3648665136626c42778b01121a1ce449682d1093a1f143e489b5112a044c2b78c25145e1cc401b88e5056116be44a825f07be111c2bc863302ba26e418b874f047a08dc2dd85cb0b5e17844d945cb9602243439c892d120a12743be877b136a1b842b785ce8b5f13bc4d944478cd6111a2bcc9b30c6608dc2bc866509e226c40008b0102fa26da2bcc25f07be18cc0ae89b9047a08dc2dd8579160217840be89b68af3172c31983170e9e000448684770e7224b424e8905136a1b842ce8d0685af12bc25282d689df05f44db43df84be16ec0648c4b1556334c3b089f90fe21fbc44a892d120a1d840ae89b90f161dec277849d09161ce448683de84bf097c4da41d783ae15e227ec4a5063613f212fc25f02ba26e411f82370b76044c2d7815d0bde26cc11b823d0bc205f44db45af90921d5c38286a30b5e13c444a8cde8bc3192c0a9893284bf1b8412f815d137208fc11b8919122e24244898a750bc216ba2f7c6af1371178606489b102ba26e411e85bb045219ec4248b010ba2053c38d45af8d1e16ec5598a5310da21844fc87f10fde13c44db8b97112a1bdc0b285071702209c27ec4bf0935097e12f84fd122e26c227ec9b5112a13f40ae89b9046e16ec4d985dd0bc22c0414f868f0b5e1f5a2f0c17d136d17763478ab3109217842ee8b968b5f0cc45c144fd82ba26e427e829f06321f5a27ec15d137208dc4d985ef0d5e16bc5e4823f12ea37845f4825f0bf617e423585ff0bfa34c411e822907be2ccc5a58b5f09fa30bc5498c431856157400588af1ade266c48c8dc312f225dc4b98d45136e30d44858373172a2f543fe8db30aaa15f44da85890d1e2c2c38789f9063620fc48485068e1f22343878e0b03a2230c65a81ae8e1f1c0c4ee46af8cf62c022f7c17d136d097e4d9825f0bde05744dc82370cf62c040be89b68cf70a7c655461193720c5c4a6425f8bde08fc2dd825e8bbb19ac33486550e2a1aac2ee8983162d097e42487570e0a1a8c27889b312ea097a2f7c9b1136e1b9c332815d137208f411b85bb0c96054c2f7868f136917be36c89b30bc223bc5598b01053e32aa292c733021a1c3a15dc61b0e0d0a3e42489b10a6e1b7c57b8659057615bc1f18849136214dc36f8611128e18dc318867b0e120a3a1e6c74d0d5d057611e8237045e16ec1148923079a26bc2928c650b7608fc4918237047a08bc11483cd135e14945c387df02ba123a28dc44b009611021e6c901047a16ec11485ef0a3626d45b9819b0799146e11f89b70a3608dc24a451b936e240411f8845046e16ec66d8b650d561da43b3851b046e08fc66d8b65108a16ec2f088151369146e4da86e117322f6436c85dd0a36) (ReplayFast.packedGroup 6 0x26c40d084e3136a21444da844d1362112c22489190342138c1df842b084222543ab89b304d62d3c05485c5072211d2054c5f10f5e0c5c3fc81d717e6168437585370d9215d439c80a9130211fc479810c90a328743fc889513661ebe4dc8a9b061621420d0c9bd097e31c2029c1a100a5148e4d783c904da2ccc287439183d61c7a197c4df07a61102196c52312450c2e0f681eb0c8226d208fc9af023e1eba0abc2ad0616055c5f9432993e607b41978329065a2a841c889ee93ef2d7409486dc865f0cac18b89b9137a2254197886f136927ce19589bd112a0c5c4dc864113690a161428bbf17d20dfa4f7c0d504e609020e0c1c1136527966108863186a2d32372c6e51929276e27182b483af075c4d949799366018413981be921b26bc5af8a930d85007e1df801f055a18b20ebc37106da075a413c3a510ba2872276c9cd09d9141e2838165104d21ce5a689c10f091d9e4d78279158d1b9e0e881cd07690de64dc831714990dd6471837506f22dc2359c9b304e621ca2d2c17b181a1aca0e1c5a50dce070a293c7eb14c9132e1bf8b4c82ef018429341758a6e21243ca417393720c5c54a894d010e11ea0b8c9b902ea05c40b9817706de1d9c14f847300a2293420782170995042e0858bbf17d231aa456c72916a224345e94853915a214a28ac00b0fd622bc53285148f6b1ed44d94181830226ca3b8c9790ee102a605489b0818321fc06049159a322f4245dcd1917ad22de68c88ba9167345c5eb4675961619d2455cb0b1a09229e552867491272a94682455598a61552431cc53159d02fe05f8c2c8fd702fc617400b817e002a3afc7eb0ebd1e163f587848e531fac6154285850a1ca2349c285114d042e085872885071a4c141455f82fe22ca219c55f08651a5e332869690b7003443142bb857626f2426c55f1941163e580858e83b312fc0ec455b8ab626ba3fcc2df11251e6e45b89b28c7f1f9c31f471589c61c52392c3170e491d564ad88aa853b0b2414e427784ee1e6a379c19d10b517c63fc89bc8b171f9c2c5445d8be226f21d7c3af08b9130e48a884d0de50bbe3aa82ee886b067421a4211834a130a0d4c1a9042109fe130827e938b219c582883a93532ad41a8820493271d3454149858b721a3c30e8985051a33824c2c9c90dc720f4371497d8caa1f4a4b3cbf1046e30120ddc757037524ee1e189f290a722bc429451598ba1452429c8530a291d9648b875711f91a1e3b2868690ff042c45346878a8221fa11bc93b009e1a1c11b49618bc628e214dc319053507664cd81d892b3215429680a692af26d42bd8ad892931e5c50544ef909216b4277467d8cfa26c204ac9af078a02524a3c08908f524ce34d89c912521f022e0c9750b8102564d78061012918f631e89b88c0b0544302463d86da2ba20c4c1890c791c961d28724924726bc0308c0292431f1c23d4475817a26e2191c89b112a11d2045c7db066901e603c808b064607a459c4847908e20ca41bc76b05aa20da486c1d513651c7e26f871e838b26cc5b88183038901a60348acc92172c6c4fc89bc920316f42d6824091df02845134081814602041a448c38fb2331245bc0610e1922d62d68ae0913b26f461b8a8916a5224e2718abc911b28c42ea46b9924a2424482427f84fe1ae2439c9b300c22bb2431c9cd1835215e42e83a1189507060e085108faf1d845dc46bb9142142c45186ba8ca305fc328463f974a1f6c3eb8bf281e303c431f485394ca3172415c4e3195e206a29fc9b302fe14fa401c99b09061a922adc5ff10c6156a3f1caa1175d14260d2817b0a1109961328a348fbf0b5444947dd90d62a8a351c8490d451f6601689ba8f6b14fc3da47d786da26e23dac4bf0f691f1e4db809300e6082a3dac31b13b91eb629f89b2828b0abc0a28bf281c7038c4d8479f9336200a3c5c7ad1775117612a84cf08ba2eb233ac8b5116e288c68140178792026c157801686ff0a1433a434f937201f41bf83ad069d0e7e2d68865156903f64f389b913620e7c48380fd0f150e7e012801f073e26e23c5c9b101460d2447180fb035d1da65f88c048ecf26e408389e68eb32b0c4db4725805e252238dc1eb151d1c560c680d512b226d2153c731054d1c3e3198b608e1724b43f140358e9a00d2383c4c70d351b6e4d783c3174d1b2629b8b568d5f1d5c4d8891701511a4661a859083972dc40e5464f98823152325c5a3056229fc55942a18eae13ba0efccf70aae31ba054c8490a6e27ac15081de80e701cc054836487770eec1b58bf28c5b0c5c3e342ed89e20bb2315c8450bf715ec2ec420d81962ecc1064315877a0c522fbc7db165917be08188450ed2132441a45e1936e12fc40145cb812626da2e1c92d0ec2240a2d7c6db1241164e01689ba85370abc14d4579933612fc413453f82be073442144758bee26f20d9c53f08e9038e02281d1035d032e06580e30365154e38389bc80d71b840354297936a1a3c3a34293852e0a4a291cbe116651426278825e89df20cc53f883088fb00b44dd4447960a1afa219cc2119410fb6407847a85db1cac3a0425f925a321a016c25f01b600b406c8b3b137a0bb433586690caa2ed21dac3bf16790ea642a8113006e20521cbc99b07510bb612f80db005a036459d89bd100a0a3a175cbcb0419097e12f89af01a200b40668b3b137a))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc31b8795083618242ba85d918c2183c08c407b9136097c03189b90b5a1b844dd82a5005a0f5c1ea82f3031e11cc03d833d136e273443e407b93720d1c27a807b0c9911d621e889b04be0f4c4dd443d887a11d44dc8485087a0a3a242c9bb093212fc4db4475851e26f2232c9b9054a12941a4443d887a26ec42485ad0eae029e0bf827100c6029c40789b6814f113401689b90dc2029c031837106da157c23285df0ba1029e1798a1f0546173c05389e913d910f623a843d137511d632389bc852f00b43a688490b5a1b8442c829709ea254c30f80a108ca269437c86f70e0d11964d78cf31346026c4db443d93720e444db442d90b20a5c27a8aba85e71b841798a37095e1aa219fc9b913620d5419f834888572d840858c21185230f44da89af0b1231442ca821a883f07ac5c8408f935e023c08e841e806b212432a803483871f9c0d341a5833a06940e144218fb62542207c1250c550e2e305846b0c2613a219dcc1d14e62452197cc3d13c90c7e4d783c30f610c7615282f885e7213c4f3834b09ea217437085ce857b26c42268150856f24b45bd428d86a221ac4328ae30e7909de47c8521020626bc1a8857083b72c8c0ed426f8dc20c7a134c76b06a20e2c417424783a2016403a42338dc217ea114c4a50921087e495897b0fed085e27089ee83fb183c2ba85cc83c7239c4d741d786aa21745a0414b936e07ac4d7814b04da0f0c3e341c79376050c4dc8391136d069e4248992815f0c745e640ad815e02b40d8419f8496283c1234193898209da0abc6a90bea25ac61240f99a8a10b2075ccb300fe22da05cc923136502a66358b4c8107307448a807f944633fa013c9af0136143a007c7d9001e248c4d94013897603aa007c6f50fb2003c50981e903ce004c4da81ed03d622744dc895f0096206402989bd046626cc234805f168622540df85110dc2117c31a820304022884485883f12aa01fc024851f0dee009a03fc5b90bba14e4424888c809726bc02e8528801f26cc00789b90096226c04587d9124608a42dc85da8097003c4dc89b50fb230dc1e9808b1366248c11485b90bb5003e3ec800f0b72248c4d9400f8fb2003c49189b2801f003c03b8c0b0fb20c7443e84f5136a1b8400985dd1849003e5b387d9033e003c40c847300962d9c0078473090a067c00989b518161a3c4d9846904d6017c44a851102c618ec32a8b20809726c44d9846904d6017c5a180f90499009e14687570d722612007cb67033e004c4da8c0b0d1e0e4400783d7004e1b7c4d9846904d624bc0b0817d1026054c0e38063098e1bcc5d0883f1022254c430886d0d0a199433e402787ae26c40be89b2802726d4013804b0ff20b7c05c84e3062e230c0d0807f13620e445b38895031a020c05486e10be2055c1ce83a310ba0c5c4d883bf002602644d3807908420cec29c8bf306ca2adc0d782ad0976078a0abc15700960e4416f83bf034202e43ec831709c601fc44a85f1004e014c4d8818d136611a4135805f056e16d412641579a1626ca013c04b05be02e4271831711860efc0d0839100fe26c444a89b50be2009c4d3807906762fcc15689b311c609a2013c2df0172138c03f89b1043e06340ab8193004e069c38641938fb22d144d941579a1626ca025c9b505be02e44dc884503421f6c03f89b1112a0634054868f12b6263c2b5804b065d02e627180b902ae26744d9416b936a26e42bd895b0a6614b440e415789c601fc4d882df01b6036468589b28173068444a81e703d202e406d895f061626e205cc0b9135e07a40f381ed00fe26c464b84e30342063405482df0be61bc40ab895f136611a402f80f91685055e4da89b1031a26e44ad857b0fb621144ab8343083a054c39885a1027903e60d382f281d7085c20789fa817326d40f481e700fe26c464b818d0342138c1df82df01aa17cc37880b90856017423a8afd0c0214e442485a10ba102e64028cfb12be23bc655407f815201fc06e89b28107138c260826f08ca02e203fc3d500fe269c0cf83d71602226c0ab89b909c626cc13580bd0616090203fc157137221141eb84e305be0f54580807f198a147424284f50342055c4da869d137226d41e9889b0c8101fe27a807f0342055c4dc84e307aa0f5c58087db07a6226c42e808303da284c0f489b5033e256c20e82bd01d613d437880f90cda0d0c29840eb90de0912041c08304d626ca041c3d507ae2c040ab84e3010610f41204083937202f44d9407f87aa0f5c58083d31136055c4dc84e3077e0b7c4d786db085609b44e688050a3a269c1cd80eb010e26d461b8193048e04ec0b5808300fd055e4da87f907220c5c5b381a109c60efc16f86eb0a46226c1eb8b01073621741d18537084220140cf8053085616844138af709ea18044d9846904d6017c5a7840102ae14440df81d713ba11ec4f881fd0169148e05480dd136511d604d826d00ba046a215c3bf135e026c02e896488430c5c1df809903d2269c27a866d0b9e26bc291882d0ee2117206ec2df08d2282a054c4e3089a28cc22489b10152035406d80c901b226bc424842116ce0c5c4af819f136a037450e84f5136611a4135892f169e075c1f883f506951086054844d136226e406e89b4815302a449189b28153138c16f80a91096210433b8cc4845317044ce410d8e1208a423b40a9889a) (q (ReplayFast.packedGroup 6 0x16b4370880f00f616b40e18387074a0e043a6816310ba1b8439c80ff0c5a0cdc19c806501ce175c2a080350a722e74557407b8e5a232c214845113aa1bdc2ef85e7178612742e889390d361df4393406f80de26da03ac9bb00c609c42d68ab506a2011c42e83cd135e26dc04d802d021d01be16789ba808f26ec05189b900c601ec14085390a6e011c0378075120e0d544de86e101da0a3a051c9bb1372018c03d82810a7214dc023806f00ea241c257817f109216b4370844d06aa287c2fa815313a2050409e4075895e26f40bf8271039224b40b1883f0caa1fbc3f8889f197626ec2268ac9155d01be42485ad0dc201bc03a88e3129a26ea03ac06304e205fc49681c90dc216b4424806f008e26f403d8281136e203c0b080a300f614dc37085ad109201bc138817f00c626dc4078047137a1d34314846108ce07240b18539050226ec226894d129e2b2423d80e700ea309413784f50c360d1c0508aaf19a1028e3ab889508be26ec587894d0caa03940dd847b107600bc07383510bce009c4d78cbd073222a41378001197501d64dc80fb01ea0d52023c6e10b5a011c0e680a31375011e4dc8047094a26ea023c07b0a7205fc29b806304e226ec4a7894d0eae1b842d6884900de26dc407847b01ce011c27a80fb1849011e059806304e205fc02380a7125a02b44dd894d0dc216b4424806f136e203c23d807b0a7214dc4a78757161e07240b18289050226e41aa834705e6028406380a108b2246422a83e5033606ac24887cd02da01d409d8106818f031c2b78cbb00763344410871307ee244c22884270b0625bc262897e818f26e41a3829f04e2018c0e489b702c212fc42485ad15920cfc42c83a701c2177c3588035184a00bc063890f092503d612c825b020d039e03185df135e33cc098876681c31514646854d0cbe1bf437d40b382fe24b405689bb0dc216b403d85390a6e253c3ab8b0f05120a04059806304e205fc023892d015a26ec4a686e10b5a212403789b7101e11ec3ab8b0f0392058c03d8537051214e414089b9068e0bcc05080e10aea15bc65d803b19a21ccc53889df119e1144564833f068a10a42c18747110225fc1d381f708e21b02070c0a1129e1b84372891903561f143e68c3101ea01d2059c4f501f60d0c2fa8c250aa2177c14b8644815b26ec4dc8391136d01be4dc837100de0d32053c17f0b5a09c437080630c5206fc05189ba8103339c55a406f89ea09c4031825d00de021c61285df0101028e4dc890703a22124138806306aa287c25288f1129a309447185df164a01bc040c9af02221d34679404780f60a2404086e11372241c05184af141214e42d689bb08b60d5450f85f502a619c40d68047014e238c0028c30814f023403784af136e07641128208814726e442782a5137502163038440810301ec140827100c602cc0bf862903920204059807b125a22540614081937a24b40bf8539137216b437089bb08b60a942528465129a213c05184f506de14dc05680fd014e030c44d803b180212240ad8081010a106420b8ad7057e3092061c773196102ce06189bd0306114c03d853913721b84059866f159210b4070856f0d4220fc3f784f081c302cc03d866f0a72114c0c186e1137209c40318a0d015a26ec15285ad192a12bc4a680a301fa11ec4248773184a177c4d78cf302621d9c4db40b3937226ec15280c3137a09c403181830c5211842338a0d02c6114c03d853905021b8407084f50eaa0d1c41f80b30caa2e743a340e1937226ec152846108ce114c0c1853901ce12bc427853701c206ba073c9bd107e1b943f886490ca903861278bf8818726e44dd8391136d01ee36886e10186038442480e700f626e409285750d4206144838355137506164de892d107e08540bf827100c618a449689bd08c2119c3a681850f321e54050891901660d1a10ac8950ffd0616304879d138503b627a84af184e03b42fa414189ea09c4031841a81871b8407089b90186241c1aa89ba8187039c4de8755018620fc3f787f109e1030e07389bd051e039c4de827100c605fc3148c590eaa20fc03d846708c202cc4dc8349054a26ea059c9bd0fe2018c0e489b913760d5401684ad020e093c0a0889b0c3615044d78119025a18d406180b30809050603181c902c626f414189b70caa203c10a85410c6a001c09689ae81cf0d5c21e87570dc20384424807b137209c40318141030a199449689bb094a0d541a480a10f221e4c47689b7101e18d407385750ade13c4192860881cf21242d682710c9a176400e80e70bbe047a23ac02f198905063ab89b9125a1ffc38c89bb112a126425f89b6808f011c0a0443d8dc226ec070846486af26e41ab843d094a26ea092c8490b5a09c4031864d0bb2177c4d781250176046221ec6e101c221244dc85ad04e2018c1a68349120e02845068163125a1d343cc879d0f4626dc55a883b09ba29741fe441b8516177c60c800511c6021c2c9811887fb07ac1f943578dc226ec0708464867b060c38642f386aa0d5c3ab84ef09c211f41cd802f136d01ee368807a81db0b0c32a40e1909216b4138806309ea19342ec80e101da177c08c429789ca1512053c9b913760a9423284f510b2054c1fe8889016618d203dc43d1136097c21e847500f626f44dd802d109226e42d682710dc2018c3a680a7052e) (ReplayFast.packedGroup 6 0x26e4698837317ed02ce0ff8201038102a625c849a80f726c45e98683015101c632a883080cb16b4032406f935e09cc016811880cb26dc059806f105602cc2bd80650dc201c44de868f12b601ec2a086d901c20b0c2fa407b816626f46668063135e03540ec407180de02cc0328063125a1d3c0f5807101ce01ec5238931136205a405e85771279039e37081eb10aa2b844dd871f092a1f6c0b5407b927626ba038c8550af61b8447c8c4518ca01c41a88ab10e6901be05980650e9e26ec10f806f09c2215447c8c45042a26bc1a8802d00f62ea2037c74f125a02cc0f5825904e224c4059892d0e9e07ac12c89bb0512039c059892d0e9e1b8403281eb04b22154037806305de062c0748a47021e25142ce893c81d31cdc3a780a301d10a2625f832b06461254481868f12b6108448483a90295087e4de889501461c742d940e98dc20bbc154847d10aa20542d486ef0af617a40748c5f013a258c4b285ed06a2186430b821f126509c6059892d0e9e07ac12c89bb1362191c24a40e7816624b43a781eb04b2039c49882f11361039e059892d0e9e07ac12c89bb06461254481868f12b60ba421089090752039a12ccc651926022a10ac7570429001e1098006816716b412c89bd0d1e019437080630e9e1b64143866904e200d44de89af01aa09cc32a80b2850726f42ff85fd0a0d0a0629c894e84e301c40dd42598b5a26dc12c425f8072279212cc9bb04b226e40f5871e84b3096427082590e9e018c559870106a208fc1194259937226ec25281eb0e9e018c1f9871d014600b40dd803503b326bc1e1823283a725e44a3418b93761294190818b125a1d3c0f589b1168e245c48141a38f1e074a0c5c9bb094a0c843a7892d0e6e018c0f5847d02fe09ac4438875168e0764465818b1206234c0b189191a0e07244078991093a07440d18351158a11e211bc92d08d21f02119c9af04f2275207ecc3501f9062e39b892d11a60c9c0c542158b5a01c457941d984d611f412640c78ec224b41478719110101d65a880c680e31a2c334855880cb0194023868f137a26dc366868d0d1607b403a807109ba12544dd40759372011c34789bd00ca26dc0f6871f137501c6031881b0886211460684c9135e20cc140809b00ea17aa032c047136e1a3c4de81d9097e1b34365868d0d1607b413886e100c626ec032832b0e5624b403888fa80cb26ec02389b70d1e26f425f86cd0d961a3434581ed0dc2018c5ad898b125a019412f4071913600ec44082810a8226e44d7831f01361a641e180710d59039e4db89af11623322032c719112e00ec44082810a8226e431589af0bde211413b869906a20194073847a83b3011c4db86cd0d961a34345868f03da09c4031872b125a23ec01d88970a8205040ec831f055107664dd889b110226e20e9c9b90f1a0e841528ce50b9d02564d78817012a11ca0e1c9bd0576151c16286c4835b24b463a41ab986622ea0c2c5ad038505b6496803b1209056e424815a81d303a42f48b6e82b71d5c4e241418eae13ba09ec5670e4104ee46983271195031e61a8c3d018e1552092cb7d067504465e7823713c9026661a8099136d03b667580ec821f15042b940fd96a20cba07dcb51007101c6240807081eb0f6433d40ed9156020a04ccc2113120262070c9bd152e2a2a023c761008d031e6108b4c8133279411b8bce808f011c4d880990c8e26f2059c9af015a27544db40ad86a20f0c58340998132011c4d880ad09be08e44dd866519f226e44968719110226da056c047136202644dc80b3013226e405689b6816726ec25289b719f20ff2056c3911375029e16a83a111bd02662d688450132179c4db810310761f6c0d089ba813309c402389b1135e018c4dd802d023214dc03a407b850201d2023c757008e16b442280990bbe179c40a89b7119a01ec4de40a3925a2c3a04cc9bb014e011c42285ad135e33cc031806f0af6028c2a2854d0dfa1b84056846f013102b62d688cd034226da053c0470b5a2114037857b014615142a686fd135e33cc3708063106611bc04c40a38dc214b40924099936e1bec55883cf173101ee42285ad110e20ca03ac8450b5a1b8420788b480df0a2c144823280cb26bc1388091148217ac5928b98808f26e4023890b062e1d5c56940478eae011c4dc806f07460e7403281cf03a601d403d85ad038501ee4de84b7136e31c44dd40759372011c03783a50dc216b442e83a3070e0e741c1838100ca241c50481cf03a6018c051806300ea241c50481cd03a216b437080630bbe179c5e1826f0ba226dc3f782810a7218b468e847700660d942458093013201ec47140a3937a12dc1b283690146177c2e889b70b9614e404c88e300660aac23983db1375028e1c0838704e227544db407b855611ca03ac27113aa26da037c75700dd01ae307806a80df011c42e89b70b5a20cc2f3835104e2018c4ea802d13750196023885d137216b4370806502fe1d5c4968b0f137601d41c08383074a0e141c3806f04e2018c44a88fb050e195441d85e713aa26da037c9bd094a26dc4de827100c6275424884950bbe0f64487806f0ba101d62d68ab30bce0d444dd89b704e2018c01689d480df14e4019406584e2018c0c186290862011c4dc807500de26dc4dd844d112a0e1c1d2838100c609c419e874d030624b4506816310ba))) (q (ReplayFast.packedGroup 6 0x1a43028aad15e101c6424854a80d705a4347823d00ca01c400c89bb011226dc01681690fde1fc41c8868f001e2254278861d00d5022600c89bb136e003c49681690fde1d841084071803201c403289b702d21a3c0448761012102264dd802d0ec226bc056823304d6009c1c8800f1362113404481bd15a6065c496809b04d60c5c44a86a503ba1e7c1458207044a032c31a4089937611340cb8441005e3352038c0191376138c4db839102d21a3c007802d112a187403887f10fde13c4035407189c63352023c7f1181a011a034c76b137626c40be89af013609ac4248ab519e62be4172863517e604fc239885b011213d403482a302aa274a035c92d0ec2225403289a9109206ec32f81130d7201ac03886890b3a22342998116808f16b434787f10fde19544ae80470cc62bea04bc09702ed084610888950dc21fc4414865509e218842ce8d07120905a64db89bd0032137c55f87610b5a262a095c9b9016e0a7c4f3835306b22782048c5ad0cb214bc2b7816880d326c423d88e300d101be4d8802d135e01bc1398cf301222f8c23d4091935e02440958114845f0c5c0178a3e843f09ec26b40f98d1e1d5c27880f90d72141a10ac84b074a0f32105cce319ee155c63441df820e0c520ddc06516f106ce43581b282db33ac0ef41698cca245c0b640a3979e1b0c2ca8035818e086a00cc2f1006a26f40b489b7014626e418d84bf00b209ac4d8853f003226ec4d8825313720c6c252863d13d9006637089b7014609ac4d8853f0fb2248c0bf8035137a07ac0b489b9063612fc02c89bb18e2123c38184d5099e08ac3da81bb129e14e400c864d18f221ea0e6c861107a20ca03fcd4500fd06ee0e881ba82d326ec0b48035137a26dc25f8c7111f101ce0498073041106ee1ba874283630d441df810282d3028c4db87d91245055e1df82cb174501fe313807f1aa103966a288c1117a35441b98d2f01d901fe459807f117501a6034894e818f2ddc30a8b74814700d44db81b1037606c44db803501ca26bc05d89b7013606c4332892d006a26f40f5826b097e26ec6388761190e2a1c06380a3112e26e40818351100e055a072c665137a07ac25f8169137613843b08a87018e028c07289b8837719944de81eb097e26ec63888f9018e26e20d8c9b7006a26f425f89bb18e21d840328701137a12fc0f58c71123a123c1158761014600b44d8817f125a09ac4d7809b051606c42d6876115e619ac4a541b193722204063889b0d2e277c034891e834b00bc46f4169937a247424789ba82af12fc47c8103135e0d4404d81ef0d322ac410585e300aa01cc13b847a829f26bc04d83c30f5104e66238c4901d21af435b41178c122fd423f406f935e0154098806e81cf2ddc5ba85950c2a0dea072c57b108a0694579409d99ee2df4073405981260dc451040438b92091c23d4035813a00d43b080a2806b22544db868f00b200d44ad8578806b010c0dd822f006a1b84347817f029e26dc2cf826b062e0b4444a8059133615e425d84bf098225544a989bb0e9e249c1418c1f04de13d4538816310860b646848354813b33e44d84059808606ec117803502fe053c4db859f04d61eb403286e7076a210c02c81630362027404d855b01ca044c3a78895124e167c168892d022e27240b288d114e22394398826e808722543a489b7037609ac01a868f02fe22540a7822f02ae05a40328043042a0772021c7ad045e0c5c1df83b500b20c4c02181b108da118c17d8305013a026c1238bf30c0204e408382b304b6313c3c54169874a0c5c37381d1039a0e5c12e8168837700d44db87d9124506c653186e7060a18a20a7c035136e26e4438814e82af00d44db8871029f1f64491403599f226c40bf803481cb21ac27d403593761d8401a86e1125a2254032868f17762c3c0ab80e505a2167c4938913050609bc17687330f7a1dec48840e5936e1a3c44a892d161e1c7403286e1006a087c5dd89af013606ec1e1831704f2053c07281b083731ef446988cb064e341a0d8c9af04fe2e7c39e877b0efa11ec2548d070c1216ec0fe89e0829f26bc4d8819b03a200c45b68481036216ec06780d3029e09bc239800105d9055e38e892d161e2eec01a86e1112a16b414482d102ae254c49f82710ade06e20abc28905a216b438e892d161e2eec44a80350dc20194347892712260a3c4a082970e5e1ccc537856f02ad0a5e3de877b0efa341c2e88a2f11ca234a147c68f12a206e401b826e851326dc135821f097e1c744968b0f177600d43708065135e026c13f89af013616b40dd877b0efa341c1e18c9d0ba212a42408634843f1d8444a868f1372256c210897312ee15ec01a86e1177616b410f8271924e244c60f421f936e26e410f891d0d1e22544ad85790296333201ac76113762eec48c871d125a2c3c14789b1136e0194347815104e20a241d2831713d200d425786110abd00d63478895062e24640a88579006a32f2147c761137209c6666827113610a2e391835c851326e44968895051e1d8428482150b8619a466980e5135e026c13f87770ef616fc418427f8c421ef41a88c6c84e326dc443821e84b318544464215912a0a3c28486690ca907fe6768cff12e1062e2ab84a082d3007c23d410f8d1e16ba07cc8610dc503a6624827f188d039e2ab8c1c81c32ca436b80f8817b) (q (ReplayFast.packedGroup 6 0xb60c889bd112a26e418b83a5016e032415d89b1032226f44db8077005e33e4271806906fa094415e822f14ae0f044968a070cce19840f0802d14062522162c6610ff50afe63587d316c1098e4dc831713d109461288262857b079c5d742bb9362065c0c88cf913790a265c5863a84ef26f43f388950aa5097645e825c847f16342b2823e849b338c6a280cb19d60a24075807f03a6093211ec1bb047906560c784b483231d840c884e10e0209da0c8c0b7032226c4129871b136d06463b080b7136e07ac5d582bb04ee064427081948057303c6ec87a7117e2cac5988db7044a371c0154195925a21ac52f810311320af20c8c0b7136e07ac5d5826b160606544dd8cf9097e07ac13581910bc6123a062c0c505c62d1215ec89714790aee05b82bb136e07ac5d5889b125a33d215dc9bb016e26e44db81eb175612fc67c849884e309c414242b99bc21e9a159c7610e750aa66ec8596853730d429389670c9d0a5e2d08ab2852316dc1fd41db969a076c439428f8cc228f440841f389fe15042b64191832207cc581428b922e1d5c329427784ee02dc14584df09c21d844d780bb142e0a3c081898d136224b452f8899052216ac2644291851613843b089af0176285c583828f936e12fc4d781ef06a2219417285e315810a2e05b89af017609cc14586cf136d0a2e05b89af131a26c40cb8199125a1d8448b88fe8513155c4594277816e26bc13980bb04ee065c26f86cf136d09fe47b88f3119509ee01f8c3884ef26ec4dc80b7135e26344d88cf9136e07ac4968881113633d2106cdb304190976598825c816f003c24b800f016e219c2dc8ab3001e09dc4d8827b110e26da05bc9b7199602da13dc9bd0d1e117a13bc64704ed096e2258406849b159412642478376091a11ec23d096908361068a010f4e00cc12d84b484ef26e44de831b05e226f44db89bb137212941e984df092109c64e0876884cb00cc25a420783a63534598820704c909be08589c1018109a645e8c1d16622684132c8d71692299a12ec9a10499096e25382599b86236a12bccf70aae22e2126c8d7169206ec6078247896a376411e423f91ae303c0dd8dd90ad208f63d3818e813f358c04f422b97e22efa114c8851bad089628988d8843f144c6e5421195de2362106caef1b95081e6a98d6883a7354446041bd9aa235a2005c00b115d06ee70588dc8327382c452418f9c160ae20bbce0d11b905c670688a48067383415c400d80220034663892d0f7600ca0b6c0cd03a505ae58c89b282d3141c4de410f93c6043a0adc9cb04fd0556510828a829f16840ad407380e626da0a3ca4302d504fe2af89b0826f130410f41358022053a04cc0991369009620f89b6803f009400f4133833a1692095c0cd10b501a6268806880a70b8c029411d823a1d7a092c2c905350486092809c823b0a14394410f96c6023c1a887b6800f04dc00340c18182301207cc275117d03c622d831c8197338c0b640c782c226fa05bc00f00ca0ada04ac2db05c20252040c6790c1a0e2a023c9bd064208a200cc53304b1003e078800f13721a3c0238019113a161a016c4bb02e1003e078864701e203e400c80470d1e227400789b7005a26ec03b89b104a616b40cb8a33057a0074402881f10d608541f388d5149900b60788019008e16b400789b700ee26ec4d780bb04d626c4129819714660f541eb8805016e2cbc172881f0c0a09a41f383e8801f26dc01689bb003216b403280f1001e1f4c319874d0fde24b4108406f818e10aa016c9bb005a21244db89af01360064038826b00ca1b84078868f008e226c07c861d0b5a065c271822b0472134411f8423041a248c5cd865f0e9a171c2a589a9010233cc2bc82e513762554402887d09ea174c099810e805b21244db89af01360064038826b0dc203c407c89b10b5a011c44d8197005a28cc1ea8b9b0e9a33cc4f0802705ca20144e6887d049a09943b884f504aa117432685d30a7204d4037873d0c7e12ec68e89c70f2e032a087c9af06a229dc4118af913c2173c2e986890a7204d4259892905ba271c25d828a81f3011c00c83d3137503c60238019137a0f4c4dd40cb82aa051a040c74d109220cc0408af90c6902463dc8a770f7901ae02d818e808f16b4023404990d631fc4dc821511aa27a2023c1690c8e01ac0b489bb003226dc023886b18fe26e410a88d513d20e44048876105a21a3c016819713620af4226855f129a12ac61387f10fde01244d8888b089a01a40cb822f005e0f041db829916e2328c4e64049908e0122048c06b003205a426f804713760b44271886b0e9a204442387dd0fde0126347889d0092225408780f881131f6c586406b803226ec4db800f125a1d84023886b02d21f4c2e387ef00ca0842023c01902d21a3c4db8047137226bc035889d118e26c4323816880e3119c0c94069889212b41d98256808f05a43238169003226ec4db800f00d609ac016811f135e011c392807113f21d8404d8123032e26c415e844d0522019431a892d0516347407889a8808f00644dd89b71056134411c84e300d601dc13589af013600b409181690d1e065c034807113f2011c2458631113e0fbc0b187f309760e5c1f4812b023a04843cb82ea80d300644dd89b70dc208e411584e300d626bc0b4868f005a065c4d882bd089a05f466a89f91352) (ReplayFast.packedGroup 6 0x2d7c04940e79696243206fc7d10d7d03260ff8d38818f353411f407d9b6e01f2062c9af04da035468640bb96c226bc5a589a1037a353469c81ff01ce161205bc5a313fa17dc53b8af4816b16542c240b39bb2031a053c31709c6029a049ca930a2d01f610f8077844a091a034ccf7031501463bc8784809317e4612403d83263754034402d81b2036c20140238fce1afa010c09b0dba0ef429e802702522d7200ec8db18f9006e4a18b88800f26ec0c889bd112a00840c889bd000e00b4129817f0c82304453c40078042001c01689b90eae02dc4db826b04a605fc0c889bd112a24b466587dd003a024c03e8371009216f4125801b13f21fbc2c589e9007e130425d81fb075a0ecc5b880b501de253a00ec021000e26dc0c889b904ee332c43589bd005a1d5c3ee819b125a2254129817f004616f41ff88d5042a1fbc01f801d02a2276431a8a4d055a0a8c31f8c3b095612b41dd83c701be319a011c191137a0084003802d13721d5c4db827719961f740cd892d112a02dc135825302fe29e42f9824b004627e43f7803f003a05444ec8635055a0fa431f80f714420eec25584ad078e0c1c18482010395008e05b89b7005a094c0bf826b049606444de8a79137209dc44a800703ba309c011803d00be2d0c17f82fd060202cc1b04023936e079c0c889bd0042001c01689b90eae332c3ee819b125a2254129817f015e2b5431e803f1949001e016825302fe06444de8895000e1f6c0628640800f01440c889bd000e02ec2de8049135d001e4dc8191004209dc02889b7091a008c05b80770ec209ac016825302fe075462d85f30496032461081e717aa370c003801101e610fc5978633135d03ce0858181036611aa003cdc301922f5405b89b7005a094c0bf826b0496079c61085f3032226f453c89b9004209dc0288371000e024c49688950ec2075462d89cd015e0a7c4f4834f13ce0ecc255839706ca05540b7806316e21b743148431021503161ff8a7880a3008402880bb0c6626ba028cdc30aae06444de802100a202dc4db8277137201dc698802d033633dc6b7826b04a605fc0ea8c5b14f217cc1258c2103ce02fc0648bd5003a05444ec80c516ba18d46148a6510a6317445c827501e6042c21f8b2f0c6626ba079c9b9054634c413b89bd112a11cc05782ab13ce0e5c1b18c3503f230f46238bcf013a03cc21f84370531042e698855719ee014405f80c510a622e413a8a6518ba30a44dc8d6f01e62fa404e808f04bd03de401839707d103ce6f080aa819302dc016817f136e094c2f98191137a29e44dc892d112a00843b08cf9140e10fc33086670caa07840648b2f14b626bc11787ba819302dc4db802d04a605fc135824b03ce26e403b847315aa1524512811e8043008406489b9074a098a010c02d032226f45f688950c820082064c02d032226f45f688950c8100860168191137a066c4968895016e26dc135825302fe2a7459f84db09a6325c5f689b9074a1d3c5dd8a5f003a054409f87bf06f213d425784ab05ae2e0449389130042273415580c90c5a0f9c1db87a481930aac55683890c590086129817f032226f401e881f129e054c5b885f50d4e12c41f08164800f073c003401b803600844dc807d0f7e212435540c78422190a062c70f021502ae6d9805a811f1c3c635405b9a8a0dcc12e40518e1e21fa026c8a1114607cc285402d936e0134016889b136206444de80b7061633e421b89f4809b1d8401680b7032226c444d89b900a226dc66589bd00b6023c21b89f5122e2964385886b0fba199c3308a3b09fe0b9c32a85f315aa013452780c501ee0d1a047ccf91379016e06483a5062e276c23a4051816e26e44d8802d113624b452f843b032210dc4db89f504ee0dcc6a28bd31552308405f800b03d202ac135842f032e34c44de8c5b140e2fa433386610536195462e845d057e0ffc2be8257137636cc11580991b8609d4402809d117a01444d0856500b61f4c09a405b9ade2d2460788db00b609ec12889ae80b7032c69c8d4d165636dc5008dc7032612d40c785971baa374c3b68b5d118a1f2c24e810e805b26ec4d8802d032226f444a87db0d2a24b43a5803f89fe281a016c191137a22544d8802d0fe21fbc27f89170eae24b4482402d805a00fc4db8ccb0eae2124355403f832226f444a89b1125a00fc3f887ef09fe281a01fc02d136206444de8761125a225422e803f051208bc24e403f832226f444a845d136e09ac1ff8761137226bc01f8b63011e01f41b88a6b00b60d54057816103ce1e7a01fc191005a09dc6a289b906e634c45e98aa9016e0ffc4db826b184202fc62d8b610216214c2938c5d04ae09d445e811f136235bc5ae828f032226f41ff8895136e09ac08f89b9135e026c09189b119f224b401f845d133626f4079875904b62e4a01fc63508f6281c01f8191137a225422e89b700e226e403b899b0cce0a440f68b8b018e1fca148c9b9076226f44db883f184e096c3b78409081a26ac276428f841626845f48b49057e15fc04c80cb1a72353459582251b86305c6ec8193096a063c2cb8dd51b8e36dc6d9422f8ec21aac435892d140e1dd4117428990d60a4444a873311920a2451242518ec21aac435892d140e1e0c117c713051d01a62cb818f096900b60c889bd005a02dc06482bb136222544ed837d0c81)))) (q (q (ReplayFast.packedGroup 6 0x25442486571a8a18cc5b08d6f0aae33dc4da8ce316961a4c6f08cf917aa36cc14289b317d21fac0ea808f00162d442c0855d117231745ef8cb3021a26e46988373041622f44d08b311692303c61a80fd01962f1c69c801d0056220c6e88dd310ee23ac47486d7021f1de42c8410d8e9a26cc3a086a30c6626bc3ed8c110286043c3888b8b08ee1bc4161895680371d3400d817514be062c3d08b0681ef025407b89b51366061400740f789c202544da89b3136e03dc0868a91133a1bc42d189bb072204b2086c9b3025626ea07bc9b71366138404a89b5021a26644d780f7072226ea096c9b90af621543ed81470b9d04ae3a7826104d613840a78741122e2e340cc89b10b46036c06c8249167613f437889b90af621543ed895b12b22072015c1e1169235141b9802a821b26cc4db8095136a26ec086874f09c203dc3a08b8d01b6036459d84fc821b26bc63d8135136103de13589b90af621543ed895b02b210744d887310c462a3a07ac9b10352285204ac9b5012a03d41cf800f136503d627089bb092a26da067cc210071025604a89bb136a03d41e984df071a033c4dc40f5812a26c429b89b50dd6212409e81b2819f26c43758537109204f42bd8543021902564dd809507a6137c4d980cf133204c419a89b6819f26ec04a83d309be1d3c1c689b910aa26bc35881a1136d02560148095019e1afc3f4886517fe1f94406880b125a0adc01d81ad1902232a067c9bb01ee370c07a84cf09aa3514014874f012a1c044d78d6f1bc236cc62d855719ee338c5a5869313662fa40bf82710fd6002c2c088b9019e26cc4dd80f7125a0c6c3a780950e0226bc4da857b0c5e26dc25f809b11020f6c44d83d9197224dc59987110de2143423b82c7058617d43fa80ad15a2201c1a0812b10f5033e6988275136e22041ed83d9166604b438883bd049e299436e80ce81ef00a43a78095137218bc6978d6f1bc2316c2ab8cf719c62d2c34989b317d2075413887eb0016160445c8275125a06745ea837f16a2157462e8bdf0416370c07b8c2104bd03de6d98d4503a62cc469789b919c633ac06581d681eb1d3c4dd8187136d02564dd81a1136d015e59982730a6900c66a2837309d500a601489b500620254174800f136500c64da8029006226ec4db84e1092900c60a0800f136500a604a8855136a15ec01489b10dd603dc2a1810c8053025401489b700ae00a427089b5012a26dc4dd832b097e05ec07a888f160200c20bdc4e110aa1f6c4dd898f0062036406d8b3b19562c041ed89b280af2e1c0fc89b2806314d413589b2805326dc04a802900621f4463281f9136500c601489b7012a31ec0bd89ae805326dc4da8095097e07ec3ab89bb03fe25b44c581b1005202544db81fb09c207fc42a83cc805326bc136809b0eb21f1c39e847b004e015c018823b044e00a4036894e83ff07e44d941fb936e1d5c0c389ba83f3168c2d08922830f12fc24783330662262c0c388f483af35146d989bb00fe34e45a48d4d040e08346e88dd311d61054160410d936206a429b8917021902564dc8095136e1c7c4dd40b9936213fc35740a9893e02a204ac9b9012a26c44db80b9097e26c448b831b09c226ec07a888f09fa2c0444d8757099a23f205cc9bb03ae006c0c58181056202e20ebc757122e220444d892d1205053e3a78bba827b15bc369412d9372370c18d8d4518b634c41368ad1166618e41b5824f0dba2c7445c8a6504ea033e62e812c80371d5c00d4095819e26cc4dd8095136e0f6c31989af1246005c5994095937602544d9817f1372138407a89b707b6326a067c9b7019e05bc32589231365033e06789b281a711fc2ba866c819f033c4da80d3027a02540bf8217135e1004067413d93621bac29b891713d604f44d886eb122e0fe44f581a90a9e21242cd413d935e09cc1e280d50eae018428c884903fa075a069c0cf012a066410b8401135d033e4dd81a1136d02564da80cf012a26ca067c00f136502560fc80d3136a07e434789b902821994334866b13621b144dd89b707b6053c4d7809500c209e42d680cf1245034e44a892d0ffd033e33289b11846203c4d783c506421b8406780d3102e2cec000829309e215bc4c1813d1849053e3358669029d07e60a089bb034226da0f9c8790d3d07861b98be483bb0dcc45f41d78d920f7a0e5cb4b16be039c43940839126020a09bc467026d02861de8c06809b1d3c424886b0b4220ec0de804d031501ee050834a80a32f4c5a5807b00a106f63f887d282170ee408541b3925a067648b880080fb027c03e41758eae245c0ba419182fe0b2c02f80db143104b65ef812c8317245c1628764824734e443b8c991a9a048a0c0c5a102a105ee2d0850082df219c14b40a18142075a096c9b91a620dcc13440f39ba2374c2058b5d082204b407941658eae2acc1458b070b4e1f9427f4153855a18fa015cd4d005504d648b8895026a085a091cc0f013e048a0a8c8490e0a1d5c3518996827f1bfc33f4097935e09cc0668096826b1d5c52c4131933e1d5c529412f81a2012a094c0bf001503be18780ee824736dc08fc8db140208f208cc1310231043e0ce817b0b561f0a084c5ab0211042e1ce839a8213169c30d40f78b4e0422063cd451a7201fc06340f3825e271a078c06312c9024e5a5809281df01140784093935e) (q (ReplayFast.packedGroup 6 0x6c13b4027804e21244d886eb0a6e04f400d89bd19f226dc01489af13662cd402680270052006c4de89b70b4616ac084884913621bac29b813d135e1d340d4892d007e05d448b86550f9614940568048809b1c1405c404983fa2ea2015cb61135e013c05a4021935e09b4010402780fa06344db8029135e026c1368b6100ce1d346a288491376006c4de89b317d22cd46b786a3009a0dcc6e1804919e629ec382883310d2009c06680d1100a05f45998503012a33dc2ab8c5b19c62d2c34982710fd6002c2c088b91a6209d445e81d5031a21244de8113112a24b401f8bd506fe2d442ae8c5d041626845a4857f0102235c29d80cb178e305c6ec8193096a063c2cb8dd51b8e36e444180c110ed009e00d80670e9a01f40c689b3136e00a44d78b35009a26f40248849173633cc04d826d0a6a067c4d18ba9004e1bc403180190ee201fc44a892d086200ac1ca863501fe04ea04acb751646165408283ec810302044468533026101fe2ba860f0ba501264dd89b7005226bc03e801b00ce1d340c689b3166a01341b98cf70aae316c6718b4b0d262fa413887eb0016160445c8d6f03aa09b45b08d450b4602540cf824f184229946148c5d17be32cc45e8049014630d461e40498b5626f4084808309a2168c6e189af136601c40c6826d1a8a338c67580cb00fe2d242bf8bc7182e10c43c48db31b6e371c05986dd13ee0122041c9bd028629a2026c9bd009a0424075407d80ce006c4de89b700522d843a6855719ee351462d8ce316961a4c6f08cf9029e1d0444a892d17aa308c6d9828513662fa43f581d506fe002c5a885810aba22e462e8bdf196601341b988bd1b8601f44d7809b04da1d344de80c5078603540f18a9d062e018c378877108ba20b441481b90c421ce468384a90c5901f66b78b31184201d66718cf716961a4c14287eb06fe2d442ae8c5d17be155c00585811172097c67580cb049a01fc6e88dd3169223a44758c0f0ef2047c2c280e11b6d01364de89b9021a1f6c3208a850a1a2912024c3bd040900a600d89bd0c6626dc024804d003626f40338633009203542d084f71a6226e4677855719ee26dc62d8ce316961a4c5f584e31bc233e44d98be917aa13e46d981d50ca20dfc3f58c210de22d444298a6504be00a403a88b919d6032c2358bdf041609d403f8d3903ba15940188211037612d40c787a71bb2370c607404d9362013459a89b28093006c4de87d30fde06f407a89bb00ce006c4de819b16be168427b89b906e634c43e987ef13f226dc319802f10d633bc549874d0aae33dc6a28c5b19c62d2c34989b317d209ac0bf81d504de039c0248a9d18421fac4298a6519d6032c3788255049e22e462e88ab010601fc69c802904ea07746a6803108d615fc03e86f5026e14d449680db01b20e1c49e8805141605f42308b011612041c14f8739143e213c09989c3095e2e2c354407d937a378467c8bd51b66161436b887700f9019e00d89bb136e02ac4d88067019e026c4de89b303f2246c07580dd16ce0502067c84913621bac29b813d0b42056457f89b90c02026c1e480cf16ce09b44d98be100c22ccc08d4067803602ac42489b10dd614dc09e89bd137626dc4d785a115fe033c50e84f500ce1c1405c4067936605644dc8b67134e138c3f180db00cd033e4de89b1098e06740d48895122e24943fd8116815726dc4dd801b019e03dc09680ab026a03ac5b38141865a26ca09ac9b703f226ca086c10d137902ae00d89bd137626dc07b812d16c2026c1e4826d019e35bc4248c5b19c62d2c3498de10eae02ac4db81f9136502ae07580dd170e20c45ea84f91a6226cc5f4853f1b860dfc3f5817f03aa0184515800b16a200642c0855d18ba229c13a81530eb6159c29d80ed015604c6446853908d61db42ba81d118ee174a096c0cf0c6504ae6f081f102d21ba4014846b015503de06780e481d721244de89b90af61f6c4ad8a7d0d3a20fa072c633135d033e4db83bf109226ec62d801b137a26cc0fc826b02fe225454e8757022630843788255049e033c0f880e517d6026c06a806106520e1426d891b023604ac30089b90ba6287c1b7836b02d503964d78dc30fa6006c4d981f9137a2254089875703e226bc09589b906e635140ea8b4b0d262fa41388c2901ce097c67187eb14ca317469880ed1342214c4538ceb115603ac0728a9316be30d40c58bd50b221d4469c80310afe03dc6d9412b937a1f6c5cc8117806e117207bcb4b135e2d7c5498cef005211ac46b89bd1bc2062c0dd8bd5096a16140c7875101ed033e27180ce821b26e4513871714d103de69c87a70062265206ec89502a1034e2d08cef10921d5c00e40a39696028c12f40cf85be267454f897480cf26e418b88051366065c13584691092257c06e8a1d02c205240a684f500ce0fc41fa8c0881831a4436b40958b4616845c2408f8b422814480404981822d4462d89e50a762f4c0ea80ce805724b408b40298aea012200ec5370dd61b24069401b936a025407b88490e9a195c00d800f1365006e04a80f7003a26c400d81c709be26d4375874d0d4618cc4d789b304e6065c48080b8803b025407b8633135e00740c684df0486093c12a874d1092195c4d98273135a24044fc87db19e626e44d9818d136e1784568815f0b3233f431a401d9b86316c07b80290e9a) (ReplayFast.packedGroup 6 0x2d72011c009136100760e78213024d000e00d89bd136a000c0f688950c81000e4de8003004626cc4db8003137a006c00489b117d22d2c00d8029137a000c4db89b300122f541bf89b91a62316c3498c21017e09c45328c5d041601dc1b98d450aae33dc67181290b0222e413a88bd1ade2d242bf8c290c662d840ea89bb1b66097c0658bc71b6e087c5008259032615a40c785971b8610946e38027007a1b5c6e88dd30056161459185b080131d34351892d112a18cc4d788490a6e245c01f83e30fde2b542d180ad05c9000e00d800303da117a001c9bd136a044c00180d513720dcc6a28d310052155c67b8c5b19c62d2c349801d17aa0a143f5800b0b0222e413a88bd136226cc5f4827303aa05fc21c837f048a2d4461082550aba00e462e89e517be33ac06589bb1b6626dc0048003136e026c00d81e903ce36cc4dd89b906e635140148d3118b62d2c349801d17aa0a143f58be906fe26c44d981d516a2157462e820b1342155c67b8ce30016160445c8275117a308401c89e5019634e4018857f1a9a05fc06a8273048a095421c831707861d34424844d00e21bb40858dc30dba24b460780b31b8e36dc04f88770dae013c01489b50b42260409c87ab186a2d32027cb61018a0b942c289cd100a2c8c14f850302ce1102004cde11b86031c6e98dd1082a26c40bf884901aa0c5c4da802f02161b7400484c1010231cc2d080c50c69000e4da8d451a6200a45a589af152600745ea8b5f136226cc0ea8c5b17d214ec0658d391a9a26e41b98c210b0a1b5c43b809f0d260a143f58563115a157462e820b134200c46d98db7043e26ec500855719ee338c0058581117209d445e857f1b86236c6e38193007a12d46e88dd3031e104c4748597000608a461a80d6803b013c4db89bb136603544dc831707861d3404d8849003626d43758537137a07b448b879500a614dc4248917003626d437589bd03da2874343801d0ade1aec4be86370cc201bc31d4053971e031440381fd139a182428184a908f6225431a8b9f010e0e5c03d401d8e9e245c29b89b50f2a1f2c00e404f909226bc4de89b5143a15bc35d89af0d0e245c4de897d0cc21c2a01ec2250079012e09789ae805326dc00d81eb137a00a44da81ed112a1902014c01b005208e4027402996961a4c4d98be904e21fac005804f009634c44dc89b5003607b46718c5b142e08d42c089bd022600a403089b71b86308444a8a6518523174453827500b6006c0278a17136a09dc029405b9ade1d5c1e4845f046607e414b8181039a33bc61a886d13622f5461e81d506fe2794076812a80a726dc027801b0052285c4de89db1366006c027823500c2076411683c50136046c30081e703d2273c42489b9062e26c42698231044626d44dd81f900ba22344e68539055e1ecc4a783bb1a3900a6072801b009e285c4de804b00520ad44d840299a622d2c34989b317d209c43f5800b19c6316c2c089af15262d7c07388ad0aba317445382751372006c4db8c2103aa097c07681dd19d6013c50b89bd046208b40258de1136a212413b85a11302014c1b9801f1b8630d40ed89db0f5636cc5ea875100fa145c13e846b0051013e02d89b51366003c027801b03d626da02dc01b00b607ac4db406f86061a0202dc9b504ee26dc02d89b1136626f4025889500de34c462d8ce316961a4c4d98be904e21fac0058581003626dc6108a6518ba229c13a8a1300b626c40258de1137226d41df88490126018404d80d51236046c0fc860115fd024e6e18d4506e622f45a58bd306fe26c448b89b50dd614dc0d48ce3135e2d7c5498a1d023a36cc2ba856f02222f7467586c91156335c2c28751018e374c1bb82a680df07e40a8405b936a09dc6988c5b19c62d2c34989b317d209c43f5800b0b0226dc6108a6518ba229c13a8c291b6607540bf89bb009626d44de81131bc226e403788491b86016c42483c90136006c0f481e7142626cc0bf80d5139e07e402e830d0cf61ecc0a2820305b1016e6b7875703f203744198bd506fe097c076805b10d20202037cd3118b6338c5a5869313662fa413887eb001616046108a6518ba229c13a8d4513720dcc45e8c291b6607540258de101ce097c67588ab1b86028c61a826104fa03a4037846b0125028e62d89b3003626dc610817f142636cc6e18c3500f9024e3d58751018d01fe2fc813080fb01bc6988ce316961a4c4d98be904e21fac005858114ca317445382751a8a26e41b988bd03aa30a4073825f01da01dc2b28ceb135e012c6f089b5003607e467780d300a62f543d580930ea2048a029c9b3188e086c0fb81d11085012e025801b03d626da025c9bb1372014c4db83c916ce212400d8a1303ce07a44e68b33103201f4025405380a618cc4d7407d8b42017203bcd4506e6268202fc9af0dba315c13380f30229014e02f80528097012c4af405f84ee26d202ec01b1426012c4da809b00ba046c50d86011119014e4dc89bb16ce006c4d98469032e26dc4e68a1301b6014c02f81bf0a22080c1da406f97d226cc4d78a930395019e0ea84ca804f351405e401b8036009c4da804f001e26ca027c185137900a669d8d4501da268464c887710f215fc014404d936e0f0c13680c50eb22482024cb61186a2d2c1bf8c21169a26dc037884c804f009c4da4029813e305c03b4027804e))) (q (q (ReplayFast.packedGroup 6 0x35bc0648c47079603cc03480de804b009459b4031936e26bc04d8b4b0d262f5414287eb0016149c62e806b0aae35141b98cf7136207541bf80fd16fa01fc6d98003112a24b40618ae7004a26bc6e18cf716962f5414289b103aa0dfc07e86930a4e3174698812100ee26dc04d8b61125a000c0bf8d45186a2cdc1b8836d02ba18d402686f10b2a35bc03e4025862e242c51480af14a60b9200ec9bd1092168443587d3111a18843f785df0a822e2c3128282802f01944d989b102fe26dc25f8011063607ac424826b000600740fc801700b226ec027845b00622acc3818a4b0a7e1ed40718045125a010a00ecc5b16961a4c5ea82850a4e31743f5800b000600444d883af136605fc4db84bf063607ac424875704d630d467b806b125a155c4dd8db3009e0f6c06187d70efe007400189b71376013c3eb877f125a030c4d884a5054a36cc2ab8b4b0d262f5414287eb0016149c62d8c5d00d633dc0bf81d5097e0c6c0f588490eae0dcc6a2826b186a2fa41bf80fd16fa01fc01287010b4202240378a9c804b26bc5b0814b00e6026c0128d6f1a62322c59b8dc3183a2c540ae863500ee1bc42ca807c803b068424788811ade1c0426a8dc307b226bc599809b004a194402d8b3718421bc40108635131200245f4801d10c600ac2e68b7d15ba15ec69880aa80871bc402180c30c02174203ecc210b2203246a68b4906e62cac4eb8cf71696158460780dd00d2024c624813f1ba901be378806e806300c418d84e102ae223c5804065936e00443b0892d14be019200bc9b7135e248c00b81ef166501ce4db81eb0ec205fc13587db108a2bd441c8051015a168c3e780b08067370c0194047808e26ea032c9bb009f226c44a89bd03d6220201cc9bd0fc22bd2019cc1711b6027c25a818f1626033a008c011136d00c61ec8331053900460088033137626e44228761006233e40d0862f15e600ec33082b28067169c2d5892d007633d2008c039137a00444dc8065006626cc0fc89b68067013c4db8d451a5e2fa45a58bd506fe035c34987eb136626c40ea807d0016316c62e857d007226f40088a1700ca168c2d089af184203ec4f28675013a021c4dc8cf7017613846b78b490afe05fc02d89bb099e13540108dc311ae028c25a8033017a303c6d9406581ce26ec01c89bd0022138426784d5142e26cc4dc88450ec2013c625898b00ca33cc13989b102fe26dc2f084bf01362b440af828d00e60dd423d848101c1039e01c89bd002213844dc8845189626ba008c9b901ce00e444d89bb136226f44d9817f136e07ac5d783db137a07ac04588450ec2163c00885e481cf26dc4dd89b301ce26bc4d88039137a05fc4dc830b175e0f6c27980d107b21792073c9b90b42039c4228c4a81cf00e44db81a1137500e64dc87db112a00e43eb40b186a21e244db809b090e120c645828d0f8e02c2072cc0f04220392064ccf70191039604f80bd032903864228b99111a1bc4140402989ce00a407e843318b6003c5f340df969207cc60789d71baa024a06ec3731656275c6a28d31004e048443b822900ee2b94607809391b6033c04940c18aae06aa055c1ab15b603740f080c0812702ac04984b481bb0dcc07c40c196622d246078211018202f413240d78d2609c44d940d39bb6064a067cddb0571032e6ed8596818f37640c940c19bb205c205ecdd9057102e66dc8dc6816b33b445540ab9bc22b7a051cde102ed027e6f081ba81273784448408784ea074a03fccb3117901f65a8855c80f704c44d840758a0a01a2037c1a30005013602689ae805b27f4016406b8afa095a033c85304ad0196270810280bb21940d48bff088d016e1278c6280ab2124150405386b6268a028c9ef011e152a027c4e101bd00f60c8830c806b00d43d5403980061e1c1af40318a5625a2014c26f1365008e068806a803b26bc02a811880371bac29b88490279000e4d98003136a0194014801b0e6e24b4432865a8037000c4da800f1365000e00d800303d626da004c9b317d2019a002c051000a076a001c029136a006c0f689bd000608b411a8009003a1d3c4db87370e7e24b401189bd03da138c39f87ed0e9e1d0449684350385008e0f188090f6d007642486d4801326f400d89b503da00244ad87db107d00264dc83731a62316c5a58693184202fc0048de1137a26cc5f4827114ca317415a89b117aa36cc0ea801d136600244de800313760ad400d82310446053c48c87fd112a24b44db874f137208d40f68317070a008c00189b9109235141b980291a62316c5a586930036308405f89b317d209c45328c5d041626844de8009056a2f541bf8c291362075412f80cb1a7200c42ab8cf719c604a42c088b904ea22f46d985651376378411889b50b4226046e18c0f11b606ec25a818f0f4e376403f846a804726bc0ec80c5171e026c031863502e60e5c0aa401d9a8a00a42ab8cf719c62d2c34981290b0222e413a88bd041626842b28d6f0c662d846e180748013006c4db800309c626f44d980230006138c6b78d4513720dcc0148d3118b62d2c349801b136e308405f89b317d209c45328c5d041626845a4822d0dea26bc1188dc31b66303c4dd81d50aae33dc67181290b0222e413a88bd0afe30a426c84d1044608d44de843100121e245ea837f04be032c5e38db71402371c01e8021003a) (ReplayFast.packedGroup 6 0x400484d909a21bd400689ae801326ec01489bd000226dc01a89b9136a002401081090016000c4d986f5135e008c04d84e30e9a00a44de86a3030624b421b8431007e33f43f78ad5015a11740be8012804326d401a89b9000226dc01089ba802702bc3b84009806a26e44da89b3001e002c00086f51b8626dc2718d6f1a6235141b98b4b0d26308405f8be901ae299462d806719ba317426884d903aa26ec0148c3517aa0024024809d00ee2d242bf8017019235345958c170026236c06384b5031e0aa46ea89d71b65005e5b08c21136a2d2c00b40219366002c37a89af09c61d3401489bd109233cc5cd8ab5013609ac26884d90306000c44a892d08620e5467e863519ce03fc4cd84bb11a6232c0b183270382071403183ab0122287c3c087cd0c12175430783d0802b02e446d80d3006212d2009c029137a044c4d7809b0e9a002c0c689b90006114c6e880130b7a00840bc81cf049e017c0d781b502ba28a41f582f48027212455a8869010100364d9826b0a7e002c647863508d2060c001809b0f361acc5f08023079202bc412836704060092000c9b7006a26e44da800b000606344dd89b3001e00045b3838f07ae00f4006886b052d00364d7801f007100063a680351a6235144dc8373136a26cc0078c5b16961a4c61080bf17d2035c532806719ba33dc01489bd1376370c62e81d50006115c005818d186a26dc2298895125a000401489bd022624b444a874d1092003c00182a5001606342d0886b10ae0a5c0de87d3097a0b543f7800d007600541ea8753176e1ce449a82370efe1f243c08905111a320401b827e800326bc5b080a7004601c46b786a30072010c000801506320b4c14a803f176e2f5423080090092027403b8b490afe00bc4dc8d3116961a4c05f80d714ca317404e80771a8a0dcc0338cdd169215fc5ea8cf7186a26dc014800307560bdc10e87ab019235345958c170066009c03a8b230b2a292423d82dd002500be020802f019235345958c170066009c03a865d0432077c10e404196461654524804508f50036001800b05aa1d34229804101b60be43e6800c807706340f2803b061901161b7801280872734021403b82c200ea000c00115aa010e0be80568067236c019403987ae0f5459981e4806b26d401a8029137a22544ad8043007216ac0414043937a002c38a87db107d00ee06d80d9139a062201ac029136a26bc4de895b0fb6022441f87630eba2e2a019c0b901a615a4018c18f019636cc114402d908a21c402889ae805300a40f589b68053002c4da89b3001e00c426f8999032e023c3b0802d00522bd44dc4031806207ac4db4031801626ec0188391136d00c64da89b31376002c26f8197135e21ac2d089b71372211400583d3000612fc0458603106e28b428d4029936626d400782730016065c26f8029133e03441ee82430636000c4db81ef097e026c03880a919520824251810100621114050844e80630c6c00589b3032e137c00189b703de12fc04d8071015202143cb8461014100b626f8197136e171413584bf03de034401489608017002c4da402b908a1f4441a40199a8a0dcc00c400b8056002c01686690cd62c142d681a6805b00ac00585ad00aa26dc015827709c2002c015892d0ec2125c01689b8805f30d44d88bd503aa1642016ccb90e82011a015c00b001e26ca014c1f5019a0902012c2af055a05b4239401f84da012a002cbe916962f4c1bf8005136500764b68937190500662ab807e802333dc56e80c0801700444db800b04ee006400e801f00ba000c1d0832109c2069200fcc7b10ca059200ec92d136e002c13b8019136226cc63d875700aa169c2d5803b0006240c3bf81f919090066424800b002226bc433801902b2287427a816504ee000c1d0832108ca26ea00cc9af001610044db8277136600444d8816f02fe07ac27085c5005a26ea00bc585005600d2005c065002e26f444a884900220dcc6a289b7136609ac61a8c5b16961a4c00189b117aa07540bf82850a4e145462e89bb00160c440fc8019136626dc0058003136226ec0bf8017137a2254008826b0a7e00744cd89f108ba1f6c31989b7074200bc00f83bf032203bc3168a9508f60abc03c808d139a009200cc9af16c2248c1e4806101aa0ac46e1876702a635bc01c80191a622fa429f80950ace00a42c8807b0cea02d466e8c1d1b6601dc5988b4901c900961078472803b21243ab84bd03f226c4001845b00b2007414b8703149627740718045125a010a00ec3a1005e03bc1da400b9362316c5a5869317aa0a142938c5d0fd6002c4d981d50eae005c4de889503e2044c00883731a8a30d44db800319ee01ac49685570fae030c6d9877f17d20dfc07e8b7d00fe00745b08025133611746e187db1a62048403b8565006226bc04d8829078603c431040319ade2d2401980e5165637446e98d4d0e8a23ac08780c8804b26dc3ab8017137a225408981f1000624b406187d70efe00744d7809b16961a4c5ea82850fd6002c2938c5b18ba01ac2ab8d4500220dcc67b89b3136207545f4837f01fa2df403f8db3056626ec0bf884904d630d40ad8063050e203c0418d31024201dc2b2803103ce0094610826b136205fc40789af01362d845f481d517aa000c5a58371120e057431a81c9044209542ca80c50056370c0fb89a30d8e)) (q (ReplayFast.packedGroup 4 0x65c26f800113722404432802b1372000424b8986800726d40018001137226f43ea895b0149000e00089b90fa2000c00589af108a1f7c26f89b3032e26d40db89bb092e0f4c28d8a2d136e329c0f58393133900060008005001226dc00589af136609cc0cb879b08d225e403080970792000c00f8be10ece11cc03681250c6a0512004c6330002000c00289b3001611a40cb82cd09c6055c06d80d9176e26ea002c9b9000226d401489bd001622544d9800f032e21c44db8923016e0022000c001136200a44de8895125a00143f887ef007d001601489bd136a00044d880210006002c0068013014e35bc5a58693184202fc5e9828514ca26cc0078c5b00ce33dc62e8be906fe02645be8019136e30d46e1863316c200144dd8db3166201c43b0889506e6351422e8b0712ee25cc42f8b27002e006c00884d100ee2d246078015005226f444a89b5000226c45d8801c802b34c40648d4d165600544eb802701663744470840b19121ad403a401b8006002c0068013014e1d8401489bd112a26d40568001136226cc00789b70c66026c496826b032e212400d82b1135a014c56a803e804325542614013800226d44d78029137a004c3f887ef01e9004e3e989ae801b000401489bd137226c44228a9a80131f6c185802c800300d44dc800b136e) (ReplayFast.packedGroup 1 0x4da8001000e26ca000c003136a09dc0004003801626ec0018391136d000e000800304ee26d2001c9b703d6000c4d982730016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008900800a000004040002000000000000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008900800a000004040002000000000000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008900800a000004040002000000000000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 157, 174, 182, 205, 207, 219, 228, 231, 235, 250] 0x40008900800a000004040002000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
