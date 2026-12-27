import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe95cb252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11c63126e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x140850)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6a054)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf8dea25a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x12be50278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2bc4f88f)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x110619268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdf5b724c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13a8c4)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10a60d418)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13ee76282)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc9d8c240)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x133e6027c)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11562326a)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xed5d3254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb5d64234)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x139842)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd55a3246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13be70280)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfbdf03de)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc658523e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12fe5827a)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee35c5b897)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x1358ba)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12781e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x20238460881)) (.fork (leaf 0x1422744681d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11d88a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13b8c6)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x15229c52889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10d613424)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b124a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x101dfc260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcdd94242)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac668cb)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11862926c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xe6dc6250)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x14d693524)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xeb5cf252)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11a804)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c629c51883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x123816)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13a66d4d8)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfadee25c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc4581300)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12de54278)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba3544e895)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11161b268)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe05b924c)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x145e84506)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10c611266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12589a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x13625449883) (leaf 0x140e7a284)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xcbd9031e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x134e6227c)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394668c5)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x116e2626c)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x14c691520)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1ba2744d895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xeedd63aa)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb7d68236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12263d272)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x124818)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13d673282)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12f82e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc7d8830e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13e84c)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x148e8a512)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x87)) (.fork (leaf 0x13a2544681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d8aa)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x129e4c276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x10e615428)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdd5b324a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x102dfe3fa)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x122814)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6b8d3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe7dc8250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea5cd252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1388c0)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x14227c1081f)) (.fork (leaf 0x1c629451883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1318b2)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd259d338)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x139e6c280)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x79072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc357f2fc)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12ce52278)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5788f)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110e1a268)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdfdb824c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x145683504)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1422744a88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ae0e41a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x142854)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcad8e240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x13466127c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13683c)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14be9028a)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a26c4a88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee5d5254)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb6d66234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12163b272)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x108e0a264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x14224447889) (leaf 0x141852)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x12620c09803)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf225c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc758723e)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x19226444809) (leaf 0x130e5a27a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x17e2ec4f89b)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe25bd24e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x85)) (.fork (leaf 0x17a2844e81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf5de4258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbfd782ee)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x128e4a276)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdcdb224a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14267d4f8)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1025fd3f8)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xced96242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13766727e)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63ac6d8cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13783e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xe75c7250)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x1468dc)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12a8a4)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb4d62234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x620bc1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x11f80e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13d8ca)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17e2dc4f897)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x111e1c268)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685508)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023e470881)) (.fork (leaf 0x17a2844e88d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x126e46274)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xf61cc2d853)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ce12422)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdbdb024a)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x14167b4f4)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x130830)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x121892)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13f84e)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c678c7)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x11762744c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce92522)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x110a1f)) (.fork (leaf 0x17a2744d88d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb8d6a236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12363f272)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x109e0c416)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13de744e6)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x120810)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13365f27c)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1622bc568ab)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe35bf37c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x14968b514)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x5602c)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf7de825a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11e80c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x13c848)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1348b8)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12681c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x144681286)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1035ff3fc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x13866927e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x129822)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb255d2b8)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x138840)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1422741081d)) (.fork (leaf 0x14e29451883) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x131832)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x1408d0)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x72064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xf95eb25a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xc357f23c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12c651278)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c4f88f)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x110619430)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14a864))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d452825) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10615f) (leaf 0x10ae0e264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13f677282)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xca58d240)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e604be)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x115623444)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1458da)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1422744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeddd4254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb6565234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x1398c2)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x13be704de)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x3603c0600b11582a048030)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13065927a)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x14227c4e89b)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12789e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xbf57723a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x128649276)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1025fd260)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xce595242)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x136e664ca)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x14685c)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12a824)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb4561234)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x123896)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e280)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfb5ef25c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4d82302)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13d84a)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3545a895)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11161b434)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe05b9370)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x146685286)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744a81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x126645274)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2bc53827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdb5af24a)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14167b284)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1005f93f0)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121812)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x134e624c2)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3946a8c5)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11762726c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x10f1fb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x12b826)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb8569236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x122e3e272)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x109e0c264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x124898)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13de74282)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12f8ae)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc8589310)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x13623445883) (leaf 0x132e5e27c)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17e2dc578a7)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x4f01e)) (.fork (leaf 0x17a2744a81d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf75e725a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc157b2f4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x12a64d276)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134838)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x143856)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff260)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x122894)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe7dc838e)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x15069928c)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xeadce252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb355f2bc)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x15a29416825)) (.fork (leaf 0x15629c51883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12e8ac)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xc3d802fe)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12d653278)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2d44e895)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a432)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xdfdb836e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17a2844e895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbc5712e0)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643484)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x133836)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1428d4)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xcb58f240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x1346614c0)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba354668c5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1368bc)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x128820)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14c69128a)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17a2744d895) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee5d53a8)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11b806)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd65a5348)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1418d2)) (leaf 0x1de3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfcdf23e2)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758730c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13165b27a)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x17a2d4568a5)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2043e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x148e8a288)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d82a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc05792f0)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102a03) (leaf 0x12964b276)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10e615266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdcdb2362)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x102dfe260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcf597242)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1376674cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe75c738c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x14f69728c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xecdd2254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb5563234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11fe38270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f4dc)) (leaf 0x1de3b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf025c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f88e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12f65727a)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c4f897)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe0dba372)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x144858)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11d80a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13b846)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x20238440861)) (.fork (leaf 0x1101a7) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613266)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdbdb035e)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13666527e)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c668cb)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xe65c5388)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x14d69328a)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x13a26c4681d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb956b236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13a844)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x10a60d264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13e675282)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120890)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de3ac578ab)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x114e22442)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe3dc024e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x149e8c288)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x5702e)) (.fork (leaf 0x17a2744681d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf85e925a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11e88c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c8c8)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3345688d)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10fe18268)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd159b244)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1386694d0)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x11be3026e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x1298a2)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x14785e)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7273bce2f163539d67178b189ce738bc58b4e719c5e2c52707ce0f146939be7078a329cdb383c5184e6b9c1e28ba734ce0f145937fe6ff8a269ccf37fc5124e659bfe288a731cdff144139866ff8a1e9bfb37f45044e5f9bfa281a72ecdfd1409396e6fe8a029cb337f45004e579c4627e272ace0b1345394e70589a09ca3382c4cf4e4f9c162672726ce171301384670889709c9738444b74e139c26258a703ce1312c138764a98e1d1c0e2512724ce1d1281391e41c84ac9c8b20dc0f74e4390660792720c837010138fe41b807e9c7b20cc03b4e3b906601d271cc27f04dd38de296849b09f538d623b847910a138ce02d805500b2116c2f4883e99ef33dc6ec4e3181c620ea717cb111bce2c4a716c5930b2a165c2cc8ddf0d461a944284e2b8e2a0a241394e29829220fa713c06d00d1389641e84fb117613e2701c979078a25ea6fec9fd1bca27fa6ffca1b143a38362558107107d382650588871419381651b8a391c030484095883d099a20fa707ca291bda28aa710c9e913ce220c4de4e1b93a2031c4e94e239c46278c4e889d31c2a388c70c8e0b13c6386c4c989a3136a388c7058e1713c6386c4f289c9139626f44d889a11c42264270ac9a710fe26a270dc9d313a22624438898a9c47388c70d8e0b134a38644cb8e15130e38444bb8e0f1c0238147048e0d1bfe37f465d8cb9120d37f66fe89149bff37fc4914e0d9c1a24b2704ce0912753816702894a9c0338044ad4e0f9c1e25a270dce0b1c32385c7088e13137226ec4d389a91346264c4ca89891316260c4b889631c36381c7018943128a24fc4998d3b1261386e4a9894d129e033c70d4e239c16386470b89cd139e26f470f89b513462654710c98112f221b44bd4e1f937a269c43c89a89c3b38744978de11261387670189329c37114c41d4e0b933237ac4cd4e199c2e38544c24e179c2e38647058e071c0625544ab894f1286251449f89331a7224c270cce1312c9385e70889729c2b38547098e0f12cd385670889749c2725746f4895e9c2325ac6f1896c9c1f380470589589c03381470089489c0b382470289389c133834704892a9c1b38347078cb9196e2412707cdfd122538366ff89209c17380470389469c03381470089369c0b382470289289c1338247058cb7196a240a705cdfd122138266ff891e9c0f380470189349c03381470089269c0b38147038cb519662402703cdfd121d38166ff891c9c0738044928e031c0a32c465788fc9c0b37f44854e039bfe2462700ce011c0632cc65888fe9c0737f44864e01923637fe41b89169bfb20cc4844dfb801222e40054df9801222dc0054df7801222d40054df5801222cc0054df3801222bc0054df18012227c0054def800a21840034ded800a217c0034deb800a21740034de9800a216c0034de7800221640014de58002215c0014de3800221540014de18002214c0014ddf907220d44264ddd906e20cc4254ddb906a20e44244dd9906620dc4234dd7801620c40044dd5801620bc0044dd3801620b40044dd1801620ac0044dcf904e002a6e6c8250015372e410800a9b93207c0054dc79016002a6e2c8090015370e403800a9b8320140054dbf8fde002a6dec7ed001536ee3f5800a9b731d740054db78eb6002a6dac759001536ce3ab800a9b6318cc0034daf8c62001a6d6c62f000d36ae31680069b5318ac0034da78c52001a6d2c627000d368e31280069b43188c0034d9f8c42001a6cec5fd0005366e2fd80029b3317e40014d978bea002a6cac5f30015364e2f8800a9b23130c0034d8f8982001a6c6c4bf000d362e25e80069b1312ec0034d878972001a6c2c4b7000d360e25a80069b0312cc0034d7f8962001a6bec48d000535ee24580029af312240014d77890e000a6bac485000535ce24180029ae30fac0034d6f87d2001a6b6c3e7000d35ae1f280069ad30f8c0034d6787c2001a6b2c3df000d358e1ee80069ac30f6c0034d5f8762000a6aec3af0005356e1d680029ab30eac0014d578752000a6aac3a5000d354e1d180069aa30e840034d4f873e001a6a6c39d000d352e1cd80069a930e640034d47872e001a6a2c395000d350e1c980069a830d840014d3f86be000a69ec35d000534ee1ad80029a730d640014d37800e0d5c0024d35800e0d540024d33800e0d4c0024d31800e0d440024d2f800e0d3c0024d2d800e0d340024d2b80060d2c0004d2980060d240004d2780060d1c0004d2580060d140004d2380060d0c0004d2180060d040004d1f867a002268ec33b0011346e18f80089a330bd40044d1785e6002268ac2f10011344e15380089a230a940044d0f83ea0012686c1f30009342e0ed80009a1307640004d0783ae0002682c1d50001340e0e880089a03043c0024cff821a001267ec10b000933ee084800499f303f40004cf781f6000267ac0f9000133ce07b800099e303d40004cef811e0012676c08d000933ae045800499d302240024ce780ce0002672c0630009338e030800499c300cc0004cdf8062000266ec02f0001336e016800099b300ac0004cd78052000266ac0270001334e0028025000d33460028023000d333e0028021000d3336002801f000d332e002801d000d332600080170005331e00080150005331600080130005330e000801100053306000800f000532fe000800d0005) (ReplayFast.packedGroup 6 0x3cb641f8ee311163a92795cedf0cc13ca674f86390cc13446688883c9e4f20ec0e180e69e4b20f46ba8d110b1d3c8e6b08d6908c13b266358df518d9390e44b819e9da3359c7684f2199ca336466a883f020a06fc7714eb9837e3b9276dc0e710753bde6ef8ebf8c1a1b62763cec70072335c01e8ebf1dee20f401d8de919b637843e9883d0b9a3b6c1e183bd10823ae478dc271115209b2763c039107a1f4c01c883d0b9a335c66d8037007a00ec01c8ef71db63afc6f088451d8e3b6c7628f1b1082184c4214f0997462eda763c83d1d9e11141fd8ec710853c7e6058df318193ba66438ee89d7f3afc19688449e3320ec0e180e29d7b3a443784ebf99ae336c01b803b1dee3b6c01c883d0fa6211441f8ce319ca00f466c8cd51bd2378475f8ec51d7a3c642e68f1f0386071c41d83d70e9a3b747768f0907ea111c6b4883d0fa63b1431c88451e4235d47218ec90b2235646ed860710853af641e87d31db618e4330868b0b8a3c3475e8ddf108235a478d8401088d3c261368f1b04823c244204f219d8a377c74f860d0cc2210431b8f1a9e3f335466c8ce5107e3b8c4458ea49e3b22ac1844ec98cc21a2c7708ec89e3708cc1364ebd907a17147628ebd0c1a0efc1dc8f1a9d7f20f477d8ebf038620ea78dcddb1bbe133c7204f19907e06fc771818303393c3e17781f09c7738ec6484ee99c76323a77bcef70ea63ba419688449dd300e441e87d31dd13bf6321865e9dd33ba477e8ef701b20f5c01c883d007a17a47878f190996390278cc03d00723ba477b83d701b23bf46f08de900763c6278bcf1708c13ae61db8eb89e333c6441e8ec50b9a3b3c1db83bd092a377c3008dda9e3310642148f071e2f23042314f158c262102789c1811e253c3641e85c51e193c4e2ca85909e2319dc33886609e1f105c21384609e1b13547204f0b8c2a210a720c83d09ee361c27a4f019e0220f2774cefd1dee03641eb8ee9007200ec672803d19b2336c66a8cd7199e332c6618cbf1c82020c04280190036079c15188451daa3c2a721c83d09a2124427a4d119b1a36242794f0b907a1f4c3a9883f0c723b143308f0b1a3e071c76e86730cda0a846888d131c861afc7844e43908208cc72182529e1720fc771888b1d493c2636386f49e0f106421484609aeb35d441e4f058eaa0e3476e4f0387de0eca77ecefd065a2112780cd8f1b1613ca721c8430c2a390a77ecef7007220f401b803d19b6335c77e4eff8e7a1cac1374efd908a3bee76a85cd1c7d3be630d86f49def3bdc01e8039107a1f4c2e68ecf0942210a77bc83b01ae339466c8cd5107e3b8c4458ea49deb187437a4ef3907e0b9c7524ef18a5e14cc4284eef8d0e23143424eed8cda19d43304ec58cbe23bc32e4ee78e16214271dcc8b1bee323276ecedd107535d66bf8d8109e538f632b86590d013ba67748037199632fc71e4d9d9b06377a76ec45b11a6117271ec83b07ae0f1471e80790032020c7204ecb8c3a376a775c3fb08893ba67748eeb1d9600ec31c8039107a1f4c1ec8037078a338c01e8ccb19b2336c66a8cd71bc232fc76d8edd0cbe21bc0e1883f09961f9c3dd8d9d108a17342228ecf1aea376c1fd8e3a9dd73ba477580d71d9600ec31c8039107a1f4c1ec8037078a00f46658cd919b6335c6f08cbf09961f9c3dd88451daa197c6ce8ee71d893bae06b8ce519b2335441f8ea511163b8a774c32d10893b9e41e85c51d6a11146ba83f91bb53b167728ec51c793b960bb819c9dab1cac76a4ebf9db63b7676e85c51d7d3b8e0a9883e9dc335bc6c48dde9dbf1a3434788509dbb068471885d91c7f111446984429d973b2c1ec8037078a332c65f8e3f0106006403c8e3c9db71cf439582709d970cc44378ecb19ae33640ce817710893b5e6b88dde9d7320f476784950936376c6ef863f0c02197a767c83d09ea23742794ecb9d9600dc1e283d9199632fc71f8083003201e471e4ecb806e00f401c883d078a17147658ce319ae33541ec8cdb10de3b3c14f8eb90652211275cc039107a1f4c01b803d007600e441e83c51d72131c2e28cdb19ae378427a84f70a5a211476a844508860fe424a8ddb0c6a187432f86611b363b5c74f4ed98c3a19f276bcd710de93b5639b873d108208cc1374ed39ae23b466d88dde9d9f0cc475f4ecd8cfe23bc33e4ecb907e070c41f8ce519b233541728ea49d73171475c4ec9907a13cc3308d8d1d3d3a1674288409d8f125c6ed86350c0e197a71dc26d046638ec762ce3f00f20cdc0414ec38fa6132c3f38ec18c721ee275ac83d0b8a135475a4ebf9d7238c413883f30e7a111275ec6351d77181432f4eb98e5610042224eb787b238fa75ac83d06ea1f4c27a4eb383fa07dc6ec4eb19bbe3a7c30d86849d5f01cc1e388409d5b20fc08282e51c513aae3768da30de53aa66f2849509a2123a753c1a711360682752c14d107d3a8e2ce8e9e9d43171c2e788509d3f1a443458dde9d3b0cac0be812f03393a6e1b986910cc53a661548e9786320c02748c6fb1d213a56142826f1d2708f411f8dd89d0b3a1436a8e918dfe377a747c06f0aed3a3618c831b0b193a2e07580ed1bb93a2635486ab1bb53a1e14f86fb0ded3a1642086d11b521b52741c3130aed3a0611a82311bb139fe1008e389cfb08ec11c8dd89cf7089c1148ddc9cf332b465e4e2f9c5e)) (q (ReplayFast.packedGroup 6 0x17fa83acdf50fe141ce3ba8842a0e337dc406506f9bf20ce2836cdeb07d941ae36b8840a0d31b4c4204e479c1a391a833cde703b9419636a8840a0c737a41d350619be61d7a82fcde501fd41761278840a0b70944420505984aa210282bc253108141566f684c4a0a7378c03450519bc200d2827c14f107d41360a5883ea097050441e50499bd20192823c13b1079411609f883ca087379424750419be2074a81fc777108540f63bc8842a07713e441e503989e620f281bc4fb107940d627a883ca0671dec42150319bf2208a6fdcdfb105140be3b88842a05b038441d502b81be20ea814c3031089409e230883aa04b378c1d9502388ca20ea810c45b1075407e231883aa03b117441d501b88be20ea80ccdfb067d385641e84cb0fa613e2708cde50ac612a42474fc390861f6c3fe8f42a00b012c1bd883c9cbb397480289f11c42279c4f489f308e220ec4e989d713823f0c4d380b1135140168028e1113a6274470a8e1113a2401480c8fc3138626ac7278fa71c06392c7038fbf1c9224f4431893e9c2b26f44e08e151f8540664d380991351405e0e081a8a02b2f3c7998bd0a02704f441e5011841608446ec500f815a02a46ec500d8b820f0c224500b94da14d4537500981ca20ea7dfcfbf12a1384670889da9f673ecc64050079f6631fa802ce1113b9380e701897c9f4f3e9c4c6500382be150441f5001840208143f387b49fff210430987390da13ff61e08ff89ff7148c41f4ff98b2e15ea7fbc8410512184c36c4ff5970208ac5c14ff39576166c55e4ff18b2a126c2bf4fef8b2a15fc6bf858e9fdb2f3c3808bd09fd71d1c41d4fe986f219927f3cdef1bb93f9657b8e1d15e93f8e5648abb113a2af27f0cb810d262e0a7efc26d10ee09da7a6cf4d071e20ea7eec7cd1f193f6e1e087391f333a7c7cc8dde9fb302bc19681a89faf054441f4fd58206178441f4fd384e622841364fd18dea187c15f4fcf8d5a3a5e74b88449f9b09ec14982769f970b9c08b82d69f93191c7e3c36f0cbd3f1626884d71bb538760e585ef1075395e0d7819e9c3705fc0be8dd89c3f0a6414d883b1c170f5422d4e199a96354c32e4e1784ba1c044204e2389ca139c6ed4e539bc20d8a72ac4e109b6376a6fec6390f96199a722c57f11b215ea686c2c30576343430f8e449bff12642bb4e0f8d621abc6ed4e098f961d947b24fc19f8238247078dff1cbe28646fe8e551ca6388c70b8e191c1627e44f389fb134e387c70d89a913d2104c4bd4e1b9302265470d89a9134e27a44f3898913160314228883a9c37268c4c889a1136e272470d89de9ca7394c4d88e571c42271272ace571c4239544e489e11c4627ea704ce0514853f0652b8a551f8229147048a469f83397c50a8e671cde384e7028a409cbf397c7098e1113c23f0472a89ca9c2727dc70889db13a2274c4fa89e9110a279a708cfc1138e271470f8fc39ca226b27e0ce511ca626ca728ce511f823f0c7088e131f7e38727e1ce0312fd3f067d3898e9f7f3efc41d894d071e253a7dfc94d1e9a253a7decb031be22c127ddcb3d1bde2cfa7dccb4b0c7a2d327dbcfb710762ffc14f8c009f6f2ffc3a98c009f6b316c3ea8c5c9f6731f47b18c7a9c9b32746fc8c9e9f6332946fd8ca69cab394c4db8e551f4e38644c94e539ca63ec47018e4c9f633e9c4c84faf965e187c5984fad894215da7d5c10102ae05427d4c83f02b6013c7524fa793120f644c54fa593ce27a47d1c48108fa377a7d0c6450e560db432f4cfd907e052467e814c9f3f0dd43958ec49f3b377c6f58ddc9f371cac1ba863f0cbd3e6630686669b3f198433383731b3e377a7cbc7350e6221427cacf6306153e4e2cb85951d3d3e4633e868707063e1c6ef869710a13e1e34a8f869f1f1f7c3e387ba9f1b1ef447987b69f170ef42c04f89894215f27c3c69b1bbd3e163e687ba9f070fc41b583629f030fbc1f88dda9eff18e43e587ba9efb31041648c429ef7360c6bf85789b0f35546ef8d871b1a15e27bcc83f0a4a3dac6aa8dde9eef210c3bb88eb0ef13dd641d8d671ae211727b9cf690b3e3b7a7b8c6cf10813dbe0b8884e9edb15f446385789ed720fc79f8d810a493da62d085a31d3d3d9e41f85e909523cfa7b2c7b711be1efa7b1c7fd10853d8618388449ebf179c22d4f5d8ec21d8c6ed4f5b89ee20f27acc83f1afe361c2914f579076117c6b18f5588d6377a7a9c173025e0cc40e0819c9ea3192c3288dda9e9f025c41d4f4d8722017c41f4f4b8136027c6ec4f4985b20b6c4274f478ea620ea6b1c83b08be358c22d4f458da221027a1c77310853b4637b8ed10dd93d063e586410f6d3cfe290883e9e7b070c79dc1131d4d3ce6162888b057d3a2e0738ddf1bde3a2a77dc54d0a922142793c54b0aa2214266bccd7065a2112688c63f1bb53cce38787091bbd3c86444814e99ab190432f4ce594e62a22671c7490e453b1e1e4858c99b3230c2324f378c1a377a66bc039007a335c41e85cd107a1f4c79b8ece99af335c66c80370072336c01d8ec719c6339401e8cd51bc23c84799883d108a1f4c2e68e411a2235d441f8ed51d8a3c9c77d83d51e5a17bc2c88d7b1ab2376c30388429e6f12844214f358db22102794c30f109d3cce41e88451daa3ccc77d883d0fa60ef47944f339e4e20fa798c6f711a21bd2797c4a90b0d) (ReplayFast.packedGroup 6 0x16642c6515b8f96456630991578cbe353c3334ef790823a1474883c11ded3afe42085870b1a129c2cb8ddf1d223afa8aac3d52261454e1b8846b089545467488ddf0c1a41aa8a3d1471d09453e755858d0b2a377a8a6c8c70af9452e6d79032a29320ec23483cb204d3cde42083c30e6e20ec0bb83d5204e11ac89888031f2a3cdc8a3cf7b1e25451642086130ff63d128a1c3750fb6197a8a0c3d1204944fe39b837507861734222513d825238043dc513b8996138c72b883c9e6f21047488f36a2730bac79c82c303da383437a8f131d2144c637991310b1944de0d681b91d4d44d60948e010f6d3cde7428f351e463cda899c8430c2612847e151318b2a3a42897c4a71e2544b641d80af03864022895cd531a9e111a6b5c5771ad615f2894c469077a11227ffc8410ff63ffa893c7df0f861efa892c09d01424402891c49f0f1640ba890c7e31bf543f60bb90fca23f0f242348466a23b0db4729511b89ba13646ed51198c06185c83b51178cfa1a046d08f78a22b134c2678ddaa2270dbc729511185622112877c84107761fec420861321dd443e4219033207a183c24f8dde9b5740f46d58f42a21b3e4c74f910b893e15e2884c5bf09aa16ea87ec0a321f9441e0508cf120a220f41bb87d30cc53c8641f8f211d4944160f0906699e300fc050811520a133ce6798cf12109440e0bd81791bb1440615782ad1bb1411e823888d202543fe0ab815b1bb943f60df81af022606a287dc7fd10853f7626a8fdca1f301040969050a1ef100c81250f585221ce442050f3842608546ec50f18c3a41da877c8410e4a3d12876cc25186d43ae6128c329c07306c5fb8e02a1d32f4c5f250e797562f12872cbab177d438e5c38b9aa1c33ee45b84fb396ba2dc27ddcb5d16ed3ef67de8fbaa1372b0456a50a195822b6a851cfbf155539c654b8aaa9cdb2a5c5584e599cb22a22702ce0514c939ce5258a64a14f381452f50a99496297a855d0a521562f52852d0a521522f02852d0a5214e2eb2852cfe5214a2e727f2cfaf1fca2e227d7cfb91f5e2dca7dccfb91ce639b47388b269f733ee45af4e73a13e39cc8518aeca13f427c8508ad6a13f427484f8ac2a13b3efc84e8aac9f7f3efc84d8a989f7f39647df8a8a9cb3398472c8a749cc338147308a609c4f378c6628e7d1c4d38167348e0514993e7611786990d3a08b47ce4e4d8b9e37e439a87dd0ff2208a7dac81d0aa9394640e84ae9cbf397c7284fa79cbe275c7d38fb513dd39a672f8e691c9a2762764cec91f6542be76490aea15b42b485750df987e313a86ecc3d189d436e61f8c4ca1b330f462650d7984230ba86acc211859434e5f78e06a1a32f345f050cf97962f82866cbcd17bd432e5e58bdea1932e8c5dc50c796fa2e42862cb7f1721430e5bf8b92a183396c5b44e2f95c238ba85fcae31c5d42f655c8acca1772adc56650b995722b3a85bca9115453f067e08a80a16b3f0453f4e5193ae39a272fce5f1ca226ba72fc9ab138539e664a8e789cbb324c73c4e67992a3262737cc93193142ce8598a689c2742cc5334fc1a1663f045354e6b9cd6293a859d0b31c2639bc7338e5d1cbe285a859ce6b14a542c67358a509cf3325c73c4e3b991238ea7d9cc791f6542be63b8fb2a00f31d48034ec998b23b22856cc571d91392662a8e489f6f314c7244e0797fa381a725cbfb1c953c7e5fc8f1f1f6e301278fcf1f182142ae5de90a99752429e5cc90a5970a3f965b78faf9f722d6a72dcb2d1cb5398e5958e629ccb2ca47324fbb964a39b27dcce711f723eec5918faf16653eee7dd8b409f733ee45a74e2f95e638ba73bcaf11ced39d65778e749f7b2bac7394e71a14639c47de8ae91fca2be27decfbd160d428e56990a1957e427e554909d952a426e5438fbf94e2396652e8e619c0a2922734c9ed1f4d38167da8e051cd2398450789eb1cb138167028a3a9f6b2754726c9ab137d393e49f8e4e9f6324f47274e799cf23ec47268ca29f633ec46554e799cf23ed47268ca09f6b3ec46544ec99d9231a47da8c609d933b246384e499c92319c7da8c5e9c933b246374e079c0e3edc6044e079e3e3052725ce4b1f6e301a725cf1f1825380e7018fb71805380e78f8c0e9cb7396c7018faf1675380e7dd8b489cb73ee45ab4e639cc6396c7d78b389cb73eec5a34e639f722d52732ce651cc63ebc59b4e639f762d12732cfb916a539b67368e651f5e2cd2732cfbb168539b67dc8b509c5f38bc7368fe5160139b67de8b0e9cef39dc7368fe515fd39b67de8b0c9ceb39d47368fe515f939b67de8b0a9ce739cc7368fe515f539b67de8b089cd739ac7368e5d14263992735ce05147d3e9e7d38e6b1cc6396c5084fa79c0a28f2727ce4f1f4e380c7258e071c923efa745c3d510760f641e68e8a9f073f147a88ddb07123e0a7a3c11f1cad3fde1418ff69d831f4c7605099a1320a7c7a350998e2209ca84bcde3012201f403450959bc23e0a849c053107e015c3f38520a1233794091810301fd3c0e6f18f029e0f3c1c41d4f059e0a20ea789c1771e2538de71b883c9d333a64422508f93d211c44f3508d833e22440d1508b8afe232c2be5089908a0c2c44d83049e473c8c41d50878a4a20fa842c3011089420e1858844a10337c42fb507f8a4e20fa83ec529107d41ee27e883ca0f3093442050779bce))) (q (q (ReplayFast.packedGroup 6 0x40d2768c6851a8e46b442151af8e9e211405191a9053a0a548d788450d22465c41f91a9233e20f43e981c31da2200c8418f9506220c3c42184a123621a448cb883f2352467c41e884309421f4c0e18ed10c3e3ce489e868105da0aec7068591226a44dc753884f036a0b2481a8795207946c63428d47229946be37685870b1a38344218691232e20fc8d4919f107a1f4c0e18ed1094244f4340913505da3a9c7eb81b5230546b641e87d30942181c7e2903a9e4b2a6c55751838a9e40e28a6d039207606d47008ea6a26b20f425087d31c0244d48b490351eba15b4812513d9a8e19e481c913d036a3a9a8c2d19711da44c28c3c373230d462e42280a31fbe09bc348874f053243d48c5883f233e20f41b987d30cc1462e3489196a2630e143f38682a30f1f4c8a5c66111ce198a8cbc3850fce1a028bac3bb204946a641d838320413b461b98d4b107a467c813518d814646348b982830e9e09bc4518ed12352228c3a78845014605dc8ba88d107aa0f4c41d8e8b22ba165441f858f0386467c2528d811afe20f43e98cfd1d4e06d421e8feea2eb21140bf817d21e605dc8d4874f233a200c7ca91751e2610f47bd51758146210c3e59175107e1d3c8cb919f233220f46ef84a1229d465e42187cb1076465c8108ddf0712186c37a8db1221e3d741db90249da3421481491a510060f3487d88431da2127c8d34ed190863a7c6ef861b0c1e3b44777883f211a06bc41e87db2295463642280a31082463487a909904e609bc8c39085100644c4422918d014643d4139826f230e0c648425131a2620f348c0918b0b2a42342c781b52309452e250902e99fb20f4670918f9c02463a745c3d510760f3474f8ddf1d62186c7a686871dde20fc0e182ed1d16040467e904d19c2340470d8d090581453e30d860f205e46ae6d886f4a3531d3c8d4874f108a028c0be817f02ee43cc8d588450e9e028c40188d11f2a210c3e59175107e453c8cc91950b2a3c4c24f8f7b087615f28a7d149107621140bb83d5204e11ac8a788031f2a210c3e5884308d60f548a5860f1bbe3c4c2ca849f229a3dea8a5c84308d6197c333836d084a10b48a0857b0aee3d748a58ee0a35746741e683d507a620ec8d5915d107e467c41e87d302ee16542c784a522ba20fc8c181b5035e3fbc21c8f24a307070c79e8ea7107a33848c151aba32a210a8d4d02921f6210c8d283cd232a127c8d3c5950afa10ec2bc51a5a10a200c74b919ca34720ec1ea86f31d563b5c81351a1861e420a8cfc1af1e7946768a7919b8b2e16328ccc3bd0b2e3fe42bc81b509423cf441e5197907640841c490271e4635c48a086f51eba19e43df51959d3e377c3078dfca327184c7488f9923230f0436d51758fce3d943dc876122ea39528c2cd7f2115461e05190f5213221044738177230e05dc4208e8722f5461e41f8ef50386461c42088e71dea070c40188d11f2a45fc2ca8f131c1a3dec6bf86c521161bd40da861f1e7a3a9c15d883d05da1f4c89e5187a2620f341e991810b2a163c2528d811afe422c0da8f3d1d4e20f46708e010fa6463e70d903b1bce46261b78dda9deb05dc420883b07aa4554810880307123e548bf8f131ef612941dd86c51dea376a8bfd17f10813a1e743880311a23e54897917f9d2241a437a83c10c36377a8c6c841014646344208845014605dc8bf917d107e3cdc0e191891d7a0f4c8c7884502ee21040518f3723123af41ea83cd07b245f441f81c30fea1fe446591870e9e1cfc3a586e304e644b483580b90c1a3cf47538ddf107a3fbc3e9913d0b8e46128c7cef70b2a163c2528d7f211606d479e8ea7107a33843e99182a31b40a487d8ef7231642340da81af22bd462e8428803107e3a5c8ae51858fbe214275ed1310b1a23b42ca8ebca31345f441f880311a23e548c44f37908a20ec3a68f36a2fb05dc420917d22ba3bdc74888cb20d618346ef91078b2e0f342c6517b90761d348bd517f908a05dc42080a31fbe1d3c8bf883f220e070c8c38ef70b2a462446883d3230a163a883c177108220ec8aa83d510061ffc4009021204e3e547a683891dee451c7898595077612946bf8ddb2116379c3028d951c36049c6789107107a393476f51899dee16540e18841228e3c4c1dd9185894a35fc84581b52309460e89e8e1b2306379c6ed5187838621140bb90fb1196420c4019131079a0f4c8c085951fde163c0da84a5230b3cf4753883d0fa644f48c181271bb6379c70d51838fa60dbc26b8f11222546067488ddf0c361bda8bfc74f02ee21048bd8e8722fb200c4688f95225e3bda743c74f226245741e68ddf0c363a1a8bdc83b07aa0e34810517986e219848958d53118e112a8bbc60f0d42198a8bac3b7204945ce051828304e545c6420873707864514421516f9e86362c819516d833a223c0d1516b9aaa3d6a8b4c3691ca5459e3e78e34a2bb129c2ca858ea2cb36446c2858ea2c740a487d90f50146210441d9163211a06d40d7883d0fa6457c77b83730cc235246a99160a2c720ec87a80a3210a200c41f913b22c60e048b287510e82233c8118d4b1aa211dc6a990870cc21f843e78e9722ba21428b2c83b107e0e041ea9020a2c720fc41d902921f643d4842880322c6233c74b8ebea2c720ec420908510063a5c8aa5161a046233c80d515f907a126c2ca908aa2bb) (ReplayFast.packedGroup 6 0x3a1c0518db3235e43d47764db3908a028c3488db30e9a23b47e8883a9b67211405191390de61bf48dc51c3908245cc141874f04de46bc8798691232e20fc8e1829d052a070c68f883d06e636cc422874f0d22465c41f88030ffe2004841830f0622210c3e58423235936ce3e98e9b0cc21bcc37685870b1a44846d9861f1c1a16642cd8593238a0bdc18a8f0b237e459c6fc81b310a23a9c3ef8ec0a2cf20fc68f883d22ce20fc0e182c11a020b1c7eb904d109e061c0659040a38b211484182bb061e0c448b351c390760e0c76e51c185323f7a760ce011d8146fe420907920b201c48dece171bb9459e17682e11d82459c42751bb98c60bb463251b7a15a3edc71d90071cde3ba472e51679c0244da8d6c6910cc246b40d786911e7a044c41d91371d4e0e0c0e2901d109e352c6fa91670cc146b61b9883c9ddb456c42151999a92354c80e4f7b907640746a586610f8a459a7e8d187226220f441f8d1f835e3cf28dcd121237144e642280a30ffe20048dcc691232e461c41f883d035e3cf441d8383203a1a046a5847908ee1f7c4288f970f9e1982743d18d1d0e45cc3a791b901463a1c141826f22e61d3c89c884502fa05fc0bb90f31a3e21140be80a31d0e0a0c137817f21e605dc8b9874f227246347e8884501463a1c141826f02ee45cc3a7918d035e3cf441d83d5233a200c7ca8f7b02fa05fc8798843014606bc79e84230f9620ec1ea874f232a165c20f8ec50cc246646b48d6d203a3bb437a51998af21db43df8f110cd63dd437a4fd1907a1f4c7e8883d0fa621143a780a3100623447ca88430942466441e884309421f4c2ca8f1322d215e42528d810c0e355c6ed8d3b235946668d9914f1bbe165c2bc91991aae1f4c7a98fc50ec63e327e8d19d1aba0f54745883b093616540e1858f094a360467e8ea7036a106c2bf4d1f907e3b0c3f3883d035e46d4745919d1006420c187831110861f2c3dc84e31d4e347c78282950376213c7e885910b2e3e4c8db8ddea37340a48d290fb079a210c8dc849f234d46e62119194a36f186c7774fd19c1a143433e86e50c3e3f4468a82baa36b05dc8ae88d1225d453e8a78842a3671874303876120ed464e74891930dea1b3430d85791c7b165c6ef4f539aae376c69e8eb11ad240727bdcf1308363dea89ac84307aa184c8b48423232544f62cb906ca2d3210c789849f22d13a1e89c80a310823a1c89e91391d0e21048c68845014605dc89a81af1e7a20ec3a6915507aa200c7ca8f5302fe05f442080a321e609bc87a8ef710863c4c309849f0f9645a27a9cf5311ce45fc7898e0d094a3dec6ab86c50dea187430f8ddb057634f46a082ed1c7a1ee27a9c41b228d44d6422817722723a1c420918d014620f47268ed10e9e1d343a5826d04e620ec87a81c30fa644d440187ff11a23e547a951359d7a0f646ae83cd225944f684681b5035e457c8d8d02921f6421440188411d223bdc87a88e7213241a48d28d61230145a66c2902ea25b44b47cc80b9093616548cfcea70b1e12946c08cfc9da320f442281771082028c3e98ed1107a1f4c0bb884122aa0f5440187ff10023e547a988e722fe3c4c8af8d851b02171c8cf8f969da320ec0e18ed1107a210405188030ffe20044688f951ea643d4473826f22fe3c4c24d915f094a36047bd81b51aae45c2768cebd1aba0f348c0849b0b2a457c8c7c58f036a12946c08ea7024e463a8b8ccfd1d4d467e76f87df20e93d4e41e88411dee451c789915f1aae462625285c71dbe199c330860523113afe0e2884e9d0f2114051883f1d0e1d3c3a6826d04e620ec87a8ebf22fa20f484290291d86200c87d8ef71ea64572743c83f108221140518e8710822114761919f014605f40bf917d21e645c28cfd085234a200c1e6918106324572743c83d1d7e09cc7439085234a395c8b68803079a138c8c087e7222e45741c6919e9ea707047a981a321e6030484b519f838220ea743c84102ee45f44738e8702ee21048aa83d5100644bc7ca917e9d0f3a1c41d5171a1ea09ba89cc0a3235e0a0c05191af21ea2114420913922c61d3c136820f0412386c814908d21f606d40d7915f1ded44e605191af21ea211441f917d210a40a440190fb1dee3a5c8ae51639082028c8d7828704fa43d44229163035e43f4089819f1e7a44dc753883b038a45541ea8803210644e47ca8d1b1dee213c78982c91afe210c30987cb205d458e42080a3235e43d4422883d0fa6458c8b8817710820a6441d915507aa200c7ca82eb1dee451c7898e0d057607b437a83750d8e197a8b1d029211a43ec0da915f1ded45c6136918b841e082470d4ebf908a43d441f917d210a200c81490fb1dee4574051916d038220ec41f90f5205243ec84288031d2e0f5475f51af84e6228c137518d814646348d7918b22e2463434891af0146458c84681af230e20f28b1d18d23161a4441f916311da44c28b1c83f0d22465a8b8c84122e61d3c4219171107e42340da81af107a0dcc3ed84a1206a40e47008d471aa206740e1901aa2e31a448cb518ba35e4634051918b22e2228c8b9518b84de462c1419162a35f463442280a302fa05fc0bb917122e60a0c3a7826f114643cc3489197107e46bc1ea83d31076467c41e83730fa6198c768883d0d220dcc3e9866107a618747e287b90cf245a46ed84950882)) (q (ReplayFast.packedGroup 6 0x28c40187ff10022344841830f0622210c3e58f7b0386347c14a883d235a0dcc2508dc9229a1ccc77d4dc79b8e070c68f883d06e61f4c3308ef50f36210c25084411a99467e8cb883ea34f016467851719a96350c80e51a581460a14137820303fe386a8e0c0a30e9e1d344769173107644c44204ef5907a1a046a3914d0942210a6e3c69110760e0c1ea86810de616346e68dc71ef71a4441d8383203a1a047bd847708f21f7c8becdc910a1458e8b1917d210a40a440180a31dea46bc87a828321f63bdc41f8e9722b9458e8be902901463bd48d790f50506210484681b5035e43ec8af8ef6a2fb028c77a91af050a43d4141884523163f7c8be874f22c620fa77ac84501463bd4142827304de1d3c10181ff1c36470441f87e7210a200c89691a5079a45c46ef4ef581463bd48d3919f0e9e1d348b98273107e1f9c051913b1076421440191b122ba3dac0e08f4d1d7a068a8cfd1a71dea46941e6883f210a200c3f3917f1d2e45728b8c83f1d2e4572896c61b0dee36b43434ebd817238c28c7ce910de53b960e08ee4a34f3bd4051908d036a06bc8d3874f22e621048af91b0a34f3bd481480a3211a43ec0d7883d238646941e687d3108612848d38ddf22fe1e4c6d54ef5908a470c0518ef5108a470c8c7817701461d3c3a6826d22e609cc715883b1082070c68f883d0fa63af41ec88d1079a0f4c8964ebd8e9a20ec68f883d038621040bb8ebd10061b847ca90651dee0eec8af8f13093606d48b8518f908a05dc8e180a3231e2104141826f233e21140bb80a31a3e20ec1ea919d1006210c8d987cb1f2a40048c78841108a05dc0518d1f10760f548ce880310861f2c7ca880122e6470c6e58819103639448a788430b2a127c7b6514fa29e12642b585911e0a391a8a7c83b07aa453c6ef8597118e15e2800d00122aa12647a983891bb63a2c42180a31a3e20ec1ea85970ade465421190249d170edc2bd4f5390760f547588d631ea63fe28cfc83d0fa6467c46883d307aa3a2c41d85950936070c2c784a51b0233f475381b50afe15f481b8eaf21f63f143d290790c3a45a28cfc83d0fa621140bb919d10063e5442184a1233e173441e4ef5907e3bd43a791731c5645f277ac83f0fce21148da81772386028c77a8ed11d2221140bb919d0dea200c30d8f951bbe165c7fe83c1086a41b277ac84122e60a0c1378e8b233a200c3ff880121063e5418888430f9646cc8bf85970b2212a477a84a122aa15e46e585c7076a3b7c6ed838b0d013bd6422883f236a1f9c8bf85971dea21140bb883f236a1f9c8bf85970b2212a442191b3233a20046e5881910363ed479b8573226a0a5414e8d93084240926c9c83f0fce39546ed838b210e1a046c9883d1b7e1a4476f85531bee05b47b7513590760e3476e4f3790861f2c8a78ddf0b2e3db277ac3bd0af5345668a884ea2ff3a7c6ef861b0d0d3b4646883cd2301464e141826ea2d3182483b519fa00245528c4c60f0cc545566b5914f1bbd463e42281770146463c1379155231206d48af8e911d161bd48ce861b1006377c7ca8ffca313455441e87d30146463c137884502ee462446883d307aa3a2c41d85950936070c8cf5189907a21140bb919d10063e548c488430942184c8b49192a31321140bb919d10063e5441e91c3014646246e488e71da245fc8ba8ef51e26126c0e19171894a36048b85155814621140bb8d1f107645544018f951e6e210c8d987cb1086184c41d83d5226a45d48109169071236cc8c94f37908a05dc41d915510063e5439b884510760f5479b841b228d36ce24c8ddaa00316547898d7f0af9463e42281772386028c87a8283231e0a0c87a884502ee028c68f883b22aa0f544018f950786451a8c7c83d0fa6462446883cd07a60f548c0883b22be165424d81c3231d462641e8177233a200c3ff88011f2a3bdc8a3915f1e260eec6e59188a387211405191c3050a09cc13791af0e9e080c0ff8e1b200234b46988db30e9e4004422820303fe386c84288032052028c84681b5035e20f487d88430f9a128474785770dda18746a68e011f8a06746ab81c3235136ce41f919722761f9c1c28f789a9b40d46a690369d1f211470d902921f60f64051908d035e20f40da83d51076070c0ce81231bb2414c74784a110853a1e7e287b6a0030804422820303fe386c05191c1107e44ec3f390010f7223ec42151c1908a386c8149085211a06d40d791a521f60f641e691c1107a200c8c0849b0b2a15f28e0c8411c4e376409191c0a387028c8e191af0506210487a91b91d0d385670a8d5d91ae3d6a8dcd15b108546367ad81c31c0206728e1d1c31d0e463442280a3237235743a7874d11da45cc41d9131108135766ae8691232e20fc84681b5035e20f41b987d3108646cc2508db2a3733a1c8e18845231a028c8dc874f0e9a23b48b9883b226221028dcc845210a200c81486ed0c3a3a5c2c685990d22465c8dc883f108242340da81af108620f43e584a106e63a0c81a8d571f893f4661c8c48a38306740e183d5107536ce7e29034a2631a448989187107e347c41e51c39d0e463442291c307aa20ec6d9918b238136ce42283d51076028c3488db30e9e23b48b98fd1108136ce348884507aa20ec0519197107e347c41e83730fa6108c33051c3908a05dc0bf817d1d0e37a48c680a32386) (ReplayFast.packedGroup 6 0x3c7e91c8f1ea163477c8584fbd9d7a3ef27dcd1df1d7a393c7dc8b769ccb3af47324e639d7a398a860cebd2181384e8ef8e12a4fb477c7354e059c9e477c70250b3a3be42ca7d7d1df1d7a393c7d750e19c9e477c75e90e0a147477c72790a2a13b477c727909ca14b393c75e91df21493f9672791df1d7a3f945cd50a79c9e477c853509fa3be393c84f4e59a3be393c72c4e61a3be393c7304e69a3be393c7344e5fa3be393c72f4fbfa3be393c7df8ab0a16f42d485b50ada37642b2764d1bb1d9142be8dd90ae9c9346ec7244fb7a3763eda86bcfb121ad43567d890d49c9748e47254e07a4722fc4703527b9f62307293ccfb1183d49de1fc83fd1bb549d639d9030a4e7170493152718246049c6ec526f834a22040d3526d87e2138488e526b8f861f244285269907634c41c08f56a4cf155c932c5971c89498e2f384df0b75498683488e720c9497e17281031c513e765c08f9d170547c639391f0a4bb07fc1018dd8a4b7046c72b525993d211c44f35257934e0fdc4d45255866239fa929c1bf034949466258c311869493e3088ddea49b173481a524b9882487c62152499c9e477c7308ce51cb2402c52d52478e861c8a922c37d06ce394a921c83f037e04147eb52419fea2dd45ac8b60a46f38ec8038ee9246d48fe2c488e30b0d3a1e3e98e869f83165c1e4858a9c6738cc82852358f961efa91ec60b1e8542d68ef90b5247a296491d92351f8148f67098fc0a4773a3c5224fb1982e444460c51df9416210c2518a0ca37731948dd91de9c9f393c1bc8fb0a4732fd439e8bf2a46f326c73c52359cd642ca8a8d151108148ce20283cf204948c604a81c31ca148be04a811d240d48b608f922b85c60b5a914c409070e444a913d00b148d48960da8f970aed488e0519192a44304749004da19b4236b437a4cd7809a335c828521f8f161e246ef521d85da0b943dc4d618b2e3fe46b0858ca43704a409587b69a3f025468f52199bb6395490c5123a246210a90cc409070e394a90bc2ed05ca1efa90ac8430c1e199c6d7902ea4270ed47fc4e119bb6126472a8ddb1eba3842908c28304f134ee421849f0c0e3d0a6abcd571a76376a907c83b241b10142048ddaa41736b46d086ee9c2b20f429884cb1c29482605c80b720f1481e02a9200a40b200c8415203907a376c7e284951a99480601f9050a3ff351c6a8901ca35734ec69c90209a8b409c6a290209b4b36948d551fd9086377c887860f1b5e199a8fdc3c50786415a8fcc46b06e2454c8fbc8c7088d466e1e4919aa3eb11b42378850a3e71a843e28666a3e30f0c7a251ef91923cd28f6d1dd118e442a8f5c83b1bbe0e0c7ab51e9907e1f9c1c68e55222d479e41d84690792409a8f2c8431a5e34cc24f910f1b2215f28f1c2e505ad3c0e1e78f02a3c317341ba8e3ea3bf1f9c41f510b8b2a442a8eec595093e15f2767c83d0fb6128476751dba3b220fc08286850d0e3d341768e28a3b31f9c1c6867c9b4f19846d3865ea3af0de41ba9051023a20f271bc83d099638da8eac5d50b9a0684089883c9b1315dc6c4857aa3a707ac83351d18f96210a8e7c84303c61f2c7a151cd808641428e5c83b07aa3b728e4c47508e621428e3c1af023e06828c4ce9f2312377a6e4ce9f1b9135be74f907b9bbe183c33351ada35a199a71bc83d0a5a126c71b88bf20f535966b28d6f2039359e2968ddea25b1bb489686f71ace377a680cd691ac24072760ca6d02ce29ba6fcce0d0b1d459e2cb83c11c413e9e2e38593211538862bc88d70af53b1e74f8f931d8d397e72f8e211f4d46fe6de88509f2f06bc7cb51c596c22dd2776ca6d0a8e29ba8d4cc410f16310a747ca6d02be29ba8a3d17f1edf1a448c2516b86e645ac8c34df78dfe0f2c3794d93984e30d26aecd5d207544d6536853f14dd3cde41f84a70b1e363483e4fb58d22461a768c1c3034145367e2914c9b0716346c185869ff720fc25385911b1a3fea8b4cf351ada3d1267ec6130f9645ba745c2ed107d3d4e10782091bb145560b981751bb1391e0dd81a09e0b1db42bb4f6d8d0223b4341514f87061a02728c1af022606826e3c5951b8d40065d38baea33b29b429d8a6e9d7b2c7c7858b20a363184c3be4ef5836606b4427514d8922410a8c6c593231937266ef8f990c1a46b645f86649ef70e3441d4dfd8c2637f27cbc4a1107944e60d7883d036a3e226e5c3bb1bb536566ca8dcb10a1371e0da81af0afa126c41e51b99b1615f28e0d1c1107543d67ae8f7ea383070c8155163a2c6470405191af050a43d414191b9108146362cc8850a2632f1c5ed519787a6376a7bccd311a5a35247bc51c3853220ea8e0d1c122c634b48e180a3232e0a14139874f2262028c1428273014642340d7883d036a1d3c34883730fa64634340879b1a9a12844215131907e0e1489d87e7222d465e8b188450146465c3a7874d11da45cc41d91311081465e8b186912382470c0519197211a06d40d7883d06e61a443e98843094240e46a68d470f361a028cbd197107d46361c18d47231a20ea8cfc1c3025206728e0d163108a028c8d291c1235e0a0c87a884122b6210a8e0c84522c61a448e0919f22c61a4442281772386028c6e38691108a028c8c3883d1a3e20ec1c183d5203a1a0489c86f31a9611dc3c68dcd0fbe1bf47cb86609b8f21048b98dc7108a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc999917aa74b0c3c1889360a0df0c4483753a3a6ca36ac6c88ddea74301648eb539f907601748e0539d87e617042dd4f3f9a56349c41f838d1e7d4c1e3b19306a7373fcc56453998ec63f72946c1a11c864a329cbce9f1f320dcc8a54d6d9ada1b1c3629284a72b0b341678ddca0ff20fc1c2907ea72717849738ddb095216429c8ca6d0a9e29ba9c7c61b0df63cc29c6c83f071a179c7b5538b97021a745c15389958e2a4c73853879846309a94ac2cf25294b966a692e5206d45ee8bd85e910754e1636586c7205d4e0e6988d3522a14e066fb91809d0b0e142989086a53b4a744205295859a4a5294ed29d1d094d0642086fb26814dfe0958eb8a6fb33246618e92a6f7126c2ca852d20a93de67bc9184a6f33834254883f05d60aea9bbc1af107a1fec91250b395ce175457250d7a1ae42cc9ba8a62a16742cc53d537594da29bc52d889514b14dce1fe911ca6e30ca49b7c23323254d562f49354a6db18741c48ddaa6d70f546a2536983d2419a9b3c61f03d619f29b2c84320e623a481e53638806101c6ed536182ba0564427535f877240929aec8510b321fd42bd535b8dda23dc37753598e3a18f413753578e9e1d341369355815e20ea9a9ca471ce620f453b8a791d1e29648545351814606bc721ce4303414d3e14c8f531e354cfe0fc933ea69b36246ef4f3f907e395479f534b8bc60fcc81353499c3a06fc2c6534787e616ea773c7051dcd4d1641e852d093a40da9a1c83b0bbe11b481153418c2247ba84acd2521294cfe13f8276a67b181c8a1533b988a39228e5c83b0e9a472a84acfc5212942e60cf887b034941c63f99070a17b42f485c8abb157a2acc44e8aa69ad3111c6b484449b873d0c6e1903ea67320ec4e892571cbd3996323868f0fbe0e247b652799aa6352480f4e079c0e49e286ace0721a939d673a8e649c27384c53d50d7a16629f293cd27921ad4cde93c8c2a9cb73c7c5e98be89cc7398c75e8e5b16d54cd67318b66a4f7398c5b24f1f9e3e49ea725cbed1c954c2e059930aa66702c41fb883a9d171fa4745520f8162103441d529ba53602940d081c3241d4c467ae9310a61f331c98752cb9a4e4b2a939c3f324e546d62ae91b4a2831a9c1dd9140a63b1cdc98e5229899248a2934cd2f24d1481e0499206a4bf049492f5331835e06d47cb9034a3ab17048ea51d183c2078c8e88666a34b226c8d251b38c8246ca89dc4df227543f619690fca1ef15841dd90f6a1f3081c87c4e27997e389a98dc20b263549b6323926ca5ef014c97b52b9855a4ae2951c38725454a9e35a91409efb31046218f7d254d49869308840a443027c9104f63865e3d8c7b04e73a16239ca997ce1d0bc63a9a95dc55b25754cb670e81c1247d4cae32a86531bb54ca63e98da6a64f184c3e5865ea64b1d3c3a68743107602bc1395323815e46ba990c0a720a54c761e1931ca63f0dc4332531d8c261fec36d531b8556474a98ccbeb1c954c5e1c68f3ea62b049c989c05920a14c466ed8e5509521564983530fa202474a986c83f0bc2445a985c0b51bb14c2641e836b24fd4c1e24c9042a4db0e1c93651e9907e47a48ec5305908a0cb47b051e98c3a47a283fc53120fd4b1e9638576a44b174425092c724494b3641e8843259a49fc26b8f5ca6074b34421530186ca394a95dc3bb25754bfe14c8278a5fb029c0558dd8a5f7184c8a152f99eba3d9291cd23921a94bde0498115240139867308e5919ca3a3c52c52e3a5c63fb442052f58e4e2102804c83b2012219c76d52f3988e30c487552f197ae4bbe93d8be71e3d38ce7198dd8a5db1e0c62152eb94da3c9c53752e994da05a45374f199076017478c4d678a62359a973c5670aca376a972cd8f1bbd4b8e5e7826117a14b864f489e701e2496441d52df8ffe47d27d8cb81114e2e0a874d0e91f6134463228d10a5bb0e3434052db90761d2481052d98e924b5e3938722a5ab163446d858aa5a7376c968c3fb076e156c95d52cf823604746ec52cd89421f347a152cb9d1245d2964d0fb086610a474192c791c615d2962c83d06ea176481a52c3954e3fcc5578ac4a49b20f41ba924c9f573eac41f51f1a3e22102960c5cd1fe141f641f852d094e41f295fcd451b06468a95ec6b30d6a376a95dc6b507a6409295cc239256f07840fb91d29fc72b2c7f18aa7155d4ad60d2887503393c5e78b883aa567173495252b181564142957cdd91e964142956c38b25571324954c36b1ca54a9e165884ea54b1cac1ba8446a547132484a52a1a4f230a294fc5c30fb240c294ec3bf1bbd4a6e208840f1bb540b6815887320594176420905910d641726f9cdf310a14a662f18586a52f17041e18444a52b487c6f48ddca52720fc82788651fad4a463e591fca51f1cb43929078a51b38742c74ce9839a38a2718ce3119d240aa945c4a310853abe3618eaf20b539fe1948e7ea5133f845c552858cce455c94252878c261f2c333915b250b36b46ef5141880a4502941ca6d14de05ac0b78ddc9eab11a47aa501b9076406c466901ea503383415f527f907a12843e690349c070fdc22451b78712444a928c8430c0e3f0a86fc83f0202055c82750698e661cec42851ef908247bc83451bba37630ec86f9251236d39ae8ef8a5b107e20f45238e8f1cd6298c53b50d3a37646da91cd23921a53ec67d892391c05) (ReplayFast.packedGroup 6 0x394a918d25d23994ce699c8e69246226f279fc83f0bd23cfaa4dc74f1db952664f480f313cd525e32a8653262152560e181a8a9274ad4753809f1c355246967819ea91f274c92b548d902e1934a3b548ba66e30e29c3d18d1c894f8e0d581a8a8eb26f4523947519ca37bc9f1538b97022e0c9c59386a9130e0c80d5437a86e1112a43c83f14b63a3c84e5485a67239a468f89bca82b291c41e883f14b63a3ca385063a3fe418a944d2892829520e0518e56a9032dd4a395235a22248d2a3fcf5d28d93cfe2548f3ea45f083c9175235a46a210aa3ed2f127d951ee56e8e76a72b31049ca8c4299b347ac7aa8cd8a8f329dca0854778f7223ec3da5475937a291c41e8ce524ae46747d25233877648caa39cb8b282951c68548ce4a8df4014024865ea467156c919541f8e6e507aa36c7bb11c21efaa35cde3278151a68688bdb24724c64a2e546799ca2a72a32c5e7262d438e6728e70a0470f2481153dba7b6438aa31ce71213551865c59415175d4efe30993bea8bf29b453792831bd6508a7decdef1f4948de9508c73246d39d656c8e74a14726f441d89d124b2428a91bcc3918923edc91b509fa13e3ef2a2ed0d925423f467e890d2a83f3a7ca0f545b86e21982a2cd11128af3dfc4214d6d98824fdc6214e859d0a20fa7fbd3631bb60e2472954518c261f2ca284f73a5ee3a4a7b4cf691ee53ffe14287cb0ff63ffc7fb83bb278235b2a2acddb21ef0f4487b54539086184c3e587fb1e85514624f877c9f673ecc8714d57a06a355c963544f8b9e40c2a26c5590ab6376aa25c6ff24c140b6816883aa8933c6c9304fad8ff63eb2681c19d1a06067aa23cf4d20a1511641d874d07aa409a7c1cddb1bc23e0aa21c83d06ea1f4c7205345907a132c3e69344a7031d349c05441815e467aa1fc6131ee150ce2b39432a87b387495a543b8ff650e625092c69dcb02bc772542794b2509c41f54379a9611226ffc3c30ff637faa1ac4db09524c1aa19c3d326bd509e8539426a8630e2c7294d599ab2376a878c60b21e145161e19144a85f1cdc309865ea85b3834a15d28b20bd50a63e586390f81509e672922724ad50963a88dfaa7f71a9c9fd51eba3ce47aa94ed3412539508e29d853f1bbd408e69a8d331eaa408c46191e6a4d33d5493483812843233c811530186fe388c9808ddaa83f452c1b88f98a83b37ac6ef52d98c9a4b62a0dc5d30b922142870d0e121c5506671e8590a767190c27093b2a82f0ffc1b68444a2a3165c2ca91509f731a0c46186869e3f1fec8f653578e864d5a730c1ab037206928ddc38922393c0e2ad8f02a3e3182c8f853878d32377a8dfc1ab03720682723c1ab1c8d36e66dc91be9dd3165c2ca918d0d2e377a803d0071dd14f663fd8842a7c74f8c9ec53eda7da4cdc9c391baa4af4f8c92b8e60a7d74fac9f192571e3d49269f192572491434e9f690d2a1c74fac87150b3a7c6495c8598fb8a1934fac8644f09a7d63c22702d2571c09438692b93e321c1428e92b93e32145427692b93e3213942969f593e324ae42cc85250a7a4ae429a84fd25727c6427a72cd25727c6396272fd2571cbd33969f18ce49f7f4f8c92b8fbea16f4f8c85b50b5a7c642d45488aa49c774fb471d4ee9a7da3ba2a0ad3eb173d504e9f18a8ea8234f8c546540fa7d62e828a2c73722894fee32693faa81b3364813540b8e9a0e0c8bf4ea39d3e3db27b9cf731d463b7aa04c84521062264814540787e63d54227540584de21f413b5403853202bc1364e3d8b2a38f2a00c04327514ffe3a691d8a7fb403c13653fb8e4e205c2009246a7f3205c20085ba9fcb20ec1f9874d229247aa7d7d3e327d6495c7d790e31f623f9291bd3ed215e48da9fbd3951bd6487a9fac43f0cbd4fce3e684d50f6d358e1c68d63222d4fc673890a1a14239d2884c5e30aae44229f7c3731bbd3ec67d88b6ca7db320c4018c84a7d72e549f58b950d5a2e5a9f5c841046e2e5a7f1cab51fc536766978d371afe17042bb857d077a36729f4c449117a11328e1d20f07e6470c78d51b99b2246e29f3ce191aa623c433253e589c6046441f4ee18aee3b842bd506590821a9c3939064a7c72a0c2ae8a84a79f348c1c593ce9d7b30d45eb8ebc9ddf3f4c13791af0e9e18f477753e1a54230e29efc6490c9e376a9eed1f50b964a929edcfb32137426c7de52ad87fe193c95653d9a4ae402c41e928325c239829ebc1c1015e45b29eac275114a09ca9e9c32d24454f4637888f90ddd41de6ed92bd20ed4f3e7a88f6ca79b090413653cb8e561cf413b4e699cd2495e4d389a924ae02c441d5389953a2abc9c453c9871a1d3434453c7a4f62de29e2c8410e6e0f0c7b853c38506025c13953c18c82191c6ed53bf90861f2c81953bd8abe15846ed4e699cd2397c92c89d2a7770db4322872b0cc948a63229228a7733a4437086e71a894ede3de88f50f754ed613b888104e942468809090a087139482153b387164ec61ff911ca1574a2c9634e4f9cea2b1456c4ebda5de309a8efc72723bd4d367fc934c99db41e46769058a3bf0f0c36d4f1fa1663c7c8ef8ebd1c9e42ac5f44e75a16639d27ded0b31f7939de8598e76a17f42cc85f4e2fa16638ba7d7d0b31f5d438685990e09fcb42cc7f252d987ea4b629d7c3f50e561c8a9d6c28d10814eae0df819ca75302b40299050a74f)) (q (ReplayFast.packedGroup 6 0x568e3a7874704e54efe9df8842a94739a48588a6328f22a747df94a2ab430dd43ed84feab3f0a0c97f559d8f9a1eda9cfc83b053202bc9cf5519908646e4a8c559b8e6e541aaccc83b23ea4d2a6e5c4991b95362e7a190331b163e62acbd1f5088d5656348931eab2734c41b89406a7134e2473b50a1a13a4282ac8c29d052a4d82ab6cdd921e64ea27d9cb591f653b0688894b2a46b0aa491a50ef90821ac487755258e8e5492941ca6d14de4a0c41e900b107e3b04ab64cff87b2115c8154cfb99f633fc9495155a61645549d5558f84662112ac6c20d238548b616e922cab1720ec40183d52af1463e6c1918eab1346343508e2ca97f102ca5f553b8fb654eaac3c73706ea110aac2c3751eb5560e39e94049e5718e479555819d5638f2ab2ce1d2ac952fe2f194beaaff102c884557d850a3a4c97f557b839e4062abccd45234555de9b08fd6a2cb3644a8491649f5b0eec7d655759dda4e446ef4ebf83723afa7f5c05d1fd555ce6b3852a9b1b210ca1d84a10ff60f047bb8dab25c94bee39b92faa06f126c81b8d8d211555c6972903c9b7f36fc8fa501da03e235480e4ec58e6e0dd476253478b8a4d1aab7c12906620b5aab6c1631bb955ae16582c9109d55a60b0884e9f8f19147e355678d4e464295dc40f257541ae77b8e9120d551567449454aacb383428a8e28aac71624472858aaac3089431b86930ccd4bb69768c40a07745c48ff903a9f933f247ae5245a48a376aaafcd851b221622aaecf4d00ba4082aadc2dd1f95556624b8f42aaaf178c70553fd85324ff2aaac05d05321a4c11254ff95262a6ca7f5553865e21129c4d415271155465628e76a7eb1cdc9fa554f9886492c3b485971f15446e88d8f34aa9b086c10e826ea9cf49eca73554b855a4c2aa7ecd2f093e53f2aa4c7cb0c7251b2aa3c5b70b721ed2aa2c37108d6111a94bc3fd252d3fde71187631eba20ec2f18ff6a91b388ca46535d8ff24d72aa1c8f72789547610a951caa832e34a07553fa64a19f2851d0a32a7b3fcc84d4e5181463942a9dc6130cbd54e63098668aa6f0cb48d29482aa6b05fc053916c9f672db47f08fb2aa67525ca3b4ee98d2a3ba2a98c299015e462c9e6552f9bde38f2a2bd11128ad54b613e829504e554ae39b836d1d895166a2c9084a6ab38749aa916caa534ecc707510da23e4432961ca9b2585549e31c941eaa4b0f5437952db8bc2137ca904dfb8e8a20042f58dfa9cc708247314f7b9ef64b6a73cc3c90b2138ee71d8e78aa471bcc47686f0aa4317049fc551f9c365252a8ec2132a29546e2f0855722b9546624f902eaa2f350c33255159c36520aa89c3cf2041512e3fd944aa1433fcc8504f3587164dcaa25c3c1289545a68b492851e6949a6697926899c7102c6714e4b97ae392aa4ac095292936ce6d992c6a5ff025c97f5511a66a2de2a87cbd91c95425e0bd90969b130f0c2e08d88aa1b06dc837515d894e16548ae51918dfe4642a85ce9f22fe0e147b6550991a21642a83c3bf0dfe1b6aa82cd8f26c938661b88e190895540e24c8f42aa03155c71e908aa9ff39b4a5154fd8aae38f42c04e5da1f640a276bc49f1dad39be7378e5ca3d747b48f5515d8b2223448ae54fba58639d2a7cc5370a7221427fbc83b07aa1d348d58ff6a52f1cdc1b69296a9ef46ac7ae54f587820f3483654f3a4ba52e2a78c8b1205153be0fc92fe9bff157c2e08dfea9db33c474a50f18ec243c2a4ac1af02265252a75cd9520d93de67bc883ea9d3397c85454e796f253965c69412a9c72eec87254e1846609fca025491847a08fc9859490a9bf01f482952538226494a7b9c0971ee609baa6ece3d0af1410e3b185650926129482154db8aae4e72a6cc83b071a17a48e554d396b2534aa6bd1dd1bbd53567b68d43229550964009424a9a73eec7f09472a2432004890506b919641aaa19c3f928653af675e8c44a9a34b3c753529598824a54621542394da508c53750c99d263f4a82ac49f20a9398e11e91d2a6030ff46909300a047408c41d509182fa331484851bb8c760fc48dd50bfa17e398a717ce2f1cc5430685f90c09ccf38bc8604e3b9c76399a737ce3b1cdd503ea0790c8a7cf503c5da5413a81e2eca709ce132825435e86b94129cef2b7c73b541194f2504266cccd9107548669959218a1e31aa487851c38802470a9e7cd21279d4e0e69b9382a6974d2c41d50959a424252965cd2125954c3e661930ea4671ac491954358ab250d2781c3b71e0545168a28840a76319149d84d4b9a964f9a92fd25f107d533e02280ed02b6013c82454cd9a8e41d2a65c2332785405e0bb9016a9931a8434f918ca98f08cc14191ae9f47110c9c18fa2a5330f5494c50618d464182a00c203280145d61e99174a98b20ec2f18fe4a98704540888dd8a8030454a0054c18bc252fe2ab85baa97b2b14850549f8466527aa5dcbbb178549a641d8d3124d152e61198e38a96f05dc0e08fd8a96b3d3481554b390861f2c3098f42a9630fec1ff8ddaa95f34fc6ed4f57879641b2a10c83b1eaa50847ab54ad865a05f48c58e931fbd3f4686c8fd0a957339473654a9838205dc8b654a784664cfaa52c32d02ee4f5aa3fd47f28ed39ae7359410a6a74d4ca08547f8f96139427393c128fd405e9679016a9473fcc56254a1907e296c7478faea93f09fc13a549d9e9a) (ReplayFast.packedGroup 6 0x59166ef96439eaa0e0c2334ebb8e6e3aea98bd317107d59061de93e8ac7f1f6c250924cac7b34947968f4d26e53ef69708eed1f7a4a0ab1dc165109d58e627391baabc320fc0ad95e0ac6f0edc953563586ea40d27abc4690dfe3d5ab19c36d264d58c641d874f07aa4d2a701c3c31c05394e32a8e52ac5f38742f18e50a5234a44421562d91d21982b15c83b0e9a555ab14c59128e21622a1ed13f0b9a0f0c4699586aa770dbca9d4d67907a0dd476753ef907a4fbc6b355b1ab6250f491f54f59c7a3a44a7a8ddea627027c02093129faf20fc7eb88691dc55076776941d25054b0e0bb8a932585589e6ed861d20ed589625485e11c7a5422b11c11d26a1357630d935a9acf20f42658d671ab9588680a8de92379587e41e884309421f34b008fc52ae158763a48637275d586e70e85e1034150a6748861b0d4e3cc2af1c3fd2bc620fc2db85b907f250a4421561990063c72782c76b1e094fc65538ff327e150a63f394289ac30f6491f52759c8a3da43fb87d924e93cde79b9255a20e45faa14cf5d2851582e035807b20a5357e3ef87e32319585ea8f960f842a4bdaaf1d5e32c1e451442155e3ac1e210442183fd1bfe3a22b07c8432c1e578c20096171006210cb078d5f2c16483c11b925507fa1f2c31c8d60abc71004422920f046e495419885b50b4a0aa43e595e32c3257140be817f23ba43cc137873d2ba2575ab0cc331046e0aa4af1920f24aa18e43e583fd1abe582c6b055e3a1f6420a6b0c5b50b4a16b48ee8d611d3e574c303860f1bb6377c24c83712bc64b1ab0bc8432c1e21149078401046e49541f9883b03860cc41fe90fb1abe582c17285b50b4a16b42db85b9062e0c54a78960702fa05fc879826f1daa1f2c7ae9429050209ecaeb87e72aee1654b0ace0d2a11584e4228e1b29e1583eb07832b1089583e42184012c1d58467068590ac1b166c1e28e44ac1f21142da85a5241e16dc11992552c0e583c2d29607108a16d431e8213042a386ca7890fb23ba3a7c8d99277093215dc20a84192c19583e3e58ed52366575c93b84a5260d5836330960991d21992b05d60b02ee2112b05c8452c165824421560b86563a629eac29504f64f52b04c24104664512b03c3bd24cd58168088fcaa29f1a448a756039b56377ab00c84309421f346d550d3a59e395aae5cbaf1792434491c90d92b96434aaffc83b1c3a0f548104e418baa06bc72055fda5de538c5ec4f6187aa46aa889c4d3222543c632590f0a9e32114a788f60abf738340828586abf320f488a9034ab3f08ccacf55d3aba6199aafbc11723c5509e7349426a493492492b883c9e2f20ec1fa87471e2d528e2ea85c1033d384e7098a6d21ae49f45238a45112629ba6c5d1571b153ffe7ff88409fef1d847fb55ab9a2256aaabec1f92af936366c6883ca0d741ac420514d9a4e453272cce5929454c4e6619312ab2734bcac95037a06e20f27e4c8fb1f91446e690911aa9fb34dca7e5491915a5242a28c7fb28a14c066929300abb734acaed4f4f8e863d3a9b9cd2126e545966c29164aa63226ca985557aaae20eaa2bc2a928ad3cd626e8f34aab707ecaad550d851e54328bac6ab22e9512ea258840a5b7155c96d54db8bc6536a78ec8451e3a421284bc23b212d5426a84858e99ff387467f501da03a20ea8d3c20f234d50962f694249cc70ab473154338d5650ca87bc6ab21ed42466609090a1331cf484c51bda37a2f3aafac4e71c464ef467bc3b71d05332e194820129c1333e6678ccb25053e162658f8499c320fc08992429a17342c6708cf6a08f411c41e55f38aba43ec8144f9590063e52af2d5e5108151c62ae8803210937b66f69014a84f509ca384d598bae40c26becd7d1ab157c642190fb0932473aaf7d0f326e152be6768ddc9e1b20f43e983751e19576e41e8fc50fa6576a6bbcd77295d57b6140827b26c13d3e3a7874d1e9e4f52af5cf0b20f146f65e892e3237957a6192829704ed579e41d8f551bbe0f2c80f4f5f90760e1c2038f5eabcb078483c55e388321982af0c0511d49577e41f81c31f51577641e85cd24fd576e24a924c9c6320ec14c805d1c613c461fe911d06da3c42ab6c83f022e3764ab68053026e3cb2751c7e71d455766420828300da41e28a6c4a52299575e74f863928b64652aeace9f1f714da60ef9368aba722f433155d1877a3fe29b9c6471c464dcaae7c38b0fce3b32acbd2752b2d41060de80ef20815736ab2904d911a41326d6d29901a2034c7068e28a12f01b484b4da39b4636b433f55cb989230e495093192b9352ec5ee5409a1f650227b2c7cb1ec951c652c883f107a29148059470ab8f1c1c3868850ab8b200c84255c38146531aae0c72b23f13cc63a18f30ab7f1d0c76c55bd97b24bbaaddc3c50b7e15daadcc3c520f156de7858f430fb6210aadac83f21fe37740809292ab6704140e68184a08b3d3433e4cfb99f6411283ac50120e956c62f1923eab5f35ac8dc8dde9c5b184c77ec7cb1df94e5e31b9396aab3210c32a932b1eba5562ac4d5890d3e38b2a64c57b29924d32a68c5d5035e11127a5cf4b22da05fca684f3b835e3cea759cdd91d664c4e9389312aaef20fc0899576a7372a6c55a939aa9a306bca6854398b9a50e2ad6c3c30e4e1122ad5cddb241a444aad4c63d0c863c6aad3d33304d956961e187370db5))) (q (q (ReplayFast.packedGroup 6 0x15742f1819702ee17046e6937d1b121e7c3c7818d1d1646949e187df0fc6549c42094cb2c2a16642c990691e95584696187e71cd537362e0818d02ee065c2f18e8b0aba5484a6d8dcd10221e343cc823d234a1f7c9e18d892a4e2104a658f4b01b61ccc714918d07aa58426c4d5d11f2a466a9e1c5c10bc61654b0a93c3108236241e18f951fdd585606d96151c513d2e7a58371232a210aa56c29929593d2e74f86609987137c2ae9520a8db51b402987e7107d51b63f3883d1cd653fca0a8e5f1cd2274ca3689bc9ceb3a7c8edd45b1add51b641f92c30bc6469ca36855d0f2a1e4c9ce546d90860f5441f92f70c7a4b0c6608cbf0e9a51b433891db1982378465f881721e61f2cb0e8e751f19476e92e87cb2ba6184c4208233032e476aa36c63d198232fc92e94189ceb139495e4cf9907a444467c82fd05fe39d465f946d107e39ac08a94ff2586505472f8e6913a627444de805325ee18f46618f4b21e63d4c3a688432a92476c1ea941899d320fc0828ce8a8331f2c1f9855d0bc6119c2358431085610d421b8da71c7a39128edce8b0f9615741c1845908aa19c433c95d30c26183c42093c301ba38a48ed8e0d28313d2e73a946d1cd64b0ca7f94151cbe274c4e88e69137a20f440b883f25ee0b4c31e8de12222210c3e587b709ca205c95e961c998720f441f92f7197e4972a36ce7528da330c7a592c326a618e472f89d11cd226f497e8843286a378496892bd2366376a97eccf919864bf442182ff05fa362c8b98f14a8db0aa442191110c7251b27f4d62d1fd15656aca869106e258b273ac2ad1c354b0e56892c31ce9362e42182ff05fa15748d291731b1621041de85970f964fd47224d8b90860bfc17e9111234a45cc139873d10821f2c3fd8d8aa5af1a9c96b53f194c651e2a89c83b26c6544c6ed546d8f961f9ca364e77a58639dab26d64d108553fe54994ff02ee4fc27a5c2fd19f220f45688e7525864d4c72f8e6913a627444de80dd1e954cfe4228233260938aeaa98e2aa4a705dc9294ed98e9a3b64a2a532986ea4ca295bd49725f149ce3a1861d0dd93d863f392ad1eba3e1290ccd25107617a490c87471ec141de30c860320ed563e2f483d5247d59865598ac8aceb1e043c28850ab0b1f4cac255579eba56729bdc4a726f5518ea139462a9bb183c3b694dca9032db47f094809b5b21140bb96589c1720ec2f48e0aabbf577cada4e5d816a02cc8805573898e55ca98bc7e7262d59be2ed85ba99b347b4b038ddea83b4e44a0e565b9eaa596a94cc5c5277a12841db8576accf0edca1c50598dde3ccc82c565b8b825902b24cdaf2ba5483e90781950336210cb24965b2cce02d405792991076178c420943319b259bc6f29341108a3a4c72e565facbe20fa94cc19b2cce21043569649032a5714057883b07aa59bc3a68d5caccf155cb24819b033206540c896192cce4a6405793a72cde20ec30d83d50e9a36b490586390d0d4a6605780a3107606640c8920f25321d1caab8f4d2cea4b6cb305675a616379cb3a5299a532155c0cd96491076178c0cc8191241e563c93992b7267e4c2c70f8f4d0b82498cb3052738aae06540cd96492c324a64ac780b31076599c90785e32cb606640c8927310861f2c2ab819503365924b0c93470bc6599c1ea858d0c1e58c4421860f1b5e40cc2b8903eac6318e4ae95273a8423d3488392732c6259847a95299a41e20ec2f183d52ca2155c0ca819b2c925864b33858d268e596c42185a71022205442282332c0e40a42cc8593231a43ec93592990c7a58c46989664a533204440a819b102e0654b2485572c32599c41d85e307aa16344228233205243ec2c98843241e59442cc926b253256248c685a72c0e596c0cc819122c23d34ae98f0b0c1e398c6ef930b24d25982b32c77f221d58c641d8f551bbe58c4b3252998aae599c0ca819b2c92586441d92991c1a4d1cb2d819925724db4985942b1b554d1eb33819503365924b0c85572cb6210c0cc8191241e4d1ca6688430ec259d2a66c0af10754d1e05980af107623ec3b085e307aa4a644228f1d0b1a59447068233062e40a488385990b264d1c40888150f261e8c42891611e9a533495c936d267e4c2c3bf874f2cc2482c83a54cdab12574c3078767299a377a9a3c5c10466178c9a3927329b620f441f8fd72bea4e949458fcd20be3d4a8b0d1611c3e508499f9177085e183c8f956778f4e1eb4a6d56758aae178c9af566b8b8a59aab39c60f2ba558d6b1a883c9b5b20fc94c8e0d241e3a2cb278dad2aad59c66a48686acdf596c05794c4acdb0f543a38eaaacd713549fc56698b82581ab33c19503365924b2c5665a79647e29afd2d11c4654829b6c83b294e3d54b184cd990760f54420962b19b21d341c4936d0df63a2437a52e78bc60f546c1565bacb65924421819b032a483c82180af107658ac2f183d507124b9cb0c85571b054b9e42090f11d124b9c9af8ddaacc7155c8f65661907e040cb2fc2eb1c51597641e83752071596e69b8d2f2c92066c0ca965b2cb221042e09500acb7127c4215659908a0c6478e565782be151c41e5655979e09645e84f57877e3d5ab29c7e10f864edab28c83b08de1d04813564f9e9a3a2c28f8e28ac9b40cc46c903eac97128427f5161a2c220eab24c0b3016a44044225647ab8e2f429a3c4d5268d) (ReplayFast.packedGroup 6 0x3d9c7c0874d107e0e342f4911f222d33d67b98cf5148e49f441e817f259e04740c98113258629649a98a63290a51e473489bd1cbe274ca56883f233a226c8c58e931cc6567c97f8f0b10821f9c79f95290e5a41aa89ac3d50e9a119aa42ca4724fa20f496194851cd6296489a93f09ee73dcc44d8e69137a397c4e99611148e49f441e80971eb217542e08f3d265e2964531874d26a13d667b98e69137a397c4e9883d1eb217a4b17883e9eb33dcc73489bd1cbe274cb088a4724fa20f47ac8f730c7220f4a428e69137a397c4e996110aba05f40bb8cf91cbe274cb1c9521102e1cac27292bd19c533e61ea874d19f23a4c119824125ee083c420914f07861cdc9c791512a0216447ab8d7f22fd33e672f89d30e9a0f540bb8cf90aba36249ce9531229e45fc2ca8f131b0635fc864539d8aba33e472f89d31cd205dc6c4874d07aa20f4a42963907e626f4781939d102220546e0874d19f220f42ae8de70c3a367470d4dc19bb6370430d9643094a5912b21c1771cbe274cb148f132c8638f26e0c3d502ee157437a86ed1f2a3704aea85831ae615f2aead6291e26164caea94ad1f214e7672f89d30e9a20f4a428e69137a33e42ae939d1c46379c30e8d9d1c353d6652c8a630e9a4d441f9883f071a0f54233842b1eb21a2c30d863927913d66235855d1eaa38f47ac857ea6a34b0ca3c9351107e1574672883f245e5454a568f3f24da379c9694ce58c7246741c692dd0cfa3a7c7c98ec7079211a41de86e520d9367637695d51f2a367478954fd8b820f0c3fd94fc9ee7584467c8a47107a4d4ca7f92c3282a3dcc52c90a919ca4df44e994751982400c10792db0c7a4b0c89a919d09be226c2e085e10aba05dc9e2823329961d3ca368f37077a3fe29e2d3c51085400e44d80931bc217042f08a6d14de400c29e9135233a157490092071e9a4b6c9b78841078650cc74884df212612a47a88e891bb6187433e874f0e7e1d2c9ae944899834d4c96194ff282a291c7b98a5921524df44e994751982178466194ac99834d4c70d92c329fe50545238f7314b242a4672937d13a651d466096112c293fe67ca8ff8a78b21043fd86131d224f12b0acde70bc244d48ce855d19863a4cb0a8639223637346f38cc70b8243cc91180970e9e38ac42152239086581ca364dcd90863734988832d244645d44204e2b8c72446c26f85c128ee43d471583b724ce46529bed353258653fca0a8a471ee629648548ce5107a1784b088cf90aba4df49a992c329fe50542f08cc2a6fb4df426f8fdf0c7a342431e84df0bc229b4537853d0aba3784107838d262e210ca3b90f51022205420183cf0e9a4b748ec930d08ce1a2c7c98edf0c3e35c4a2f8e8d20e24a02684ce1b1bce34241048f3f262e4d8c4219477102220543a6838d0bc229b4537853d25ba4c343458f931dbe0f24a2f8e8d08ce4a046b890709fbf4b0c5368a6f200633047ef832d201e44d48ce93fd0466090442093d9053233229ecc2710e7a4f6477b53fda7fa3322838c2cd0ffe41c27efc4df0bc2157411e83d51136501439e8fdf0b824e741f980af2252204440a940304da508c3a7838d0c36119c6d192df0ddd3f7e7ef829919914df6961937d24ae065411e832904da0a646645257a6fa0ca45368cc12586386c8078cc92456015409b9050a79b3a249c74ed9a1ee3d4476c4cc98bc20e343a68ecd0c361874a118cc926c6447a664c4d91ecd33066608cc91c3544be7ca91dca1933e542be51db8b2a3e4c8ed537d8426085470d4f73a6a64b0c0ca8f7326a64b0ca7f941502ee584467c937d1ee64d4c96194ff282a05dc2f08cc32c2233e441e819702fa43242f08cc3032e05f41ec912f0b82291c41e93cd07b215742f085c1031205f40cb8ce71ea6495c6f583bd0b2e441cae88eb71d1a54242bf8f95010e3834945823d1d263c3c6868cdb0286412a9e6cf1b04da4f3476a88411d260f0c02992f723ae4e0c4de8e3f1f4a523a9bec5e1198620f42ae819702fa06342e090c926fa17040c6817d0bc23a4c119824100a621048e080e90e6e0f0c8da959308e24e0ca7a537d84da18e49be91b502fe05f47a992571d460f54a5a50c9a802432292bc63d1ede44bc2ae93c31d46145c2c388030dd2495c8448233228a210a92bc2fb213246544214f73a6a64b0ca7f941502ee584467c8a47107a1d3c7b9874f26a653fca0a92c309be17842ae83f3273a204440a829907aa546c1c684671eaa186c6d1867f0dde1a5c96f4f7393a63dcc4f3887d24ae40244de83d919ce035414c8fef2aa6178414c855d0e9e05f489785a70c72542c88395d11f2a08f47498265007e4aba7f7c5e109be157489785c11fde5302804d353258606349a994ff13a658440bb8f730e9e505496185e119f215748048edb1e9a014c0a381451c36546c31c8ea326ce165c1e68f4a9fdf18e4a8585971fde145ca844fef8c723dbc7f78ecd0c3a589493b4fef8c3618e433e4f4b9d1a0aeab0ace9323493dce9a992c329fe505426f855d0bc25484a8d82990b821d3c67c8a47107a065c0be8f7308fa1204a364f7393d2495c4de80bb1ee618f4132937d2a154f0e31c950aa6fb57447ca91069b9b0ff41fc9310a8db18e48bf55d5a5ee083c31e95d4ac235844a368cf90fce39aca7f8e1b282a397c73489d3137a379c2f1855d26be)) (q (ReplayFast.packedGroup 6 0xc5c14e957aa4835444920500396c2400a7ded4671f7a39ca933d0771bbd58ee5e78bd11bda097c12c963a9c571514b23527593a611644e84eb5907a128475a55298b823914a949274a0074e7480152239526438aae5cba72b95331e1de92e4ac6b58d441e5503a57a4d72b1ac4a12c69383e42187fb0d62383c7ae9502ab431284ad04dcd8e561f2caeb52f58e864bd2847d0c914b220fc4e889bd24b2429c84754ef846609fca7752efa5de309a920d4e52482504a88dc317062a213ab0ac4e50f6d41260ad80512091330e9078f18a8930cb466051e38252478a9aec72b248d3d4670e85e30339424e15e88b10581481e41d8747081648062f1936a9f2f3e5c0cf544f8fb6203c3fb8729289d3b4604a8ed09ff343eca7852278b1a4b54ae6858aa11f20ec4e8908f244d3cde62087871885333616e8ccca99755047d8940e9bf320fc7d4815b1c3a37e4949511f9cd2447c52353c5a9d2438a864ca592191400ea7294131f633ec45ba559dab3a210a9bad3131bb13aee10682e72add34466888ebb1bb5489ea3392271ce5558e2c695652ac550462508842ac6b20f43ed9634a18b3a7c8628f989cd339a4a3c941126ea42a29adc3d526b5330605781c3033952b6a56883ea8eb20ec06183f308e25032896c74322594df684d928321c54bbe977962117ad4b4e41d89d124b2429a917d4792476397a672d0e3247639c28d8c7db23614f26785930e9fd73facaae535b8e9a4d6a7c8c5cd1acd575685490e29dd33ba471e56458c261c94333564387861feca1c4d9d86ea1cac3304dc1955e554272fce5f28f250449ba94e8a19345445319411223e291ca745145aa862102a59c36f1eb9402e7399467148e402ca598a44aa87184c3fd95432289505685b94149b1339b485090bd2c7236229bcc55926f1476e2cb91da9c0b45447025413971e504a9f3cb8f27cd503e5c7940ea1872e349f35335a66a430a9ced33516f549ee93d90c29c5f2acc5654e139c262a7aaedce13154142d670990b4a1af435c54f50a1a1ae2a82736d0d7216949269248e6c9ce349247384e73a4922a72734ce691ce542c673490b09cbf397c7394fff85063ffa83bd0771bb553763b594dca6bf155c9af4dd3865a374a94ccd212531589e9ef96269cb33964850551d914a5472a1fd43f108133ae1068cea9d0b3a1441f4cd199a220fa939c6b324e54a7e3fb929ea85334dca1455ff838657fa989c1fd26254536695914ca603348c980540da81a20ea836c3cd20d9375623f8dd499a7334c41f506f851641ba6acc7d1101e1cbc6ac53739a4a4dca693cd272bb53cd631d8f34a2eb156c8ba53898e8e4af439152478c6e491a97bcf57065a5254a8f823d234954f652d8e131cd62a84a9e8aa72c724bdc9c490bea82b42f4a0a55138c3a544a721c1af1c854ce699c8ad12a7a2a84717947b15264e6a6c4d47b1c5d5056a0a8e2e9aff1f9c7bf50958ca242527abc041024e540610193a8a2a3397c85852f79cbe536c4e94ce39eba3f7284ac389212957de15495f6ac732a9c7f99660aaff205cabf4f0d87b211c478b553da16a2a8485e4f2f8bc23cba84ed09d2a7935a641e8d691e1a4ca46ef55cd907e387470695cca93f07e4a4f512dace244b267cc32d2b853f9e97094991fce3e926c8ce9f2c1239d2947c6630cc23c2c9475019863a4062826c83f05d6041467481cd00ba4132a1fc7fb287d36166c28d910b2158be802804920695216a428844a6a30f543a386ecacdf155c2de966eace359c433e506d8782165c37f906c9eb30f04a1d4d6986ea35a2667cc4118861e241668a6d14de333ca0e8d6d107a14fca59ce8f107d45a68b79168a9ab1a44a6a4f3f9e7e17543fd820105a20b543d387910f5e4beca17837920264a2ca594f3f8402184c3c887af2ba63cfc1e187fb0402184c3d387911eb21fec2b494b29eb315d424f84991d3e54acb08ce892b353cfe1e187fb0af63e4c79f5529902a20447b44f3f8f5e08043c886132ba538e641f9361022e4a4a97ac64d0d6e08cc97a8722998b331465f8e811c71501e2e083c3280d418619482a9061957961749018a75b4eb4af24ce9907e01741758ce8a6f33aa40f593789a8747dc6a1901e9ef720ec20283cf1ef53f4641d87471c154fb66188bc721a22f7491c931927da4a849778fd117ae46a480a50698ede198a6ebc6071bb541fe12d825726c14ce686b8e1324fa42c452c933914893336100832905ad4ed63a787492769334602e8ef299a7045c6698cd1199a0b94ada51f7a3ee112a701c46d0b92380a742ce8511b641faafcc83d1a4a34843ed836f2bf137462ea85bf0345374e14c80af046609e26eacdd51ba637446eb906920c13e262e68f88a5ff3a2c17294769c4b20f43e68e24a33b1cdc99454ada09a38a2a42c2a92cb133ae31e8f6499df33bc67590569ecf13bc27487b69c87047c721511f907e296480593f0a82b4e6ca3d4cd58f96181c66a5465a8ca20faa7fc73d235d4f8e0dd93e2a84f509c73850c586d219826f6cded2379591eb238bcea0df06c419082df20dd430e86190c51f622de29a9cf532b3d3dce7b989d11cbe4d4ca7f94d9282933d6549939aa15339a48544f739ee620f408e8e1b1ee620f467a911f0c723d9c089883ea23f3dcc9a9819325853d9e72f89d31bce4f943f3838d0226) (ReplayFast.packedGroup 6 0x46c441d8d8707e6501a8d8d1450c7233348d886132c5a1f2cb22960f012e4fb4109951eac8b1fec2ab86a70e4a59148c891ed1d3d46c666687fb0aae20f42df86130fb646c441e84a10b7e184c14182331e9e1fec353872525764644afc51b199963a6ca1d55f9abf220f43ed84d5271e3d7497291b0999b2104666959f1076178c1ea820d1d5a4aa442292070e8e102caae937126be20f4329922127f1567e106959f108933364228ccd10820aa46c3962d0c721f2caf1823310761d342f185572402511423484310b8244bc8c44d8790763ab441e93710c7a0854100821307e620f43ed84a10b7e08cc41d85e30aae51142348431085610dc70d965d1b4e19847fc8d86a6e316fc26a94bf01464dc2666c841012e333469c93eda6de211269cc213042a34e4a8f88449a73084c10a8841050621141198f4f1a7133367568557199a18dc9f684010b824b44395935d277616ec3e591db0d6635dca8453ed908a4fb49a5840127da178408b82e51c3a3eac7d48845055233343e596172c1e21041198ead0b56547c9b48d3f2762410ca81534bac1e547c6f3935ea7db20f42df84d52c69585e42282132c2e084c10a8841108a08cc3a18d39907a16fc3ed84a109aa35342ab8e1b1ff234e46b591dd0f2e51b2666c84505ca333441e87cd09aa128492652a9ab862112756cead10764aa431c8ead27da20ec2f183d50e9a155c2e083f3269645242158431086e36442ca8e44a5530fcca03c8410ff620ec2f183d50e9a4804a06842b086210dca7e94071d224aa29f6c817108a080405193709d5b3ab44225165893e459481750d1974e2ebc8688bc31a5a4fb2756c097102e0ccc7568f3f26de4512756c3331d6a025c40b884126e2084cb0b56078b82581c2ab95a11d5a0dd43f990711df651b42a2854310a143465e390d124722e9c6188baf2b9657245e1929526324b8ca3e4eada87210f4756512fa25e4b9a93ac55724e934fe31b8ddd1bd637ce3958e749e6f4bb479b8df31ef9336695e91b31bb541168278ea51c1a387491f5183907a0dcc8c14ee3a5263b8c7459044aa4304040b19292abd757ac81e53f98aae2114119832d0b824b449fc952126be139c6f387611c3641dc7fc8cd8a26b0e0c23591349b832a9c7f98dc0a6e717049b993bb1a7d4f661b893d899f70dd476a86609d5b59a475654c9876e53229cbc7d3272d43fe41e8ddd21fe33ea71ad2ed1e6e38d47ea54e796b22db47f094e6a7cf178c1f994fd2046507a9cbc725272d45a65b094809c1f1a4c34894cf27ed43be42190ef1082184c3fd87250f963d747079168a55318447b851159bb64454954565b87e634ccb2d4f418ec23d027d8d0c31f624f9a92bc9e90902279a96fc4df0fce51da6d1c9d3213d508eb3a902e9993013c79654f396da5444a7953d9890247da684c4df29814a265b18b752511504e7f090e0a9af38f4913526190823a4493054f39fc25392a8bcff3154e519c55794bd1526438a6a4cd492a2d3eee5ac94d31f764f9aa9ed0a119ea39daa28d16528a154a60ac95289fab310462192ed24961e1c8e4550d85be543292ad2e724a939e62cb8e78a8bb4c64639945cabb74ae49ba5201a40220ea673c7cd19cd3da6aec925cac5b0b94666c2a9199934f62df87db0942414a69fcd3f1a7a16ea673c5bf09aa592aa1dd167287647743668f98aac7487c887502ba2223c72930c3bb0d56498267fc7fb0c2645bc39286a722b246448fe4d39907a16fc2508d6b2ae1414e9b28dab2b5d333608b8cccac1b4724813564f9086593c8a255b380fa56ccb069052ab9b58340c25231a4624402ab8c843107a13543e684a12c0255c2b27c1bf02ee041418c88431d6a044cb278f1d290a4444aa44eada3da39d29e2c83d148a3bb49e24cf399e64242917cf4d1c1a145c827531f9c02045cb1a545ba8b623a498f525f8e5653fab2dcd352cb549d68c695089eb71f5c7ad531f9a924c7aa2dcd4928b53e2e71e8f8aaa873fccaa855218abe1394a9053bb8b52211419685ab27762104aa18842a7774eec28d8e1d1e9a211493a811705ca497c1548f2d0bc620ecabd922f0a36387493a93bb022e3d3475685e3107617942ed82e52b9a211442187cb0c720aa492f82330e5634e4100826704d643cc8ed8cff2056558c67395c49a731cac20088450c7257dc16e8817260e4a7ca818d392c5a3da4795522fa45e084c10a900f1c3657b2917c2e5108a55ec0ae8159055208ccafb940505b609eca94d11b274a420a7e5c20d1f9549d62d792749ed31fcc2e08f692a5215f41de849f1d3d49d64218c310f9618e4628884518e64eec7478fe10a36296c93a915114c648bcaed8e1d0b823d3490794770f6e4874338867b22221d8c3b094ad16da49dc0828fd5154e58e40898ff30bc63a9454996071076057c54d957b2b422abc523953d2aa253a486390e3297a5444aa08c2329e61caca818d3906fe19a4307876b29ad53ce5f195ed02fe53cc5ac95d316c2184c3b38b75174e310ca3994132b9557b642282331e3a40a418a83112bda34229fec61b1c793e2e7c58ddea50351cc9f350718e661a3433053bb9d6a210ab16c72b1a7258b49dd55ebac9a43ecaf5545f8e564c363219388a62f1f2c7ae87b69a135644139549f8532527a7efc1ff220937be6ef8def2bbd38ae7159014aaf7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x308c54d8c5129f62d84a408baf178642ec98c93e121ba4bbc7db8ec9200e39ba977cc311892312c6208c43235230d416792eea6fb553468f883d0f9a02541968233234a5124846812b266210e47fc9224ab7b2e9c42092f12b7a2f3c5e892e321ca09749be8fb2aad320f442184a1249944862f29120aa9b55344214de9a4764fc271dd0071c7548de5d79236ac7758ec6f49568a43342b490c4eb1a00e39ba91bd0cf178648e485d92369c0b397c91d8e04a46f436498c9236aa071004a814edba0ba41e41e28ff11e664f441ec83cd1db63d347585299a9ce517686591312472517290cce6f1f6e401a950cc272541436e5b68fe1218d55a65e78bd1237a097c12c9568a7d742945ec93ea9cb72f5c72d50eba1d6311a99bd33721b5411699b8c3aa5434a8461d50bb97922f72867cbc7219d39b673690baa16b42d485d50b7a16e42ea85ece6d217942b663990aca15f31cc857500798e6401a812c3c5204957ae39e83350e2a09ca8b2d1651085512ea2588409dc73f5c7714f779eee57aaab1d5631085517e1fa945e9e433c848224cf399e6211297ac40125e95486a90883eac8b591441f4fbd9cbe3ef2abdc3232af556862e695a09a43348469192189a5334a494c4eaf846e3aba7dfce731f7d3f7e1188fdea11f423c41d52499ce64922a14cd31285132fe65f9312a60319449805359866a4d62920d24129e539ce7348e72ab0b561441e516b8fa645aa8c3c639230e377aa3cc5e307e644d288ad2772229461e74f91869c0b3814a3c5539a04e47246ef554d908a0cb442280a32a9a18f48a2864326dd5536aa687370f9653f4a1990f12cd237fc74f8ddb06da54e28d8d16f23f95536aa691b10c9a100440b872b248e1acc35a8e23262e155c9b9554d81462114420954d065a531aaa6c8451d6a43f4aa695c30c72155c7ee88fb0b824dcc7ae83b71c8a3c147c995d2aa9b21141968eb5009246c4ae1863925be3f743b18761108a2104119954d18464bdc9b19513221206bc7fc8e6b208e52549458ff7076e170496352f7908a3ad497b883aab872104141884504660cd4139874f1fba1e8c3c995c3102a2044b038a5b1ebe54b43a78f5f053a3f748888845108208cc75a90fd1d99581e4228eb521fa581c1ea85e32b862104141884504660cd4139874f1fba1e8c3c9914f0aae444492a8f952b8a544cb34941923da502a766c5e10aae546ca858597079a441ca848e8d0ffe4814706851706220c3c7668f6d0c3e3b7c79c82bb1be23452a89c84504664692b03c8451d6a43f44e991511d6a3a3c531947910820cd441d95c30506211411982730e9e3f743d18793102a204447088fb2c0e3ad497b8844ac0f581c61194949fbb028c7ee884510820cb4a6355c3908a210419a95c29fbb21141968fdc9ebf20ec1ea85e3286a3d7c9ff838d2a253f764228eb521fa3f74523927d1cda46c4aa487e71cd6428485e8a5b1fc22db45f18ba71d6a3a3c6288aa72c723fcc6398c23292a2744a7494671b822abc85f90c71e12488c7ee91b12a921f9c7358eb52b32028c61194951082211411991930092086c2e0883b07aa028c42082831d6a20ec2f18113035e51d480983c52155488e5ac94e724462d84a408bbb21a1488e91194bca92b46c44228c73148e49f485096391cda42f47f08b6d17c62e9c6288bbb292a211497b8eb4a92b2d6486090c71e1252547b98e7716c253cca4090d0a92b525475a5599908a3ad487e80a31fba46c4aa48e8b0fbe1f8c3f38845108208cc7fc8f73174e39ac523927d214258e473b94f31cda42f485f93351e12308c63987f70fe643ec5f182831d6a314413991930e9e5664420823305060a745dd90d129022d845ac80492a1a085c10d82191ed2533c676905d0222591483f90feab3320ec1ea95989fbb46c47ee8815102213543e684a10b7e2114420823305063ad431c8d7f1efe3e3c74594692c9e4d940828841046650247fc9125055a05ec8c991032986337c827815f2b414d969b28f431e16181c88995bb1a7a15f482b83731b8a13fc2a48efb2b8e1cfc6ea5469a36213546bf8f7f1d1618e47c78fdd102a20443e684a10b7e2114420823305063ad42ab80a304e6464c3a7946906e613fc6a88d470a924074715815f06e61fcc77d90fb108208ccb228f6920e138aeadd8f431e16415c2be95c71baa4632a34c5571a7a308c42082832362211411980a304e61d3c26a8f7f1d1618e47c78d7f1fba205440887f328d246c4422884104663fe487d82830b7e155c0518273154e296c85a8ff3217618e47f08c7309aa1f342508be3174e30c475a8e8f18a22eec71588410466464c141821703fe0864a67907919da57641e294c31c8a54bcada4e2b86ea13fc0af8e2b1c1e33d48a889d30226063406d8f2ca8d320ec1ea9598a22716cc88993bca03b20ec1ea901c9ed308647b44cf596b22db45319479214254f467a90bf29ce4f1c93d8bc72a8251a2707cc411886383c83456458222040c9494e2ba02a150c715516996b245a2a03d14f22fd4f9e1878f489b0f1d34342541faa565844a0f50379a9a35ac81b8ddea70b4b949c251b1a3622112666c3bd1c8946c68d890fd199946c641e85bf09aa58d2666cccd06522112a25c6ff0782512ca1f86ad29fd33366668845236220ec6c3962d0f9618e49f34d87908a) (ReplayFast.packedGroup 6 0xa0c119832f26de18e43a68e1b27a2341c3cd914f267245fc87d95b89df3044c09593d09ad745a492051398c7246cca2691391b8e35ac99c85990b2638f48ca87e30fbe3be4381917ca7a3210c41e87d30942493281bcc2324313fc69898ff1206e1a9c9e892d8aa6f43c4a268faca06f40dc7f8832d2a6e590c42153d1aa9a0cbc9e8883d0226520c051832f27a220f4aa68ff1206e54dc98994290e9a3cec76d93132a9a044c0d7932f1e7605fc0be855d24661a9c197925300920f54390925d078657fc6a292bf1e9a38f46789231255e16447498de71f2a376c6b98578aa6f553441e81af02264c4ca9b80a3290608fc997817d24ba53b47a691caa7a34f4442152419776490489893191c0e2ebc90453d1ac863fc61968ff0a3ff47fc8b89038ab0356049a453b790261f8ca124ff1a6263fc442090370e9a55340518233276e4f4442153b7907a394408990fd1cae3b6c2ae817d02fe4a9c92e88431eba1f2c9db923f24623d341fa95fea47f4c4c76d883d0092044c1fa884302fe05f42ae8e1d26260f543a695ff1a8a3d349578de71bb635dc24c923f2c5239e47ca93a2a76f43f4b168e1d07aa19343a687b7276e203c40987210e321f7ca2292bf0ffe47d29e8d54d01464f4475c93131fe240dc9be94831ca201242ae817d02fe387492e92a72b5e3f146f392af1e9a472aad7cedb1c3a58b41ea864d0e9a555c7ae880f10261c8438c8f8f288a4afc3ff91f4a6fb3fc4aa680a327a221041199313206e4df49e8954d01463fc43268841206e4c4c3a6855d2b5e3a9cb1782a9275a13443d687a121f2553498980a31d4e3b6c26892bd265e1f342508eb904660f54146874d1bce3f7c7e2929b0c3e40946a294451ae236147bb50f99c3643e47a695ff2b7e48329d6d31327a2028cad7962f265e40dc9d690f91e9a472a9d6d31307aa3fc442082330b9a4eb29bed08d1ff23d4491283f526f94a9e1db92a6ac070aa4b0c4d718dda1bd47ca8d712c053b6e3a68409071257fab17d31327a2553405195af1d4e3fc40be817f24ba1d34b178edb008241447a683f52bfd3b6e2ae8e1b1bce58dc7e2562fa7a256bc2e6954d01463a9c0be817f24ba1f34250884104664c4c1ea8ff10c9a1d3493f962f06de4eb48288f4d2bfe10143909556a75b05fc2ae8e1b22024eb2ad7d2c51fe146066b5961ea7a3210caa68127022604ac420823301464c4c7f887cd27a2210411983d50aba05fc70d91010b9a4eb29e8d08d1ff24cc421c92249fe30cb405188410466469481b93131fe2553419680a3108208cc8d2908d035e20f42ea812b10863fe493f843924493fc67a888432a9a0cb405188410466469484681af107a3fe47b19224a0bb44048b14f6388364df621594449aaf20f43a68d231a4a0e2426b8d572bfd40de19690369eaf51346ed8d790b215676888959ca06f40dc4215245a41a491281bd0372a9a347cb21883ca06f210caa681c3012a40dc95a8f571d4e347c9625037aa9a070c81b8841024e39f409580950c72347c41e88430f9a4df488882ad1162486c70d8f630346489421c9330a6fb55349be88431a3e20f43e681c3206e21040938e7d02560254989905d108220f41ea8e7d0aba386c2e693aca0bb068c7fc9331087248929d6c83d0f9a1284420927f275a10e474153ad908207849d6905d240a0f147f85229a45238427f8c83d1a9a15fc7f88f331c7a186c9e8537d90824df44215037824605f495a4e419c820dbca264fada1e220f425087fb1f5a40da6e4cf590fb645646b74f5782fa46947ab8e92a2bf20f48b5915f1b92460439c9324a06f20f47e287cd206d4c4e9898842a1873f848614fc39fc25502989d54d262620ec68f96431079482661192189d3b56f4613531390864c4caa6883b012a21040e18e9d0656467c0bf95ef1a3e04a49628ea6a2ff3fc4722859722fd4ce62ea8dc71ad645fa989c32d2a9a20ec04a81c32626210499c8ea7211a048c0bf9352a673553441d8d1f03864c4c99c88410e864cf495a817d02fe4d4a99ec12b0246049c73e8d7ca58b20f43e684a11a4e4b4496284d719b14c4e1969312a4332eec6188bc321764c649f090dd25de4862989d54d1076347c0e1809526263a9c99c864d107a210c3e684a1267a2104119954d1076347c41e88432672482426b84d125a2336299ec72b25a24b1499e8fc49d9330c4a8793e121ba42b473790071f6e31246258c41188646a461a82cf1d914826989954d1076070c95a855d012a3a9c2ea8d1f107a210c3e684a126724cc46a6836f0cb6482487d8fc3205e56bc3b1861b1b624af47985209aa9a20ec68f883d10861f340e1809526263a9c2ea84a12c5e353495a93390c9a5404420828d02fe15743a185d51076025470d910103c24eb49029209078a3b6c9fe8e44a627553441d8d1f025620f442187cd09424932764cc272c42396a6bec83d10861f3425085d5030e4cc46a68ff906de48946be86070c1e342ea268e3d227135f642187cd09424c0c81791110ec61d847ae8d7d2b8a4af41e98eab2b5d425e12b825b109d4ce65f18c2310762104aa6832d17762e9c67c89d31a3e291472f933915a245448508a93273651ec86d8f0910864df4a7390cf247202549b794811d7205dc84b83191a163c72a40cc311cbe4544850939b28f62e9ca738b591086)) (q (ReplayFast.packedGroup 6 0x5f4af78ef91c0244dc5dd8b6d1fc22d645688a4524fa435c85e8e67218e2e9c78481772c7251eca7390cf1d86296c628823322e6308c91c921929022ebc4e891692a5a3b4414e92c303664fc472f92e91e5242226abc8432a9a028c196908d0baa4c4c1ea883d0fa61d342508d571a9a38046608f5123fd355eaa680a3065a423441e884104663fe491293130fa618e46ab8d5b1e7633047a88f629aaf553419682331ff220f425080a3211a17543e9863926261d348d98d5726260f54094812b2b3a4cc4b0c836f1d56342a6abd2b51ea2355ca26953b20a53cee094812b26620dbc98b553ba222458a72fd27d1cbe4fc44e892e92a5a446a781d313108646cc41e87d31df23c0c7e24ef9907a12849264e419fe2390477c87250d4e0cbcaa680a32a76044c75c8f3b1c3a4c4c76d8e570aba450442186390ff61f2c309915b1eba4644a288f98aa773fc4720883d1df24c4c919953b10853ed631c8fb4aa771a9c39286390ff643c4309953b1eba589c8c8944d229a4e5a720c32f2a9a390499e811329054cf677c8719108639044208ef9107a128498983d5065e3fc43a6954d01461c84119908d1ff2175499e8cc1256a3d4476d8d452271390677c871910862eec5d38ff12a9a2b4454981771c82347c4e8915121ae58e4a3d94e71df2204c4079215148e3dcc8b48baf178642ec5dd8ba716da3f845ac954d15a23fcc5498177154e42dc73390c71e12347c4e8915121ae58e4a3d94e7219e06bc0898e8f26260f54420832f18621d34051872104660a0c7289137265e45ec0e2940d14b638d4a7490e31846426c86a8fb321b24394764950f18a24f8417282a92a3a31249e2956f04f242bc1878e491e9231146898c35179e396c61352159fe205dc720855d1082485477c4f7b9ef648a290ac4a1236655340d781131a3e4c4c1ea8813101e0cbc31c874d01461c8438a82331ca24cbc76d92bf281a35143ff92151f2a444415492a719b23f148a68f8f23924652720ce4110854f160bb855d07aa0cbc051872104664cbc90292be9c8320f42508e4117762e9c5b68ff11fc22d64aa68ad11fe62a4c0bb8aa7216e399c8638f09148a49f486b963928f6539c86787d30aba4c4c1ea88411df2204c407832f0c721d3405187190e421c5411993c5258a3be29e2ced1265e27448bd8d45288a4afc72f8a5b0ffe4b0ca74916918462ebc5e190bb21aa48547ca82a918a23b248728fb32136438c9e292eb08ea35ba90ac7d30c72485471e857d0b8e0dd47954e418256210c41e87d30942493277ccef9108546763e9863907863b148ce86bd269942be8578eb09bef4c4c9ad861d107a18e48b587d30e9a37dc9c08e4122bd3be67f887cb1df21fecaa680a3065e18e4989874d07aa50a469b954d02fe05f42ae8b6d1fe23f845ac8ad11fe62a4c19780a328523ae455390b71cce431c77c86130f961fec7f68be30c724c4c3a68bbb1eae3a3c68f81af13a24cbc8a890d72c7251ec9e395412196372435688f724a61fec31c86bb0d86456c6fe910b1f261a2c347868d1d8e53d42bd87ff10023652929cba524a63144879879d04de4594a6a87391fb650fa929cfed24a63dcc6b54dc99df23fc4aa6832f014650a49898f57035e4cbc2ae8639283e458c11991449a6f3304a41908d256a3d447cb883d0baa4ddc8ff8d572a6e44e469b86b91b91494e2ae87fb1fda459c92986130f9618e474d943b0d7613c49935253974a35ac96193f114b61f9c8da93c2a83f3fc4aa680a31d72157430987cb0ff618e48888ec128a21264a0f4f578c724bec41e4fad8aba1fec41e916702fa0f5487880a30c721d349c78fad1c7a377c2ea8e21265e0eec8b194511d2637847ab54299fe23be431c811325f620f277ccef92852210c420954d014605fc0be95ef18a22e9c5b68ff11fc22d64568832f1df23ae47f98a93154e42dc73390c71e122f8c5dd925310825534051817f02fa57bc628855d174e2db47f88fe116b22b441978ef91d723fcc5498aa7216e399c8638f0904662f8c31c93130e9a2eec6788e8f1a3e06bc79d89d1265e454486b963928f6539c8678d0722c656e46b592c327e2476452d4cf19fe21f2c420954d014605fc0be95ef18a215745d38b6d1fc22d64568832f1df23ae47f98a93154e42dc73390c71e124c4c1ea8be30c721d345dd8a4524fa435cb1c947b29ce433c678936f0386274472f92c322d249045e78bd10dbe1b7438493492ad238f43cd9670a6df2eec5d38b6d1fc22d645688ff315262a9c85b8e67218e3c24522927d21ae58e4a3d94e7219e12843e58841014605fc0be95ef18a215741418233065e4dbc5f186390e9a06842ea93d11bc2337c91884cb09a21e6c52d8f2d229e4ce48bf90fb078a356c75790791bb6343c30e8fb90d1650749f892c322d2490480a85472cb948c625087cb249933c698991b319e23c0c7e24cf189421f2c9265253907a291c7b98d1f24fa45a44e890d7175e397cb1c8bc31cee539c86790bb2632381c8be542990860cbcaa680a3211a17549898f51198221041198f971ff23d8c963517d984648628ecd1d9071a1f9c8da86eb1d8e3db26b5cb6d1ad556e61ea8bcf17a21b7c36e8709269238f47c983831b0d341e62886392222308c91c9219175e45a496193f114b61f9c7c253d18baa128442080a30aba) (ReplayFast.packedGroup 6 0x40141568f8aab6f398c785883d09420ab43e583d505d656dcb26965f1f2a36942c5958f1e42460c71e5137a00a20f4156924d0f96553426b836f26623e2c0d050059fe2386c8d39004acbf3834b2f85191f093af66b68ded1d79401667c817d1fe205fc9269375107a513c70d80591bc21f2c4208643262605dc1ea855d0e8e0bac8c59353262a401489b86b50d661c6438d8713257a3d747e287c11fd2369c754914d1b7649e4ab28e3d1bbe163481387ff1002472289bc17726ea3fc40bf817d10824d4c8c5921105260a5c70d9315200a0a0c67c883d289e1f2c321855d262644dc88882f92926387495f87ff1002368478580bf20f1368632183d50e8e3bf4331964d0e2e36848cc8dbd1b0a54e2a49c2f922224014420828319f255347f8924d26ea20f4a2784a11c3601643e5864305d64c4ca4991a10baa02f47858ecf20723ddc947905b1dfa370c7528f011aaa36d479987151e4e54946e79234a343401441e84a110825534a4985d5017a3b3c81c90791d4a0c3c0b48ef4a26f3fc4175954d1082493470d918b24220a4c14b9315200a20f42508059226e1f2c7c594930baa06cc76790391d4a05a48d08ef49f1705dc9ba8ff102fe05f4420935319f220f43e5864326260f542ae87471c3a4afc7ca883d0942173492f932923da47fc7c552bf9c3a0f543a393512b024afc6c191072332367a9bac84319f205f40bf8ff12bb64dd465f924d02ee157498988410ff61a9c6f383d50e8e028c731957d1e16459c0d7932f23de0f0c7a2910b0e2e4ee4abc51678ff648cc35383d50e8e20f47e287cd0942459c9819559205e1d8c6d292e5248a17546a08ddea49b210c089812b107a12843e6924ca96720f498194b32599346e18a90831a363ce267ccff12a9a33e442080a3065a4c4c3a68ea1211a06bc41e916b256a330470e83d5271e09049828d5d2042210a9c7cff12a9a33e4420832d01463a84846916b19824ad470e93130e9a4e3c4219021835e20f43e983d50baa1d348109536a2d73a84aa6832d014642340d7883d1fe2048c0938e93235e0a143e98cf91082175431c812b22d653fc989874d07aa4c146fb935b1aba1aa43378e3d29e246b48a590fb0d7e0dbca268e20a60b0cb440195c5260a44448994ea190860cb47f88ea11d2a18e40bb855d19f2210405193130f961fec309944b1f6a0904a7f915b232a371c99791649f6b55341968ff11d2a18e40bf817d0aba33e442080a326263ed40d791a7265e3a4c82e4fb58ff605dc196883d1f6a12847608fac9d2b462c0be80a3065a32fc74a4ea19fe2462c0bf817d0aba33e442080a3065a0bac9898113024e49c441e8e951d2644040f58e630c7253fc78587d3235a19bc345868f0d1a4d6c40187ff10023e541628ea11ffa448c8c34d41a65e4592810c38906de40846a093309fe3210c7f88e411aae4544b0e87cb0d6e1acc35a954d035e347c31c93130e9a0cb40518e5121fa1c6c389908d1c3a3b6caff93890aba3d741ea8383093239e42528d77232a3e342cb919b1e460aa497d4e798aba3c4c73c9194ac3b4544720961d2625341e624933b986a4cec85751a1a23646826cfc7171b3d4546aa68d571a3e27448a881131d1e3fc431c8fe116b22db45dd931315a22f8c19680a31ca2520c87e8a931c3a15740be817f154e435c7f990bd2cc2399ca3d90c7278e55046838a471ee645a486190cf22fa56e489893191c0e476452d94e921c6426c7d98bb1283e3144af791451085507e1968be3206e210a8bec8431aae553487e8ff10c720cb408994831ca238746838f7322d22db45ac8ad11fe62a9c68f89d122a22a4c86b966128f64f1c8618bbb1fc242f473390c72a82433c8be855d283e458c1199144a3b3157431c874d23b145f60bf817d01460cb45f18841174e57bc5d78c511086308c91c917c9a0f3fc47f08b6d16b255345688d571a3e27448a88a9321ae42f473390c721fa3fcc553966128f64f1caa09313065a044ca41855d1ca23a3c72086391776341cadc90cb233a05fc0be80a3065a2f8c4208ba72bde31447618a5b27e24b0c6b588429a0f3fc43e98fe116da2d64aa68ad11aae347c4e891511526435c85e8e67218e43f47f98aa72cc251ec9e3954126260f541968113290615747288e1d1d1e390431c874d1a0e39347da938f231e38f43ff88011f4e12844214d0782fe05f42ae80a3065a2f8c31c8bbb10822e9caf7823329ce458c8678d0710853e9e7d3908b1dbe13c48a54d579c8220f431c8d571e061ad43598fc526261c6c38991b71a4e4e22781cd571c82587498952fb9f2a15e26abcd57108546767da85cd2339355e6ab883d1fe218e497d4d579c82355c4218f0317762db47f88fe116b255345688a4524fa2a4c86b90bd1cce431c5d38f0902ee58e4a3d94e7219e390441e8841014605fc0be95ef1d86296c628832d17c618e49898ef907064e443488d8727e21b749618bd11ad53be67818bbb16da3fc47f08b592a9a2b44522927d1526435c85e8e67218e2e9c78481772c7251eca7390cf1082028c0bf817d2bde1574196823322e60a0c5f1883d0fa6390431c8ef91c0244dc72f911105f2341c6118a6f25d23bb491c8f6709d652048c489d11bd6165c768829d250639140d990971d5d397eaa680a3107a3fc472087d317c60cb4549884102fe))) (q (q (ReplayFast.packedGroup 6 0x31446bd832d18462a4c7f98aa7174e13b4523908d21ce38c26bdd04d1af62d645dd921917862f8c764945f21ca135c6744dd7907a349c2e6943906ea135c1db8dd7259942061ea85130a1e144476e958f274e1d3cb0c95a91c11557e1ea87cb225247e4b289291221e1e04aaf87851b1e20048fa908110a133a6523908ca09b2104119832d18463fe48f695d10f96314490c8be30c8637ca718d4e31d915306a608e311d6a210aa60c83f09be53044214e31908638c482688411c624f9426f84e509ce33a441d945f19c14136a6d883b29164132a60c5c1298250d49c24ce186320bac11981bf065a483c670933f20324f6c8d74e318f96210411985c12cd2155c7188b59137a42c45498d8d21ae58e48608ff3154e3a3c6288ba709aa137c27284e7148e39ac52d90a9153652ac8718dc1297a49ec5b090031e125084abd883b13a24964a2f909f065a2f8ca698baf29764c647038f049c63536c907883b0532070c78c8e31065a044c31c925f0f6e1ee488887610ec63a2c7fc95c524ee47746be93d91bdd3c166119218aaf716dc9f2957b09ce155cb3487cb0b821ea47ae83b71e0a3914ae985951d3d55ee42084df09ca139cabd82990aae59a411985c1065a483c66186391ff2497c8ee93d9252155ee175957b00ba08cca2f832d03864c8ca788f2d27b709ec9d25473937a447c54d8aaf1c9e2d845ba9473175e4bc4afe949927b557f687395fca97752ec85d54219776433aac1d5831ce9413e827883ea8b73b1452356338e6e1d843b18ddb278258ca827c15b00a2413a698cd2f1a62516ca104fcb841a3f347a4cf491f95423e41d925913a226f454d8e05211d452641d874722914e167a09276acdb0acc15a82d326163b52a92ccd51bb5511e1bc94469eb326f44e892d319c93a06740827f04f1408e1f99022a91311aca4450238bc6408a7adc2951eb5367632187d31b39473608981f900b202d48e653dd87ea4f744285049808e41229d4c13327514dde3e986392435363686b90bca46f2f8c91b523d841a341e05782991e353d6e13d82789de33bc47ad8850a5e730c4a2e54ef815e53baac2c4cb0b9614bcac25427937a509a846c9bd1076274484652d3937a4b4a998cba7266143b687490ed25e5522e31c92de9e6b137c3f38f3521e9509e41d89d124b2509a99bcc27266e522c6835331a9ca51729edd42727b53a1641f87e709963a12762c6130fb63b12a70c32d29c1423692c8faea467308ca2e5499a932495c6f6541396da504a6b1c83f1ac620ea989cc3121b94fa623493e899f30804a5c511fa162447aaa6d54d10894e7e0ad8cc983863322a03c74d280d406614b832720313f0ea888fc29ac33f147c64d7d9afa146428e8d61273d35f628c958ea3d71d241fa91eaa56b3874aae536b8e8e4daa840c5df210137a66f48e68ac1b0f24b064dd19abe1a1a67fcc511f6d5536196954d19fe374495a81c31c3a35f467c931324660f543a380a32906423441e88430ff612843e693310ec248f26e8cd7d19f233fc095811302462244093883d10861f3441e884309421a9c989954d01463a4c8468dd11b1a4ddc7ac91112b8a5494b3693849c9339248575331907a3f1442187cd0942175499891ab289a3d748c04d7daa9a33fc051908d035e20f42ea884104664c4c67c874707aa35f435a86b30e3653c487d8843244a3c8c67f954d01464234420823329e243ec0d7883d108648942ea812b087249fa791ccc11ea23f14791927f29ee587a6bed3132a9a028c67f8d7d1ea2330495a8eb907aa42340d7883d0baa21041198cf90e8e190c3e98f972a9a33fc051908d035e20f47f88d7d0fa64ad40e293131ea2330475c83d5035a06cc2ea8841046633e43a382eb03f2484414995db1bca0abc081905f2c324a2cad8935123fe187cac082bb0582156caf9911b2ad63464421903d245e1d84ad555db90825534051908d035e20f43e985d50466576c6f188431ff252cc32d86071f8a4cc27cbc8431f2e3fe48ff9171257e414c8889618a2e3156c2ac94b30c0e3f146ed836f266156ae7e295aa9afb4c4caa68cff014642340d78841046633e43a3812b1af933fe7f8817d19fe45c4aa68cff035e347c67c93751a361c943538ff102fe4934321931307aa15743a382eb0146469c728932f2a2a44040f58e631e164664ac08803240a0aec1248e0d1e2641aa8b8d1a71d2546668cc91711a92352c8314cff99f24dd468d9313246620f43e987250c86210c67f86131f91346e42188410466028c92693132a9a346c0d7932f1a3e40149ba8ff107aa33e43a38e631e160fd492f902708623bf268dd005055a3fc40f58de7249a1f2c98983d50aba33e43a382eb107a128468d86b51f8a3f1c7a6805100ba56ac6918763260e3834160955726363c2cb2693f706e640ec998932eaaaf379c35a8fc50c861c64aab4fc7a6ea20f492687cb200a3fc467c8d1b262621042ae8de70d6a3f14156864307aa0bac73187190e361c4c78591d11f8e455c9868fc9260e4de4b2695651d1a36bc71e4d1b9fe221048c5921104463fc4420954d2316484414b8cf902fa05fc9269005055a07ac68d82931f163a9c77a9353107a379c1759313226e55bc68b8ef30bd23dea89bd54d249a3e2c75385d5226e40147f88cf90c8605dc2ae93130e8e56dcb1b8f5c9f17) (ReplayFast.packedGroup 6 0x51349a44e6590861f2c894919523da51341b68e652376565c3d68785221d3fee41d89d3288202bc723883f223e2a6ca7d9169175e52ec5e190d527664cda9bfc7cb0c7208cc19683191d2e40ac70482af055a1edc41f930b26fd4cde6189472a76750d496893b319b151ce5f193d5263251cc7be9336a5bb0f543a68639288202bc41f8f5127fe49b43f3838d25ba1874a268ffb1d8d56f661888411846210cade92ef184e392461a90eb188a43a4b2a8f7ca65b4a2c4218c3118a253045d38b6d1fc22b445ac8aa7137a42c47f98e6d1cce431c7848639108208cc1968c231ff22a4c86b963928f6539c996884315a249643a68f650f9618e4057916d1c3a070c41f926d0fce4be41c692dd076e0fbc2ad910c9ecb2db47f08b59154e26f48588ff31cda399c8638f091526435cb1c947b29ce50846288c2310865364847883f14b653ec7ac916921362ebc7d994bb21ce43547648bbb21c94cb641d80af22da070c41f911f265a3dbc7b284e115364f947ae8bbb29f6528c968855b22d2553c91b4dd38c261fec24c849f2c22377aa60c737108637f434586130f9654ac31c915b264e43c4a26934d083a45d68ba8d4aa69b210c3fd83c32699566e39b88430ff6184c3e5915b2c66566c8d853779c025122945d28b1085344641e8d2706ea1f4c688528ba5164ddc19494c125161a9c30987fb2b364b448a293771a9608cc10686130ff61cdc1fa871f1076374c12387cb2052455c88891b0a6ef53049bb92d11a954dde30986430f963e84999840107ea0fec41d92f92c664ddc41f528ba9824a2ca0191751a97184c3fd873707861f2c6a596331e8645bc24c8e9127821b6c993836d1d11500e1949333228a08cc8d7824729e14a2ea60832d25164e9c8a28233235e091c81486391c114a2e945933329820cb48a28233235e091ca78528b907e5304196914522ea58cc11994f1048e0924a2991af1cc64a2c848930a9a970dc46a591f6a9835304a01884104660ca474c517986e245e489596089af720f46bd963ea7cf20f47e2963e9f233e4441e5403a98221046b394c11082083411983292806047c9f3811f108650d41068233065249b4a2f8fcd29e20aa49158311210a0b6488d907b09be536a9f3c83b015e341c9f18f5b25b645b40e493e6a807530442088430f9608cc194883f280620ec7299467148e17342508d310e56190c1fa92a5265235ec7aa95a11b1e3fe481e4d319082530408b820d04660ca47e68d311cc23e32a33cba716b23fcc4de90b1154e39b441f8a5b1bd24284b1c90c11d1e42a4a338dc124f63c24a60811710822eec611832924b259b4321874725a20fd4ae093af0d6633ac56894411cc253ec85189d116c2400ca699421175e52ec5e190d5209d59b641f94c1022e2104106823306523f346988e611f19359e421883d0b9a359c41f84a12c7e08cc1948eb50f5a510441d8d7b2cda40a487d92511bae50e29f3c20d04660ca4a7882a927ce48aa83dd3a71a05500e41f94c11082210c3e5820d04660ca4a2082992b1a4f2ca01864322f24f2c2ab85c11ff259a48ee8e9f20f5500ea60820d108208cc1949402a09f20fc17381171846210c1068233065230c41548f8d15264214b2a94a11c9643949f08e5b2626309c61a8c4b1c9231146208d6d056e413a675ce2329b53e36a7882a92bee0c4484282d9223534c6420823329820ca410694031ca6210c3e585c12b1a155ca6d965b0bc6483c3d9925f1a623fe48ee91fc9ca7045c4218233065244443b087630f5a59dc8158f811cc20c5c18a8fcb28be0db41c48e52ac6b20f41ba85cd2c6a33547e24eeb876e3baa840d3c1076e478271fcddf077a38faa60d4c110854dde19681c3289245b49bb883ca9835304840832d10821f2cb2c91111f195306840932d29824204675963f284e536452d5427a9820cb40899081284e528c7478ba715a22d6455389bd21623fcc7368e671526435cb1c947b24f63c246f48a9b29f6400ca108c2316c233ac969883b24b22744672909b29a62ebca5d90d51e8241342ac8f81236d4cb641f86390fce51dab1fd63f1079509e1968e8f174e2b445ac8aa7137a42c47f98e6d1cce2a4c86b963928f649ec7848de9153653ec801942118462d8467592d3107649644e88ce52136534c5d794bb21aa4ccc8dbcbbb178620ec7f98aa718a22d6490c8ec917c6439432192d1211a4c5c8db8a4699d70cb40e19449015e044c8ea9634a10353044209081107e33aca60832d108208cc5d38ad116b226f48589081223e428485e8e672c7251ec93d8f091fe62a9c41f84e109b6138c6288ff91526308c54d94fb16c2400ca109427065a08cc3e580af0c720674a518e0925f257146f192d10ab60edc1e9932d269e50b42bb54279076509ca2f909b17c6534c91c8baf1e0933ae265883d09b6138ca52883b065a596488882ad055e3824675930b0c8256a49e08ed50bd2067c7c0874f1bc60edc1e894d11dba511c6745081a9824204420832d26fe02cc05a8ce9a2025962840d4c102564204a24883a9af70dd48f08cd51baf0edc7e2508190825304196812b2892420452d82331ff2375c5d394c115a22d6455389bd21623fcc7368e6724b204aca2489d11c0a4284b1c947b24f63c241968a93153653ec801942118462d847ac909b29a62ebca5d90d51d1e)) (q (ReplayFast.packedGroup 6 0x183cb245441a2ae46c29ebd5892ba5418683093d72516210c3d8963e9f5f308c5dd90cb2472210c54989bd18624864a2e8baf1762333c5d38faf2c86291a830d061108651049d9883ea8834f5c945832f28824f5c945832f10864514a428843228a418441d874707ea57049eb928b065e0aa4b0c91bb107e17a4705958f070e129c25492bd234546ee9eb82a920c24a2c197864310861f2c8a2961910760f54968874707ea570439587b10f3a46ec5688b591fe626f48588aa71cda399c4e8883b24b23814850963928f649ec83092d110860fd46a58ba71e124a2c40793d70f4e1ec4154832f0c86047c3e58e61228a3c7418b83151776308cae0872b04663d245498ff92caa423c89490cb29f64e9c5b0900314b644c477290d529a62ebc5e1904f148e128499495052b4146ee11991db24e646ec7fc944d1bb647b424c946d077a15e2772d2d31fe620ec92c89d115a226f484d8a9319c941864de90b127ae418454990d715a2047ca24911f282a2d649cd947b24f64a2c1978ee5265a53ec5b0939d299602bc8b681c91fe62a9c85c81ab03622f8c4218c23228a08cc91e8b6d22d23f847d882a9284257145dd87a724721ebc8ac92dd174e274c5d794bb17864cda830d06125164f5c3d387af023e2b441978e611f962a4c99691591d313f2e8a28842a0c3536441f4e9996b226f485889d11076496470290a1217a399c9cd947b24f62e9c78482331846210c5f1928b065e3a6415494f120c22a9ca7d8f1d06222eec7f994d920060c5c52d90cf1f964b4c7ac923922d2426c7628fb329762f0c87295fd2632309c82293132b794f5e9eb925110863e44b1f9377107d494641d93d7107a50f4420928b065e210cb1f87a5107a210c25082330b9a53c47fc9251258e0edc7c1532986ea17349948e3ea7af4f5c42193b3107e044ca24955ea7af210c8a28c232abe3f846288ad125160cbc5ac89bd21624f5c0578aa722da3fcc0e181bb039239b488f8e6721425984549947b153649eca7d8b61273a550487788430e6e45d431c88432b2a37f487893270d160db420e944d269943be5d39323846653c41888bbb18622f8c5ac9003284248e490c8baf22d24c8c13d82431efa2f3ca2e555faabe210c87793b3107d43be0898ad116b226f4858955f0c7243bc945832f0e5620ec1198a931b1a399c86b908f1fc651ec93d88431ff21f2c611925913a23f8462887191cba46cc5dd8aa729f63fcca6c92d123b62d8452d959b273a3d645d395412136400ca699421175e52ec5e190d51d924394a508a47212a51347c4555faabe2b445ac89bd2162210c8a2928b065e2a4c6c68e6721ae423c7f1947b24f6308c5f1883b24b227447f08c510226397455394fb1fe653645b08a5b273a3d64aa0909b29a63eeca10923924322ebc5d88ba728b65282aafd4d9107d456642187cb0ff64562acdc6a72b3534ee69d9310a25320ec945832f29463d44894955f0b2a47f272ed6591cba3ae28acc7370c264c9c8ac9453277e574c1b68daf1ba553162e0883b298a0fccb2096729d8b26f45d78bb1174e3ecc762909b148e39c296ac3cd0b2e4b52830c30f062a4182a45cf5523ed59063458e9f1eaa59027c1c83d1a4e3e0a945c32d251558563b19614a517210c9458f91291653042e095e31a114a5e5dd945ca5174a2ca609297174e20fc4218eb51d1e1f2c31c89bd2162296c6f490a1217a45141198c23291617047f08b6d16b230c415482e5290a155c7fc94f11e3a2eec55396392ba22a4c1878311062e3fcc8f690c11b9a2a6c73a8e9f218e2f8c6e08aaf117a574c78494e72312183ca10925728f2531491c89d319a6429cb1090e3226252f498c916927c22ebc9898bc325e24bbc6138e49186a311462082b71c72483c9ea529790861fec94b515b907e26f48588a5b1bd22a4c54d548ba5165304421948b228a08cc7fc9297174e53c4188830f1862308c5dd8c5125333ad441f8113241e2db47f08b59137a42c452d8de9214242f4549939b2182431c7848a9b1ff23a3c3e586390aae59a48f68dcd1d3e39d45f195d30e7a22f43078273231253147d2829d052a51e49f181c31efa274c42790a705c252ac7d595432c424a6294bc8430f9618e42e0873721e24a5c309915b1bfe58449de95191f313bae41e85cd06ea1cac77583c3282e34429cfc113273d43be3958843108243bc1b68e2ca9830cb442194c11f2220fcb1f8ad1107a38046608fbd1d8a21041198e9926fd3ef6421928b107a3b145d389bd2162291473490a113a23e4452d92d31f7a3f8ca3d94e7107653ec8b48baf10864a2c41e8ec510822e9c5b68fe116b226f48588a451cd2428485e8e67218e3c24a108c23297643546bd8d670e5631445f19218a65b26f454d908f2882447aa60d4c110820cb4421932d290a4dfa996d32d023e53045d3928b16da3f845688b59154e26f48588ff31cda399c8638f09108208cc1968c23108653c41548bbb06222a4c78e95c521ae0c5cb1c947b29ce50847fd8ff9023e4b7461883d524b22e9c5b68fe115a22d6455389bd21623fcc7368e67218e3c2454990d72c7251eca7394211776047c42187cb0c72308ca6c908f107e296ca7d8e611eb24b4c8b4909b175e3ecca5d8bc321ca4354a8793e1262656f45f1872b07ea49ccae093b723b639942ea926f1db6) (ReplayFast.packedGroup 6 0x58e48608d07211e370493d8f09154e2abc7f98f11297a400ca10923916c2210c41f87cb1d1e296c41d82330aba30c49878f0b1c323d340288ebb0f4e59dc3d687ab0f2e1d8ca128ad12ba63e0484d911d29a6376c5d783b729764c649f090dd22ae1cec9e595890e9e5634722515796b2455c8a18d6d148e312484691cf1c913aee70c8f4d108a40340be817f2022210444d81772c0a45746ec8233261e3c2c6f3883f1d760b6416d884305ce1f2c683883b07aa3f342ae964d2be23e049a191f90e761ccc9e5874f1c3e406c2f6843308d611a421496751c8a377c3bf918ca3f340342ae8841108a226c0bb88432c0a08cc0be817f2022341c41d8fcd107e0b9c08f87cb1d760b6c16c915d1bb24c3caf88f0b2c9a386402881eb07aa47e4a9293f7212638347e0858b0b2a46528e7d0e71d7957c6785883f07aa1264af891cf210648143fb8317062a3afcabb8e0d2bf64c1c2c585ed0f664f5a70cc845201a05f40bf90111082226cb02915d1bb208cc9878f0b107e3aec16c82db023e210c3e58fcd1c320db4323865f0e7a3b54af4818b1de605649d2911b21113866422900d02fa05fc8088841113605dcb02915d1bb208cc9878f0b03d620fc75d82d905b6047c42182e70f96341c41d83d51f9a2f8c611855d1c321e9cb3b87ab0f2e3d743b1942515a2574c1db91e10e7a1cec76a95e92b12062c9138ef3274a48128f0cba716b226f4858900d152636340bb90d72c7243048478dc124f63c244208aa7155e3fcc78894bd2006508491c8c3116c2426ca698baf29764c649f090dd107e3a3c52d883b07aa226c2ae91f923c2487c5238c43211a3124afe8c2726753866806817d02fe404444d817722ba3764119930f1e1607ac6f3883f1d760b6416d811f10860b9c3e58d0710760f547e6855d2c9a386441f95f1240a420c7908159223538666ed8f81076e487c70c873d1daa57a40c595291de5487e41f9525244e3c842cb8159243e446c79c5525907e200c90282c5061e4fdc75f95e0a2bb20fc75d82d905b60b9c683883b07aa08cc7e6811f016a016498a81371de63c8475f830f24095816422900d02ee05f40bf9011108658148ae92d110821f2caa9c72b286a554c6f080550156475ca9255539cfa37646f3930f2aa64c428aed2d1201a157441d83d50bd23c5c8ae864324da50d47aa8d059eba41dab02c84505522104422900d107e226c0be817f2022047c42187cb0c9a581468281c300ba334409b92b12aaa3762682d00d02fa05fc80888430f964b446828f5d046637849e48fa09a0b40340bb883b07aa0fd4ae0883f113619340be817f2022047c42182e70f964b44395855d1a0a40340bb883b07aa1d1c41f864d10860b9c3e58059241620ec1fa872b108640340be817f2022403444d855d046602d47ca93a123da369ca45520ba416535a682ce7d1bb2379c9878d0523a23c2c7d0964d1bb636bcaf88e3d240a4d242c595e11c1a4fdc16055539e163e829e4d3c91bb1482e307920b2ba5535e806855d07ea57041ea94d6a15f42b47db90af2aa638ea788ca5b107e20ec92c8f58abab3a3caea548d9c46190c3e588170e5652347889316aaab0bac73181eb1e16555281bd4bb28424c647039036aaab5554ae95299866202bc78d4f9b8fb6181c7cd558d8866406ab31c3f52b821cac3219328a3cb0edc22653e9a7d24622806d00d10895226a44883aa51704ac089963ea27b0ef4234913ca3f30dc48fc8cd51f0141867fc91dca01b210c8a28233201a4184945832f23ca210c81490fb2cc547968888843228a08cc80690610b824a2c19787cb1ff2155c8f2500da01a5634119906110863ad494592990f3a1e9c3d7879111c2205c2ab832f05523fe478e9669221e200c18b94c51d3e3dbc9808f6d2ba620fc7a68607022e0b9405795ed245e3c849839196ab1b4514421500da01a20ec14c9299041a4a2c3d387af0f22418442185c1065e4514ac682331ff24f2cb349178a01b4a6494587a720c2210c19783f3241e40348a290fb046653c2aa2c5c12a8a20f469390811ad14a6694c8233277e4a2c197954922223a5aaa4d28b20c24efc94c88431d6a08cc47085c1065e55246bf8e8b107e596418c82af055a3fe4082900f0c72210c3e590612cb651e4887500f9076073480794ad00a633a403e94df0aae573294cd14510854efe83093bf1d6a210a8bcd179221d4efe94590610b7216bc2ab8815102217041978843277e210c945832f21f61fec420823329e14efe9df8113023a066408d883f1d264a6488887a30f26421440191072992497c84c9146a533210c4708d7ea77f308c421928b20c216e42d78557102a204462885c1065e4efc88887a30f2630c45dd920f228a5864119902b220e40a418a831129921cdc92f9099174e4f0c94c53bf90864a2c83088e11afe418494585b9277e08cc42187cb18463fcc4de90b1154e39b440b8c510b820cbc5ac883f14b6456c6f48aaf241e42847179551218249ec8fe883b13a618e49f18a932cd245648878ba724ae45e478490a719ca57aca5e829d264553263e591791bbe369c307836d0cce53247ae500da77e08cc8fec8430f96596c8fe873d26b251e488751fdacb6210c3e585c12a8a18e48fe53bf9086170442083c30e6e4efc806943f286e3b4a9f4c3bd27d1443e421910f1bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x31449619169175e40da847d08f201a2114421855d2766561c41f85d5015e3cf2847cd3518a240447f08b6d15a22d644de90b1201a21145498d8d1cce431c0bb90d72c7251ec9e3954110862e9ca738ff3154e226c41d89d129b2423c788883f14b653ec84d8e8f22d23ecc5d790e729764d5c8088fe116da2b445ac89bd216240344228a931b1a399c863817721ae58e4a3d93c72a82210c5d394e72842308c86a92591fe62a9c44d9663148e4294764535797c640da69ad0111fc22db45688b59137a42c480688451526363473390c702ee435cb1c947b278e55044219145174e539ca1087cb18463fcc553817d02fe226c2ae811f26523dcc8b48baf2976435469a823321e64d5c0579299280a2eec76a8e47053a0a045e195d724ca175479e81a101ba274c6189472a6af34d4808884510864514119900d113605fc0be90f326ae2b440bb89bd21622a4c86b963928f62e9ca7393291ee645a45d794bb17c64c647f08b6d16b2363473390c7278e5504a108c2321aa291c7f98aa710762744a6c9259294220fc52d90e72bfa3a3c8528c27208a4c4c9778e49227a34b480a90eca27b1f2c31c8e75117a3b548c49595a6665222932c3bd24c934d68068845108615749d99587107e175469a80af1e7934d6806855d202221140bb95870ba617249d9883f1b9a0f3469a86390e5656543a1883b07ea4edc89e95e71dce3d3434787df1f721b9417294d6a6531f2c31c900d108a05f40bf889b0aba17348799329015e33ec7c98ccd1d3d4ca680688450b9a4514119889b26ae0dd43e5863910764ca476a933329124fa2ac3c7cb0c721cac6e691db1999575641f8a5b2ba944fe97192f09be718dc6f9543d907a20fc7478a5b107649644e88a4715a226f4549909ca65318e43e983750cc21a449945615879244f2808d00d2022226c4225011a022585441e943d10760a64b0a83c3201a15744229011107a05dc960817d02fe44fc999943d10761734ac383750e6e3bac3e98f532a623e8c9c18f19107e561470a93ef09963b8496a847b0ff21fd44008ef0a0232114806889b2022210c8a288452c2a40348c591c32866352a808d01121522114acd8d07228a210a683d00d2316226cb0a83c30e6e341c119883b07aa17a48a983812936569aacdd59b2c2942a685490112c2a4034421884511360f0c2ae87fb286a45148858d071d2220ec98e926d1d1142a6acd9614a02340348088177108940465ac883f137a42c452d8de9201a5854808884525862d8456890a12c7251ec9ce8ff315262a9c74788432c86291c85490e321363eeca6990bd1cce49eca65889b18a248f45f191451fda341c41d89d124b23eba91ed59b2c294046806855d2c2a2114195817f02fa40441548843228a08ccacd923d22ba20ec70d83d52636091413793332596352aacdc64325a2566ab0ad615201a226c4225615908a58548eb96051082403496d8d06ac2b5364b02d1d72c0a585480688451082551441d8d07a316341aaa2d00d07e606548c58ed52a8958168eb9605107e210442282332c2a2f8c4de90b114b637a485090bd18a22e9c8068b59032a064c0c6817702fe05f48c5915b235e2a4c55396391b823d4c8e18f1b1f9a2eec55782811e223fcc860927b10761d3c14b94bd1e12178c1ea90032aba3cb40ae81592c763df461192f2ac2b475cb02884325a2190c40b87cb2c2a540c692948caaa74b4440b8ceb1a564b4440b840119d634949c451d7a3ae4034422817d02fe2104aa98f5329b1554e8eb94d91086403442292d123ae05f40bf884123161f2caa94d05a86a34128ebd00d108a21040be817f23ae3d4caaa930f1085555641f91d7015e211479e8841201a05f40bf8f530c86210c3e5883f0226462c02e81c32aaa3cb49d48e1aa3af475cb028ad1201a21140bb89bd21622a4c86b963928f62d645d3883f14b637a4961900316c23fcc5538f112136534c5d794bb1b1a399c93d8f092842474c5f193191c0e31444218c232431474e9878842a3af20fc568900d108a05dc4de90b11526435cb1c947b16b22e9c52d8de92586400c5b08ff3154e3c4484d94d31b1a399c93d8f092c0a31448eb8ba7175e52eca108be32632381c4218c232431475e41d83f52b82403442281772c0a190c395918b108208cc41f8ad1137a42c454990d72c7251ec5ac8ba714b637a4961900316c23fcc5538f112136534c5d794bb24b227446c68e6724f63c24a10817f18a2210c61190d505d6475c8c58233107e044c0be817f031602d4134930b10861f2c41d874707ea4b44321872b07aa20fc175910123a607ac9b495e11f563c2c8e88ddd2ac23e846f58f4d1fd63d748d89343203617b4b2687f70fe636e28ebd1d71c3644048e98f0b2286291ca5090e71c61475e3e583f52b824b44321872b201a15746f0805923ae3bf48fb8cd51b4e19846ed94d71eaa38f440087ff23da12943fb876f1b7e41527a9cf531a0d5816b0288451082210c41e87db2c7e17341ba900d02fa05fc808889b0aba1ecc3d087b1261e48f441d8d7b284a1cec3998ed526664c2c6f393e7076e113472292c1231a45dc7aa530f8e564b44b1a5605908a40340be817f2022226c42096051a0e536442282a9201a21140bf817d1082226c0bb90112c0a45746ec8de717c6308c5d38b59137a42c45498d8d21ae) (ReplayFast.packedGroup 6 0x44c5dd962d25a253bc5b682330c7217040e18fd91ff24f8c842961920c2308c18b90312cde13942738e23257a379c30e8dd9225a42440818e8b02624a4a671c83f25a24fec40b9011222a09fc4228233265618e42e0883d26121f3425084d519c63d7490e90351c4a0aa4100812906f23324a9095012cd255c487d961303c24da4a57538b97c6332ca708fd318a2080c0ff8bbb152659a414e82952c2643ec8f6938b1a52584c6118311061e42c441f8a5b1bd242849cd8a9b1c362db490790bd03864e7c7478113274a4f8c7968f7d109e035406580db05c2279c4e992431f5659148538aa71b8246f46ec94ab21c642fc99094bd21b6092ca888fc3266134a641e93092ae234a47ae566fa22a2114808906f0802205c41f91210c72070cb3794bf1e6e42ba818c72f0f9240c2b05c84522b62abc7f989bd107e2a4caea94bd20224454995920f102e155c5dd96692c5a3a3c9cf92d1080253bc5b682330c72070c52d817f2c163fe49ca8c2323da42bca5f85ab09ca139c7ae90771bbe3e9489a8da2a97f20fc0898e8f1fe6170452d89bd25fe52fc7d589d31fce427a857cc5127f62e9c9688817224230c49448baf29762f0c86a90d9215e31249f0935d0e5651fc94f8e4b0bb61f7cb234f059bc63d740bd8ff92ae140066188b6325123ec4a10945d24723fb48008f04a6570cb4422553389961f342e6943525a254cc99592f907fe0dac95585092c954a8e6118ec8a0fb20fc265849d20fa14b470e916d1c493b5e154922ca3e321043fd86af23e156b639383c3258e56b4a1b8ed6a22b45144215121902a44829efd3df2229452699591492546499a662c0b31989437e41f82eb21be4ad47d55309907a17349844cc9907e059c6644d618f9a3582702ce05223d48b60fd922c9f872db47e1530989ae4c22870caa71fe64382890c74b22414046808900d02ee2112808d011228a210a808c845201a226c8069011261e4c7c736951b0c723dbc42184df0c72157479a8d7f0f960edcb348e9f29ba574a736d30f1cda3ad4421535d8802205c9af86b326b9430631c868f0fbe3db2736c83f1d1e40447f08b591fe626f48588aa71cda20fc52d8de9214258e4860900d108a54f493d8b6d278e5504987931f0c7250cc5d394e72842210c6188c2318a215746e685952352410ca468be3247243648578c4927c24c64a5d8baf22d23dcca8b837519ce4b4c6c095090bc6274c8539499252d3736987931f10861f2c808863918463f845ac8ff3137a42c45538e6d107e296c6f490a12c72430480688452a7a49ec5b693c72a823144b348e9f1b9a39d4a9395d317c622f45d3860f2312539c7d294792842274c91c90a72a2e45a45d79218a867210ca19963322b15236968948d1a4a336298fc639108a4c3c194931f29b2546c119900d108659a46f982150426386a6f9c7cb1be54c7e98788431d6a2114987931f201937ce6f99582a63f210c2ae8195031a05fc0be85c124ca20fc98f86390f960aa411990f323c63bfc16d95d723b647748218e4521f63e541db908325ce0c5418b883b2ada3d6c6f393612c7a376a987d00d108a05dc9878595113615746c6883d06ea17343e992c1093638dca218d75076e597441f8e011f8a5424b2b8de71c3a3cb470d8cdf19ba3b54b1a88429b1b4c3c806855d202221146c691b5108617742f584a70fce18e42ca91ed0f961fdc3f98edf1eda574c282876f20a936368088fe116da2b445ac89bd216240344228a931b1a399c863817721ae58e4a3d93c72a8220fc52d8de9258645a45b08fb110865084611855d261e3c7c5d38baf297643548f691a91fe62a9c44d8c3121b23e7c8088fe116da2b445ac89bd216240344228a931b1a399c863817721ae58e4a3d93c72a8220fc52d8de9258645a45b08fb110864514a108c230aba4c3c78f8ba7175e52ec86a91a9186243648f690fb0466044c7478ff3154e05f40bf889b21e657dc17282a9177648145e18ebd17c64b447d991ed21f63c7c2ca92c102720f141ba872b1dfa3e6c7858fc520f256841318d8125193ece52395d521363ecc872950f27c231247248c45186a309c72d8bcf17a24b8c70b95df1076274492c93ea9d7b4044422900d107e26f48588a5b1bd24b0c8b4855d02ee4c3c4218f1f174e2ebc5e18fe116da2b445ac8a931b1a399c86390d72c7251ec9e3954116c23ec4a108c23297643548d490d9022616546978ff3154e226c98c93e11892392475e8c451bf23a7461a4f9f98a242b473790071f6e31249f0931917c64b447cf8a472baa426c7d990e729c63b227cfc7f30fee1f2c31c8f9f1b3a3e6c3b58e871f8a204cad085431dbd3a769698e9ca61f210c806855d0c721f2c98787fb285e549cae8842d20d94c3e42190111fc22db45688b59137a42c480688451526363473390c702ee435cb1c947b278e550444d8ba729ce4c3c8088fe116da2b445ac89bd216240344228a931b1a399c863817721ae58e4a3d93c72a82210c5d394e72842308c44d855d1a6a31448478be324724ca493285cd1ee645a45d79218a65340447f08b6d15a22d644de90b1201a21145498d8d1cce431c0bb90d72c7251ec9e3954110862e9ca7394211846423c5f192391a6a31443e58639113639d445e921923122ebc7b7916922b653ea987c83d148a4c3c9948e6917c6)) (q (ReplayFast.packedGroup 6 0x52eca1090e52a1e381c95152b3907a513e995883b212a3d7425085cd0f9a19341fa944f19b24acc82984d108de1fcc7c793dca5db20ec976924b23ce585493285df0ba63b9aaa9d2d110760f549db864d0e920fd440b85c10bc6554c7fb91272ca23c1c39793869e3f1a9c3fd8f1f1d22477cb0a924ea3e347c44228233137a42c499589d11076496470290a11526211494e92f515a2505452d90a720163f8ca3d90db295620f4b218ba71e1247c47f98a452492393ca79942125a24c247ae84a10b9a1f346288ff9258e36ac81e83bd25ca55d47008ec8a95721148f88233137a42c499589d11076496470290a114b6429c8058fe3217a20fc7478a932956550c85f90db23e24a7408992d7174e3c247f9884525ea2b4472794f328424b441ea93b707ea1d24a448c511ff23b2452390950f9a50e46ac85cd09423d746d5903d077a377c8dc87810f0a51348fa92730b0a5112764cbbb108a308c4de932b13a220ec92c8e0514b6429c80594ab15a2393c41f8b6d213a4a245d794bb1786435476490e52826552e55383191b5a4eac679954aa5eb4b44326883b102e33ac97a85e30aae3fdc35991191ff247aa96bd32b10760f549db83f50e92522432688450e4e4b5c9fd90f10d4e0f0c3fd880f0466528c0598e03016a4404ae293810de6127c37e86c90df249aca1154a3a5a20674a518edb1b654a761968844a47752ac91d9248a3e34cac41d83f50e925224420872723e215743fd8f1f0d4e4a728f8c845265620ec1fa87490c9a21041968727291220fc8f883c30ff6590c41e81132aa61a9c8329341253a56b48f685d5289a3b6c0d24dfb8fca37ea995d32b10854b1e7fc92c6a6572114995938b202244549d9817d02fe4974a70532ba7161f9c9959115108a404471294ef274e18e47c29115271653bc9d38ad11fe626f48588e25223e42849958845202241bc8b694a90376072455396391b1251ec5498a9b29f64cd4a858be31996527c1198c5117762db47e18fd32a220a5406e80cd18463df44e989e728c640027c2c83d26123e1431c943525a23d84b018e849f0b332c1198f851ff2599c7ae4e858fce3a14956907d1eba376aa85d3b3271553be9c587e72656445442290110aae4b6ca70823304fe53bc31e96691ff24c948f6950a9bb741dc6ed8ddf079a49ca712d38b0fce4cac88a8845038638940e1938b0fce4cac88a8845202241bc089916d0b82155c2f0966925b6483c8908ccb293e18e49f1823304fe4b7ca788ff91fa64c942dc8811061e47b414e82952b22213c6fa82e11dde187430d8ddf230a354c9808d4f23ca4c42777ceef0cfa3e1c7a6851702aa041493a4e25907a1f3426593090b9a128471285030a16141c8cf87e7202259a496d9573241e527c30d8639046609fca9f519fa74e18e40ce919f024e048c3dd8e7d0ec23d74a78944d19ed45b69d3916cace34c247ae883d0b9a499425087cd23da580481e961f1bbe4b9430e87a12ce14e2e057938b107e070c9959115108a40446609011108a4454995883f038602bc8ea86392716486c7f9932b107e070c05791d5108a445431c901129de09fc119938b273e5004089916d2a6a44042ae817d1c3649740f08fdf26d24c9496882791eb6187c14e8ee32b6a37a440788130e421c5438c8f3104c247ec722943708923ba46db8dd09bd326f4858883f14b637a4850884522b63f8c057938b03864cac8b68e7720224454a778ad1294a3624a7d93351f86044c5dd939f046618e4a9a94012202386c7ef827f264a05f492e8f5b04f20a747718fab237a432c83791bf1efa4da46f38b6d2a222a9c5498f3d2c5a57545238d61026a3f143b18f5d06ea3cb4a58949cabab211488a8233265618e4808827f264a3b8ca778b6d137a575484d8b6325123ec48088845222a4cac41f8113177658b46288e8f273e53bc0e18a5b18623eacada91bd25c244c47db89bd175e2ec45d394130d4e4b644e94fb79786392c70390d9215a39bc8038fb71892308c9f0521ba5a220f49848f5d0f9a128490d8719198e15749329203024e014ca808f2d06f249fc81c84d12111480e0bf855d107a386c8808de71fbe376c901861f229a3cc46ef8db11b52593290dc83d09421f3498492d11eba20fc0e180af23aa2114808921b242e51242ae926527ce014ca808f2d1c520de470690391d5242229f3c8451c36379c9f34cc1a9c2080c0ff8e1b198245b4938883d2612378c3e68f5d198f20f425081c3015e47541198ff919824b1c6d5903d0256331a844c54f0a8e499a771c61f107e044c0e1888b05723b8c9d29088a71721148089115265653bc119920f0b8230c44de8ff30aae4e2c2ab8845222a08cc41f920f0b824cac8088ce32802370418c81772b6633a26e0c9bd216220fc52d8de9214258e455393fb174e4b4440b8557108a404488a932b29de18e485e962d22b6370485f90db1e12582c523966b27324fcc9dd876127bd582e8088845222a4cac41f920f102e155c0898bbb22b62abc54994012c5a4e7c9fd8ba725a23fcca778b6d04fe08cc31c85c1137a5754a5e94f32842582c8808fd902fa062470d925d1bce07849b48e811eb6388c14e92ff2b6a33b467790fb274a308c82091ed206259ba7ecc845107e4044a00960b2202456c5578ff3137a2a4caea94bd222a4cac90788170aae) (ReplayFast.packedGroup 6 0x2eeca0750b1937a42c4995883b24b2274470290a1239a291473990bd20de55fc568947b217e4c249688f5d094217347f987cd14b620fc3a383f507aa404485988451a864ae47528ff5186207e413f82332bca3cdc5499643177648ec5d38e4f266a4b1c0bb817f02fa386c55392712616335c98a8f1106f2426caee9039273a3f1426894e50ca641dc7849575213a5184a5d8bc31c9620ec8d48d6d1eaa351c80f4e4b9c96381c86c90ad1cde401c8678c2327c14b1eb2184a10b9a08cc79b930925a23d7441d957f0f9a1d1c1fa83d529e23fe49638311061e3564b0f9601260640f41e28d9b0d663c2c6cc92e5055e415c37686f502564c2c386825910023d44681884f1bea409a725c83b0e8e0fd472594891bd937d66fa91f4a39b4cac41d883f20de42cc7528d4307ea17349689011108a4ae411991cd2c2643ec42187cd0942570484a8cd91eba1564829506fa65620ec1ea9011216621146a192b91d4a20f483794a703f208cc3a78293052e52e46629333016a4c2c96793a72c26386c880883f2c320bac9d281031e424ad47eb506fa0de210c6a18ea5108a4b44995883b07aa3c5c23683f50bd259446fd8d2124d208cc3a394352622525c7ae8d05257a3d5471e91b5094e127c7fc94f125924e24407967520aa41cca7c8d990ffe1bb2837c8451a8608cc995883b0e8e0fd44de90b124b2274470290a1148e39cc808883d20de0f5485992b91d4a3fd485e8c31107e296c1758e8f022647347df90df2c26386cb108a9321f63fccaa18e591086308c85f933526be2b44a1e939d1776596455395e521964274af092812262435486c90ad1cde401c86793e11c962f0ca3092d7174d57960e28317052e5792b2cd659055e45529afd2d11076178c9af8557240e59a46958d250ec2194c8f692669e6f0ef4932855d258d4a5691c90d92529350e8a288429d4b0cb442255e1907e0bac995883b07ea310462191a90f123d54813901f1c3a17b42ef8f4d2bc23a946b681591a861cbc79b5621907e20ecb1091bd1a5e57849718e1d08e2409a971d2e31bda39ec82450b3a656536442290b30466429c194901104fe0804154932b107620fcb16883d276a210c84a94110b9a590c1ea8d9b0aba05f473f90a72166211411982a9265620ec8088201065220fcb16883d108609fc9da909528220f546cd855d25a21934b388f9524e63e0a73fce7f26664c2ca448de7220a078430f8fe3076e4b04a1c8e831f2a41627f1d32b1f0620ea6cdc83d0b9a210c9638ff92c320ef41db8f5d2606587c6cc8d9b0dd942ce99594d9214e20fc4208845202258b441e96431085429e99594d9214d44fe8989295a15a4c6473793e1219e401a85dcbc321764c649f09313215a39bc80390cf19fe4a5489f8d92a29349a48a4883aa13b396484e8b63216533fe6258cfea19f312467f539d96c64e72856cc5121595506aa090cea81f503c8674f099e12433a865d541219539ce7398fe29a0b525c682560dac1a20ea76bc32b1dad4d562f09354a6d74dac41d4dfb902637ea853d32b13a220ec92c89bd14b6429c41f8845202247c47f9832d219a2a4c91d8e4f297a2b4467285c1241e0fcc81185e30aae58ac5538389063205dc8908233297236b499f8cf324ba210c88890fb1e0a47b4a438fe52c02291a890d121108543368f88c51219a26f4858932b13a220ec92c8e052142296c853900b1fc63fcc549923b2aa242f49db8fc30e9a21148f8832d17c631446189011241e51e41f990230bc6155cb158389218608cca5c81ff0406584c87d88431846492c8f68fe5202a2eeca2e94f3174e37fc9e650c3a65621148908842a19b210c80890cd108a08cc56889bd21624cac4e8883b24b238148508a5b214e402c7f18ff3152648ecaa890bd276e3f0c3a6832d17c620fc5b68c3121862eeca10855d02fe05f40bb925d154e52e47ac9333016a4c2c84d94892202078483392890c3e40dc5d38fed26b620049769232a06f26f4858932b13a220ec92c8e05214242f4853900b1fc64edc7e18baf206d50865dd89bd21624cac4e8883b24b238148508a5b214e402c7f18ff3152648ecaa890bd276e3f0c8619421108a2b443a6832d107e2db46189011184648e490c928b174e3fb4b21945d107a291ca1e8c41188646a4667811325120b3c3c48bb11f3a3d5487094f52b2a4eaa945c84504660cb456889bd2656274441d925914b6429c41f8b6d175e4a24945909b2a963392866c841174a3fb442189bd21624cac4e8883b24b238148508a5b214e402c7f18ff3152648ecaa890bd276e3f0ca7990cd108a0cb45f18b6d2c8650f49449240a477381452d90a7201648ec41f512190760fccb15838907aa178cb289121108243dc2ab9479241e17041e1874d21e21feca7e945519d63f9474884991022186c30893410b023dc41208ee91abe1cf49ac8686a1872db44de90b113a220ec92c8e052142296c853900b1fc62b44a3d951129e6430c5d392892c8650f29dbd0bf21b547c6421932b10760fd43a4948923e215749db92d125664cac41d83f50e9252248f8855d108a314444d8177154e2db44de90b113a2496470290a114b6429c8058fe31cee2abc7f98a93107e3d64a5e90bd217e436c7e193b71e3e2e9ca79955315a2426c9448baf25a23a3c5dd90e52826513c52350e59786))) (q (q (ReplayFast.packedGroup 6 0x21149d980a32c46531a908c0a3108a08cc908874f27664d4c41d94c72c7e553441f80491dae4ae495b92cf1c653d7642187cb1eba34ea7fcc8450466210c7fc954d107e58fc9aa80a322761f2c9d994c70c8637ec141883b1a42393c71395a3256e562c9b591a31e3a40ac3ff8e092ca61c54407960d2521405eaa6883f286a3ffa9d9d54d107e4ecc80b951b0c72553480b883f276617842ab88451c8608cc26f87e71ef243c44215017ac7e2114721823d047e4b3c11988412a9a20fc9d984df0fce06bc05190171c3a20ec328838d28ca12a476c4e43aa9a20fc9d984df108a1f9cb1f81af1c864e34a8d883b264a52da721c0a30c72553441f93b309be21143f3963f035e390c9e98841297638742ab85e11ef2210c878c84121e21fec93093109c3b20fc26f87e702ee52dc0d4883b1c3a0e34a32874d27fe43dc8f48d631a0218746b285b50b4a4d8c6b9940f0b0152ee72193d31082028c31c954d107e4ecc26f87e72c7e047c0c781930aae17847bc94bb28b2200ca7892d521f63a7c7b5940727864f3c7a6874f213240b477b83d91e5e3a22a5dd54d107e1f9c9d984df108a0c64a2c53258326047c26f87e7063251629e9c6392a9a20fc9d984df108a1f9cb1f81af05064f4c99294bb1d4652dc2ab93c30b2e0f3496a9457108657147ca817d02fe43cc96f8f7f0b72169c3b08e4524264e4c21c94309d4720fc26f87e710763a8ca3293ff2bc6101caa384031af23b2aa5dc283264a2114aa6883f2766137c3f3963f023e064ca5d855727864b544019458a977137c3f388431efe0c648154e43a766553496d883ea767210caa6883f2c7e06bc9d984e30146211472194bb046618e442087fb1ede43c49308e549c87210c72188412a9a20fcb1f81af2766138c0518845297618e487887fb210e3952721c84305064c94aa6883f2c7e06bc72193b309c6028c42294bb0c72586c78687e72786165c883950910021ffc28690c11eda1a34a0d53b3aa9a211441f963f035e028c9d98233047e08f486992cf2a2a52ec4218de11082553441f90f10ff6384431c90879ede49829d9c8452a9a20fc3f3945710864ecc8a25311908220fc3f386130ff64c449e7838b0d163a7c84394f5220e3dc46cb88010ffe1cd476f53b3a766028c31c8e43108a553441f87e705064c948b191c71fe615740be817f236a57bc9e18597220e0f3440087ff1f2a1bac36f95cf0d0e210c87a868d0d1e51dc6ad94eb24253fce5688e43154e3fccaa68a591526384cb30947b216a42fc86d884527664f4c051883f1fc22eec3f38b6d2c7e06bc7a3925b034651648148d1d24ba0c446118b59186253645688a591526384cb30947b22e62f8ca9680dd0376274c7be93c6a9b3536441f51c7a2c62b447218aa71fe6553452c8a931c265984a3d90b5217e436c0518639107e3f849d98be3177621145b6963f1c3a17a49aa91c713a646948648b592a224714940954110863f84898954d107e50d43e5931928c22e9c360952b1d11458e5688e43154e3fccaa68a591526384cb30947b216a42fc86d93b322e621149e98fe117c62eec0518639107e1f9c5b6963f035e458c5688e43154e3fccaa68a591526384cb30947b216a42fc86d80a30c7220fc7f093b317c62eec4228b6d2c7e38742f49355238e274c2ae91a521922d64a8891c5250255044218fe122624c64a308ba70c261fecad2873723da541c9435163a2c61574a388f4724b6068c8149117039249741888c232a5a03740dd8b5913a63df461893c7a1924f1a98cd54d107e30c498c8e071ede2f0c80a8d33184642ea80ad01525e2308c9508d93262642b292ed25d00920a1493294d8a767553441f93b31085588eaa6883f2766210a721c8452a9a20fcb1f80a302ee390cb11913b24b63a4c41f87e70632516288bc83f10760e343a6911707963dd4a914ea3907e20ec2f38d629ed718e441f87e71ed63a8a95bc4050e424ada727cd210d6a1acc9888842ac7f210caa6883d107e132cb1f4e9782ee3a5a786c55d0b62520a7b8c84107821bfc7b84e27a57220ec02481af051a4b3c0368e271e1a030a932c06d1c4e0324061541ba8364992a5dd61b297543268648ad11c9e2a4c79255678ff61c943099566a97746d40cf5131a26252ec7f69010a15b42b467f8eb0a81f1fec42153c7a78e47149409541281e48e45d390d91fda44faa07d461281e52ec94a5011974e5182995d32b1076211480890b31d4a350c154955b245a20f4b2192b919f2529c11980b50e9e0f5470d884328224c246cd564390863a944228d43055221048599011245a590c41e555b9086404485988452ab64cac7528d43055248b441d83f51fa20e1c41e85e925a21734a1a8f5d268a4522aadc843202242cc6a18ea5108a0aa441f955b03f641bc0be92b902fe478c985821f1d65556e995883b1a86404475290b3108a0aa441f955b20de1d1c1ea883d28224c241198d9aa0df350c8088ea521662114154883f2ab620f442096431085350e752901121664cac41d88451a864ae483794b920de4cac8588f17108542c68588842a973529c0fc82330e9e52e499980b526164e9cb09883f21f6210c175810328721f341de83b7212a52241108f5d2ac6424a78bc83b07aa3c5c23683f50bd259446fd8d2125a250d4a998f5d2292203cb3a937aa81f) (ReplayFast.packedGroup 3 0x21140bb8e970d5223dc7e79101287e3b046f08dca9d2f531c42088430ff64ecc05192db235e211474b91111d8233f424c8ffeaa37546ca1a90171d12191c86252dbac7e553496d883ea98f58fc05193b3108a531caa692db107d58fe4219145108a4eccb1f918b02fe05f4b1188430ff6028caa6883f298e4d4c35395670e4a190c30987cb107634842f483d5078646d490892850db558fe4219145108a58fc0d780a324b652440d194831e8e588c42187fb2766553441f8283298e1c9432186130f9651bca7882491cc64b4486992651a423d747fc510190861f2c30987fb1d2e4444760910128821264a3556239082)) (q (ReplayFast.packedGroup 1 0x21149d98233228a210a9d9d3b301464b6c8d78285298e210442187cb29fe553441f963f2896546c42180a327664b6c8d78285298e512c42087fb29fe) (ReplayFast.packedGroup 0 0x26564ecc1968844a767))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400080a00000a000002000000000000090084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400080a00000a000002000000000000090084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400080a00000a000002000000000000090084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 100, 103, 157, 181, 183, 205, 207, 215, 230, 235, 242] 0x408400080a00000a000002000000000000090084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
