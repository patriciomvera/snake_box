import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1762d459893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224447889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee19c23827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca38c62865)) (.fork (leaf 0x11419b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1141bf)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xda1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x15229c52889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a29451825) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a2544681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239452865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x102131) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2d452895)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x110a1f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5b036)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xee1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac71863)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023c460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc59897)) (.fork (leaf 0x1021842f821) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda19416825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c6588f)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44a835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5602c)) (.fork (leaf 0x1722a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea35462895)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd219c32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10d18f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10316d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bd)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x19a2344580d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239471865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x105147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c470881)) (.fork (leaf 0x10e1a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2b44888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c159) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1141df)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d452835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1b434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1622a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1b43584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1762dc59833)) (.fork (leaf 0xc217c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16228448889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c668c9)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2b44680d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1be17c2781f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x1a626c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10f1bd)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1a432825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6704e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e29c4b837)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10614b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xee1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11318f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021e42c839) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c64859)) (.fork (leaf 0x16625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17a2744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62f45d89b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b23544a855)) (.fork (leaf 0x10e18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x10c15f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1161bd)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xda19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1722844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10f1d3)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39471865)) (.fork (leaf 0x10f19b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc562088b5a817702ec5ac864f16bd0c4e2958b608623239c4a1430f863a0c5c0c6430d96b6068c17f88f913090c2e2348471010e124c0d0430996ae066c27e81e2859f0c9c167416d93ee05b44fe430796b22c4441f43058336120a100c20116ad0bfe4c8898b03450bee2ae852685e3158458a8b5885a7281c16942db87fa0f8c16ac3a1074606320b8c17113be0b4e50581a285a32d5c55387c0859f0c840c642cd8aba157c42242cb829e05440d042c7961a2bf429742c5935626bc0c842c393062d6a0b8cb5d13b605c44ef42c187320e540c642bf8e9215745ac42bd873e0e740c642bb86fe0e140d042b99ffe403a0fcc1f91c990ac60fc8e4a855f07e472442a783f2391a151c1f91c89074e0e98d628543074c6b0429783a6357a141c1d31ab909fe0e98d5a833f067c6aa4279833e354a13bc19f1aa109d60cf8d4e84e7067c6a641d783ae34da138c1d71a6909a60eb8d3284cf075c698426583ae34ba131c00b1a4d095610a8cce84a708546664251842a332a127c215199109260ef8cac83eb07d464e424583ea326a0fbc1f7191d08660fb8c8c83b731fc10c81db18e108f610c8c6c845f2d3c2f8422b969a0bfa114c3f507c5089e5ab87c717de1f1210bc7050e0e2db20fec14716a507e672080011c8507ce426884f10a2214c0d1899f13462db20f1c1fd16ad07766528ca7016718d40598b5c83b319345af41d79a5606a4696419f9a92352c0cec19d0e96067c5ac419d833a2d5a0e9cd57035a356209bcd171a2a33a45cf412799fe049c680400b8016344467f8d0103a2002c10982151a2204dc65f8ccf19c2002c10a81df1a2204dc6898cf719f233a466e8ccd044e32f20e8ccd3173a335209bcd0119fe32d45c98cb6801708a409b821519a2084c66181f9196607d465181d703a607640ee81e303a2002c806900b1865002e0058c4083a3074462741e383c631620eec1dd18cd07660ec8c7683a7074c64341d783e6325209bc2150426077c0fa81f719ca339c6698cd5199e32fc6608cb5196e32bc64e8c8f026e076c0eb8c6f18e231ac62f80f718b904de63f8c7918f604dc10b4229842a084c0ef8cfb19fa33a41128ce1199e3304113ccad194a2e3c653422599d2334c5cc8cd48433086462d81a518b908660eb8c5e842f1b645a94215998a06ac663421383be07e465841df842608540ef81db03ae32046418c7b18de31c46358c5f01e6317210ac1f71921084e0fa8c9e83f307e40fb81f3192507e60fa8ca083ef32240018c8a83eb325c0d38c9883e7074c0ef8c8483a707640e98c7483b307740ec8c6483bb078c0ee8c5683c7078c0f9900b201230c20f9c00b187d078e0e88c4c83bf074c0ed8c7283a707640e98c6283b307740ec8c5483bb07740ef9009200e30ba0efc00b187907760e88c4a83b7074c0eb8c6083a707640e98c5283b307640ed9007200a30b20edc00b187507660e88c4883af074c62881d703b2400c8008c2883b3002c61b41d783a231120e9c1d303ae40148018c2a83af002c61c41d3988e07465a68c4280172d2461a400980122f8c00541cf80122f8400541cb80122f7c00541b180122f7400541af80122f4c005400780122efc0054005800a2df400341ad800a2dec00341ab800a2de40034003800a2ddc003400180022dd400141a980022dcc00141a780022dc400141a580022dbc00141a3969e2d2c5b441a1969a2d245b3419196962d3c5b2418d96922d345b1417d80162ce400441799666002a0bbca69001505d6533800a82e7244c00341719222001a0b7c90f000d05b6485800682d72424003416991ae000a0b3c8d500050596468800282c7233400541579192002a0a0c761000d04fe3ae800682771d6c00341358eae001a098c755000d04be3a98006825b1d4400341298cc6001a092c661000d047e32f8006823b196c003411b8cae001a08cc655000d045e3298006822b194400341118c1e001a087c60d000d04263058006820f182400341058c0a001a081c603000d0406300800681fb17fc00340fb8bfa001a07cc5ab000503de2d4800281e7169c00140f1800e169400240ef800e168c00240ed800e168400240e7800e167c00240d7800e167400240d5800e166c00240d38006165400040d18006164c00040cf8006164400040cd8006163c00040cb8006163400040c98006162c00040c78afe0022062c5670011030e28880088183109c00440bf862a001205ec313000902e6187800481630c3400240af86160012054c307000902661828004812f0b440004095859a0002049c2cb000102461638008811f0b14004408b83620012044c1af0009021e0d68004810b06a40024083834a0012040c1a3000901fe0d0800480fb05e4000407b82ee000203cc175000101de06b800480eb034c002407381a20012034c0cf0009015e0668004808f032c002404381920012020c0c7000900f606280048073025400040378126000201ac08f000100ce04480048063021c002402f80720002016c037000100ae01a8000805300c40004027805e0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d72214c1af085116fe0d3809a8b7b069401d420384062d5a2ddc1ad036507fe0ff8b5683df07bc5aa45b783d22d52046c003011907960f28b548b6707ac5aa41ed83da2d522d8c1a90e4d0b2600382c886e70dcc5ad437b86f62d6a1b8c37116b516be4fe8b5e8b4b27dc5af4145828a2d4a0a1c14316a514a62948b608b0f1bb45a9449f834e187224cc6f116a509a63738b5284a31ba45a941f78dd62d4a004c0090b0d074624c849f16d5014e0298b5481c309a40708d1f026e345468b8d210dfa34046828cef03ee334c33a8cd481c316941288d0119fe07441288cff0b4a03840fb8cf119ae093c2ad81dd048a08642be823d18d22e0c63541d199d233bc0e881f681c3334c0708cd48b5b3c1c22a8f0883cf079c5aa45ab81d603a40c64401880228d41f24437886e06320a4c14916a516a60d289210bc616c22bec57d18f909461288d0886db0db47eb45a786da3f522d2c2511a1507760ee8ca88ab7156c65c45a39f62142c7d944f58a0a13d45b5408b8312022c12f45a19d660e1c75a459f9bd621546f6459d9e0e2834784459b9bd6216c6f645998fc208840d180050341165e71382b71c4916566fc8dfb1bd637b46ef8bbd1bad164e75989931d69164641f8b588b1f0f845cb83ea8b1b066c245458b85aa14ca2c4c06d0bd22d4a296c2ff0a5a068a102c20516ad161615b88ad115e2d5c5a9850900d6078a2c1c199032e2d644568b568aff0f9c5e383e089d72d6c18c841109d5140e174854f08d1104e5048a0516d90ee64d689b105f70bec5b0437785ca124c236430796b2192c183436f8a0606e426642b786de0adc45a8b5686df22dc5a943658822104c5a982638c961b9a129c3b916c1092602281e6844b04140878940842b0ef45068b5c84270ddc5ad41df8f0a1e1c0c841d7834a16c20e9c7810ef206420cfc36f06ca0f82093c91f1592252a091ceb307263ad2005c57f0b06074c0cf81f51a8e075c12982490016077c10982151a4e34546948cd3044a048c66a8d17194e1a0a091ccad1982049c66a8cd31a2e345465a8cb702461b2c5a94127999e32f46668ce319ee049c686424984923374131813719e5094e131813704a633dc687800b1a51160e2b08d708aff360c6ba42718ac235ba0fac2710afe094468781f504a633e22bfcd2504a2342467f8d011a46345c5d08d1484a307d467a8cf3044a07de0ed8cd883eb076c1248cde83b709442bf858303ea07dc2be81da8b070774655457f8ab632ea2bec57f0afa2d4c63c85e918f515fe5ad857f0afa2d4c63d85e718f115fe5ab8c7b00e231e22becc7900da31ea2b8ce33000e38d22b7ce6d000a39ba2b5ce7b0ad639ec1988e7c8ad72d6c4918e7c8ad315a45a98f41082e3d0a2b4cf4107863d0a2a2cfa715a63ea21b6c36d1fa615147e8436d86da2d822b3cfef039e3fc212acff700123fe2129c24919c609542ad8213197d0926129856703ba09222b3c55b197915866b287891acd157e5af855f1cc20bf472f455f96b6397c47f8e6084df09bc5ac42939bd60a4c6f6455b996a02ec65b45579a2a345c2a8c7190e26068a2a6cead1d823b0c7598eb51d4e2f2c74e452d91da252a291ca4114762db2290c54515e214c228bc851109e0bfa28ac001063e0b8416b4513923e14465648abe82232d5c3e0812f0222068a287c9d916b904be5ab8481025e1f02280cb5711721d2424044ff8442079227cc03d0086096a279c07700e6096a278c52d16c113be5a9867b09db22cc37344eb96b60aec0d0805d0639138e5388a730321137e5a986eb0962136637b81a289a704840288b54809b0b2c0d0804d02411346496892f032101be06f8b5280db01bc0368b56899f135c21a8468899310bc23584c1892612540d044bb889611240c644b987862d4a25bc99d134e068a259cb5d13be305c4f044b196a61bac08b86e6895f020c0458488895b276c5ae427d84fa0682254ca23144a068a251c25b1716097a24ec187069112063de8b5688ef12540c3846e88cb12345d6848680df01bc2f58b5a88c71c6c38e8b6c810302040d0436d9fa23f4c1b68aff16b9117e42e885716d9115650e8a17034511462a783ac889f21845b6403f807e2d5221fc9fb16bd0dd61ba8b5a884f36846db44259bd60a046f6442397da1bc20a5c14b16a510864f18b5c877710b41dd441f94022fdc4ff441d8e9220fa204cb57040e2eb41004407869a25121efcfbb03623ef21edc4330a6105360a68b5287b3068c47689e2828f2d4c5c8814683b30f945e683e0817702ec0ec8b5287a73b5c77643cf9e9e06bc7a843c59fba0f121e6ca5716bd0f2e4248b58879310cc29443c7936a26ec1f0435b86b63f9a1e2c35b1fc90e361c68b5c878729745af43c1885a0e421ddc5410a610ee62988bb90a4d0ece3768beb0ddd0eae4b3895b12890ea62a382310a590e9e2a3852c87232d842ae8326871b0ec45e183b286f33e2c24b8f8c86db3f442a88fd286d725444b0894486d3250c60d894086b73f840e58fe286a30d445a9435996a61a5435486ec86af304444043518dce2fe4374434194720d02103c20716ad0d364c6898f16d9049609281a2869311b45e1846e864f2d8411883268683290c5248b5d072e0f8a195cb5b12fe306c4be417182e22d72193c5430a5d0c765ad831d178a0dd218ec37916b5) (ReplayFast.packedGroup 6 0x170437b86c48e470b4c0d188ed0bad1c865a986f50c82161a38fc5470a511c7626b836e8e232d744798b0b09591c36323849e8e170b840c6470981c603940c6470581c61c0e072869e8de308ec11c867e8b6f2d542db8ba503dd19f617f885d0cf91bbe11b82350cfd1bb631f86f50de51bae5aa84dd03161bac0df81e68dd72d5426e818b05c21b940f346e98b72075a373c77b0eee0642372c1bd03191b7e2c085c502d6044236ec431085e0632223ca79088e2d8236dc17f032e170a21bcb55041a013c0f44435886a10da36cc18b09ce0ba42818bd508cd1b5e02280e5036e16f21ddc3bb16c11b4e5b08547046e13c2367cb5d0a8e02941d643a987522d82366c8af16b11b2e11d823903191ae65b08543046a14a2352c2e30b991a7e222844303191a765aa84e703161a560f28bb103cd1a46104820d03411a3605683ac8d172d54027820d0b651a0633b849e8cff0cd419b818c8cfb0d3442b82fe8c2f23ec2f746158522095a153cf631e6e0a9a309cf0d1e4118462af8efc8c1f3b8477e460d9dc23bda305ceb91d9d09161228ea28c133a3475145719d1a3aa22b5c5710ad5181e6f88e048c0b37c470545fb8a8a376a2cccdc51bb5165e6e28de0861f0c3c6db426584ca364a2becd791b2515ee1328d8c8adf35e46c645698ad215bc30b8f648ad315a47b7456f8ade0a9c30a8f388adf159c3098f228acf159c3088f0e8acf157c3078ef88abf157c3068ee28abf0a8c3058ed0854709d42cb8eba84eb09142b78ea4848b157c12282750546395a2afc55f1d1d09162b282450c1238722b2c5610c0e381a2b0c55b0c0a37ca2adc5450afa37722a2c5450ace371a2a2c30f0ac236e2187c27f0ab6368a13fc26504fe363a132c27304ca35ea01dc00f001a0694031830f007512e60d38a5e87bf1f6410d859886072b9c2fd42ef8aca0c0a13cc57b05dd076e0ed82788433076c68282190a8a3472139c1db04e612e4683436d87be0db230fc3df0c3d186e30d861e8cd73e1c7cc46659f123e5a331cf871f2d19867b58f7a8cbf3dac7bc465d9e5a0ac232dcf051e3519667818f1a8caf3c1478c46559e063c62329ced71ddd194676c8eec8c9f3abc762464d9d623b1231eceb11d8d18ee14b8e9883f338440fc46399c2607e231bcde91bf918d66f38dfc8c5737a46ff46239b7e3742005c00b1b5d0a860058dac84f3341413941db84f2076c66d427999ae33c212acfe904a909c67f48fec81c303846cb423d81c23652005c0e1001636620fac23d1af903863118271054209e407081f51a89188e11e8d808c4308f46bf42559fd609521adcfdf06b50db67e7836c8c3f3f341b645a79f96169a30ecfc90b4d0f7e7d283de8c373e8c1ef441b9f42106a30ccf9f08350f0e7ce83c28ad3185c7b042b19e7e0ac2157cf3d055d0f3e79d83cf0ad23d221e7c3cf1ead185e30a86171e6a15a47a24617879e3d4a30acf1f0c273c2c308cef50c1f3b7c306cecd0c173adc2cbcea10adf157c74542979cba0a5a141ce5b050509de72c82768ad7395413a455f854615ac2b78e530abe398a2b7c56f1ce115ae2b58e7e83f3388c0fc42679c42099a127ce1f049d15c670d82448547182415185711c32165c71445718ae238da304ce030c0f37bc302cdd90afb370c2b3cdb50ac3367c2adcd8b04ff09946bb42739a360862132c5450ab609fc1398d3d1a3209922adc5611ad1151668184b999ae33b20eecc6b03b90ae663481dc84ab0ae412a85671fe9095612a8ffc85730ae425c85671fe512e612a8ffa87bf0f7c7dc85451f5d0f7e1ef8fc28837106c7db85451f59106e1ef8fc087870f0c7da85451f550f0e1ef8fbe85630ac42b48f4c85630f3c7ad42af855e15a47a542af879e3d62153c2a70ad23d1a153c3cf1ea90a5e14b82a70abe39aa153c56f1cf10a5e2b58e8685070a0c14b855f1cd10a5e2b78e76850715ac742427784ee0a0c2af8e66850715bc73a42778ad63a0a13ac27504ee157c73242778ade39ca13ac56b1d0107e60fc82750b2e38c213ac5711c7d099e15882670b2e38ba133c5711c79093e157824f0b2e38b2127c5711c75091615382450b2e38aa122c5711c7108f611e829701c2350413b423d8ac235b210cc219050609d41338d3e843315846b541dd849e156c0ee8245043208f42be41a787862d4c20d8b5b14b22d7a0cac9271256247c18a83e082f706a40e0819502f5026e0d380a10135105e30284170971181651383e68c0706a4218818102f50f6e5b0854107b513fe5aa804f09fd127624a849c85af0004170842f05ad06be0d78a1f14d914be5278a5914ae01bc1f4406580c22d5c031806516b62b8c3de41eb9a2e345437e41b38d822fc43634187835a12540c98209030e06ca0f4cb5503d22e8c0f5452b96c214bc5e8852a828f051c0a5416d82da2d7a06cc1ab01b118063e08b568bff14bc5b045278a4e2d82298c53116c117f64238b588bf3210c5ac45f7908a2d622fac84116b117ce00388ce8be31f145ab43ad875a2d722f7c00111c117b60d88aee8397072c58e45eb800a24622c0c97d16b5073e0e785808bd306ac33245d793c22d722eac9ff16bd174e4fc8b5e8ba328045af45cf93ba2d722e6c00105ad172e4ef8b5c8b8f261c5ad45c593022d6a2e1c1a902f50ebe1d78b5c87630ec45ae43b5876a))) (q (q (ReplayFast.packedGroup 6 0x223e5ac87fd02620492446c9b3136e0642444c5830b09166e6f58ded0b3621945b64885873a0b7c18b817283a3054c0aa81d1059516566fd85951baa377a1d9c3b316a521fe2a587990345036e06d80dd031921de4238f748227044c0868258828b18bc0d1408182862e540a2403183da00c40404873915e1642438c88b0c661afa408c81100060682102c05d0295080e5ab8203170e0812437c17f10db0a6c12c486b91fa120a1c7c38f16d501060fe8041028521a65ad85931d79086e6cd8d9d043608840d044d98dea13622c4c15302aa2daa05fc0bf03410f265b08541079101c6038858916b5219e03a805704ad21765b088670896217425d486796c2151c2ff8531046a0af242ec2bd0da50bf647f82fd16b5216e2a383ac90472d5c0c9820904051fd633a88808fe72d7457e87f48f1f2d6c56e898f0585173e5ae87f30b9d1d4e334888083eb1ef46c48b5716aa35d410881f51b22369215cc2b90f1d168e15c87528ad3208c2d187bd03ba1e242b48f7e8cbb208c32e42a78b46208c15343c385720f0a1e7c823079d18863de86208ad71e242b542778f1209da2b0c7bd03ba158470542838f120a0a31dc7890c7521363de81f484cb07743de826481c31ef4070455f83ba1e243de855f1ded09d63de878903ba09d2122c1dd0f7a1e2412245fb8f7a07742fd455b8f7a07742ad42a383ba1ef43c482a31d9d15ee0ee87bd0af515963de81dd0ac9212e0ee87bd0ac23812187c7bd03ba0c3a13fc7bd03ba09fa139c7bd03ba09ca09bc7bd03ba04da2a2c7bd03ba15146f046238016188a308c7bd0f120774308461b8572186a1b6c2b906d9187e15c861e88370ae420d461985721862330c5a30cc1197e2d1865e855f208c15742b190463cbc15848498b463d9a423c5a31ed12116337867103210bae47a82eb16b9210e0cc85c28063079c01881ec9083068426082e508d51e0633387810dd120fe2128df8907b2b045638b6c90772d4c07385d909bd20e62e78c130b9520de27e819703c51a765aa805105361a7241acdeb052237b2419c31f064a0632418c643087d0e365ae83f9071920be68b86fd1a2919b66698cd50cd90e0e7c588111f190e061c0838316d520b615d82f706f51f2e2a787ca90573a7c5ad8ec11d8620a62d08ea7104f3a2474848259d7a3afc2d08e890c11207e48d892103211f961f5874b06521c223c6c577164a2d82150c91f157d08f60d38a4f03b1002e3de82a1047a361c3aa881f001508f611e800a8eab08446b945a39eba111c7af42b98b462d6c7d987550fc907760ee85c905711e263c4878d16b9208e7998f311491207e0fa80e08e471c8c5ae481d89f6133240dc2ff096e0c7240ccb55008a135c40ac18b03cd204e5ab87470fb217c202cc059007e16f2408caa31542068a39bc73716b1203e0318808901b2c4458a8530901301142de42518202042412840f781ee03cc13447fd8b0e03f4134473f96b218fc39f47f793362b0c4a547f596ba23d431984ac8fe72fc421047f1816618cc1c647ef96a6068c2ed84de8fdb2d6c5ab8ae30bca074c36f47eb96a61bd431f85868fd313f426647ab95921eaa3f3c9491296172456981e68fcb2b8c5ab47e395a625123e9c2e302e51f465ad8ae30bca16020b7c94502de250a0b9c2f90b9905ae0b9816b087d1c0602485bc820f043c08386bc86a32d4c32583508dff1c0437f8b6c8f9f0bfc0d188ef12951f361c481a08f9702b43ce47c79f023e3a2a5cdeb10be37b210cc54b039d076e7728efb1e2104de0ed81370431116e22d848a8f8b3a4475347c39f162a8c7c642119b3608446ce47c196aa0684348804b0b6d1efe5ad899102d91ef669d818f1a71121e2438bc509151eee7b88f808f5b218c0d142ed96ba23d45a482ec8f572b4c3cb8b548f53366c3f08d9c8f4f1d645a947a59b8237223d0cb5716b21d1c2f8813f07951e7e5ab8b590e8e17f409f85f08f3b062c12c479b8a8614ca0d7c11f10b20d340d78b6c8f3337ac4318dec89533c1c2548f088f2f062c23741318bee04c42c8479591ce17ba286c50d16ad1716197832903190b0e5ad85c518320b0a3c9c5db0b891e466cd87d91b391e3e7be83790cc63e0c7c987528f1b393c1758e508ba317445af478b85c606323c4ce4f11ea3942247c491091d0c1e588864b060e04c42fb4771909a1dc23bac8f3024d1dce27185128ee3214c5b6476f9dfe3c523b6cf151e511dae07380d5020604423b4c41116a51d9e03386d68ecb041407d82508ba317443b1c2d30b5d030e0618b6a8ec32d6c17f81a311f2171a2e8cb5f17ee190c2e8475f87f20f8a0b6c16d16b51d767ba875b9f063e4a3acc4110b1d1d5e10a81a08eab3ec42868fb28ea7186c30c835b0c3a09c41e28254891f123c5b547518206043c128474f91f623a453885ee8e9b21440d1474b87ce2f241f147439b92377a0b6c16d18322d6c2ee8ae305851d064a28c13128d05b65ad85dd15c61712092cb5f16a6192c2d7816d024a161a39fc8510bed1cf617f81a311de049a39dc48f09ee122a39bc8510c8617da39acb5314ae1cd22e8cb5f05a6068c47c85d08e6b2d4c32585e504d11cc6477899b128d1cbe5ac8747109e17f2396c141026a17f20fbc49917ea07da394cac90e4f23cc392c943020e252a1eccb5d02e20b4c31883d88d8b) (ReplayFast.packedGroup 6 0x2eec29449e1897a12fc1c846c98cd2136436449df96a610441f049dd87c62e6c1f542a9896a12f426284bf09860aa440e8b5a8e9b213c3a649db8302170a01dc04901d600ea4ecc049126d0aa649680cd16c212f425a8b5f11f61f4c0acc18b0a8611a20a4c2a902b205223e8ca570fa10a8e2d583e084eb26f41cd898304ea182c4e582a293af10946ea493996ae17643f0893893ab37dc6e0859893a31adc4a149cf85122daa4e6cb570bca2b8c30046058c0a093a230c4e703cd117622e84610759272e74e889f1d3d271e7ec850d1fb50e6e764839b1d922d7c4d88eca87372d741cd8eca938b37942ca49c3833a143424346c78d862f9c36342258cea19a43b481d8821f08940878c1d12911e0e148828d034106ee3c181bb16ad26fe5ae88ed12fd26f66d882331b6520fe5ac8dd71bc620fa405cb610a820e5c2944233901608cc5ac49bb96c215d41cb83c891a7032c5ad85e311a526e61fe83e8936f16ac5a949b590ee3e0a372c1bf0dc9181e303856a93670ba42a08470934b1834309499d93062d5410d815b0bcd097e2a1825e932f10cc2a18796932b104406f83e487d3104406f83e891a7234c1614989874a0f824c3ca3914920faa4c2c98316a633fc417827e84e709cc4c1ccd30cea3352495cdcb1bbe24aa4c0c5631d5525fe5ae8a430c66143a4bec54108660f245dd85308f2f135c3cb497587f2037c1f3496f924a24a40c8496781660962143c2bb050e0e02139c273026e20bc68047858f0a16c20e1c1c103860b52205c40b07e60f924b2c1bf037a0b524b1cb61087a2242470c3f111c125860d082e70615241e1278df51c11099e0c0846880e70eb403983b483330664301424f908e093a0fcc8470c5637940fc8df90c763834327826707a6158c32a8eab0cbe3b043318ed5120e168a2b5c8470ad524fe42382668c73211c31c493d908e07e213ac84704e9091642382448547211c15149398efa22cc300493781d601842de475d8a6e14f424f46518a7a073a2a6ce911d5a153431e8ed50ca23ba432a8eff0cbe3c5433188d50eba168a2a6cead0a99231e53988c6926b062424a846e8f4b37e42ca859f0f49129e2a78258894b129425381a08f3f2d643d08bf70f3d24ce5ac88ad117a06443a483ca92632d5c2f288b3025d24ae2128df49023129c40847358e6a22e45a9453f8a7e073a491ceb31d6a048c3e6491d81ce03bc3914145828a2d7248dc0050345204625288109233029c0904087810e11c2471c64704d105160a28170829b2d7450388e2816f02dc0a6437b96b60dec5c48212896f3acc25b8eb48ed72d6c284806b06e105b63b5816c922f14245ad43058a120c1238bc7170b821af2423ce17053e3852070c84701c224546c840e181c236a248acd9b1b3a36245da8d86908719c437444418aea096e1cb875e81230964048825a845b08b42208842911f192c447491391f617840c849118c961ff217ac2f50b990c162ae8304921f2d8415e871e921b06fc407490b8cee19e40c8490996b601ac2088370893f083c1058b6a84bb189c24f40d996be169461085d280eb28c419883e280af015c03a825d01b1241e7748f93120b3bfc7c18f1511aa21da481cd750afa2d546d28da7042224066c3856e91ff10442e281d891fb2d5c0e9848091eb22bc334858680e329440d383e480db01c40368b5285fb0bf45af48ef93762d7a471c8f10b9d23861fd8b6a86a32d4c52b83508c6f37ac1468dec8c5718dc3158deb1bda378c6eb8bbd1ba90d5e1ab857716c119b62a98af9112119865a98cff0cda04da32eceb3134a3ad20d7c861035d0ac632e866084ef0ac4330424f849e09da423c0e11b5519864238660852f211c7bb428385061e2414b8e9a919f0a0c74b456385063a52157cf2b055d14365af8b150ac62d62285c50b16b62b94286429f853e2d52466c4e3119d22ae00a88cc8fa70344455439586520e543e9468d96ba153c346475391661d4a41dc0d71075203e06e880e906f070441b4307860e2d6246fc42f0fa51d3e492874e9003200431486808db706d436d458d8aba16323c0c9290f01230603088c0910b110c442483990722d722bec6210af905265a980b7029123764798ac9128512ee5b084bb0a51236e033837091b317044a448d784ae062c5aa441f883e2d7a46acf29055d234e2688b5a91a3179424048cf8322074c3a487fb118d233634f817291972d7c4d68b110b5d23264d68b60918f1ccc2d847818bbe1e023f6cb5716b61f4447d87ec918b018c0a54439887210ec0c643ed88220fb2461cb5302922e1c0a5465f8cba197a460c0dd036e20222f3c27f061e109c1088d86877f0efc5af859d16b901c603885e716ad05365a981491712053212ec03d00860972424cf11079f212479283ce917f2a647c6407580e601dc12e405780ae01d412e48bd900e20140c843bf9e0e0efc784415b9a2e34540ad882f16a522ee26c86f2913b015c44e48b7915e2d4a45ac64b16bd1db677f876d055d22ae27188eb0bdd229e08081a29147164c5ad489f9d662f2c75a46138c260a9a44ec07504b5226e5aa81ef170a07b244cc5f7180617e2198c33112462d6a034c25900d2097a44bcb591baa167c6ef8df48ebb211c3ae482b9f2618622a6c54d105509f613d827c912b2b6c570841291232d842ae82310a55)) (q (ReplayFast.packedGroup 6 0x2d4c2c48a2516d51f962e28ae686cf038c0728b970e12171416a85cd06ce1f92584c29b0f392c0e1cb83f90e9522de06f88b71589154635e891d0aa121ce5ac864b10e52bfe2a1852895fb3c547788efe85e70bcc2e64afb859607f24ecc32513b12bde45787fc813b02d404e484b836e06d40c6456b909615aa14ac29500d126e618c83fd13722bd65e8899493b306dc4ec4ad19bea18120a4c14916a524ae568892a91cb3bc477d483b96a6039c41d4229872e08a22b0c8e50bad093e2b0824e958f1fe45634af38a820af44f14af1929230744a04aef8aa611c2576c54315d710e429449838c8217a226fcb5309b2260c26f4ae981421e762a1879c95cf0b542c74ae58872278a56ec43902b12b5e50585d695ab109c2cb45b38b32294c21341ed83da2dfc2d941f583ea1c42481c9030e2127a675f89e8951b2a345418a6693db21dc4f64acb891e2b2a568caad1be92b3e1e7827705712b36419870083b7235475e827703b60ae2565c5e708e122962ec84988a77345c0ae8d1488e311c45d2846a854b229456241cf89ca14ec1ff82a5039d0586476898b1291057e68a815f02c12b1e4458ac59812220212ec25d03212b065928b60956b2bf45b04aaf835a248a556c59f1bad2a9e5618462848b155c1224aa399d235d45aa8b5319fe20bc15341db93d2076c1e74a858aae0a9a14bc2971f0511b621c880a88cf11b45eb84668a9b33a46ba8a85084e00142a64a758872145244fcd7516aa2d5c6c4821114e921a64f4889f10d12a867538a76953327542128df488c32d5402884608cc31984139880f19d12a5e40d89408b7706b40d0428d851a16ea54acf151dca235477d827710920ae2549ce0d127d12967c584a51f190e6e7e3839a87f715b41fd853e951f1a7c44844b5885a130425a425f8316097a48bc91716ad2a2e6d28710950f1ea443f4a8599d235d45aa8427054e1e442ab4a7b87be367253cc4e7096929de75e89e894eb15bc2134a6d846a08dc0c64a6b80a601444a147bd94861ef2534c2370b89299e6048abe94cb1ae42d5489b8d22226a530c4271b95297e213859894bb3acc75a865d13422db24dec9d51bea109c41a821a8b4f18fc4de43c58b4e0f1252dce931d4d296675e89e91dc90e2675983891d691fbe3f789e894ab2674002887e94a7366c6ce821b035608b24eacdcb13a9291e0028556947f093c6e58e0913ab375444b8ddf13a928f677d8848947338241274a37884e372c6ef409d813a16fa519cce916a633fc41785fa82c305845b5453f853a14fa518c5430316139c21c84688acb15942b54a2f89ce05623adc66310ee1d6c2d147bd85fe1ef2516c5c1128928ae5ad82d30ec2068c17f8c1911da17aa513c90b0322075e2f081d6944b0aac0fe4a2391820b5250fc07908d128665848b0516d9200606f8411101e191e16a83e08c17191c4004245848a09d43058a158b423a22258cb5316ae2d6c25885e514ae238a508c5390bfd283e304860a9407282c41c408181022d4a500cb5314ae192c2c349ff8306170a2d8c7490b6127f60d38a510b1d07a60f48b5490632d7c5058830918f201c4fe43f1881a0fc41f247798ef21d2446349f193e206424fec64904b927ee14f888093f30b4c31784b293bf19a433989de91d7292451b83e48c2f23ac30b44bd8c6612f24fbc5c9138f290c4798942896312c45ad48259aea0a9a3f7ce9f16b63a4c75388248fd7290c17f87748fc31fac3f7414d829a05123ecc8eb095908b63ec87e1034505fe0bf822c937b03bc07684d909322fb43f5499d9bd61e0c6f6483b89b220ec2ec898397ea1262258c4d10961211e0bf85c281fb03f408486008e3f2d841cb871e8f7b1d042e0852c89632d6c5ab85e514ae12c43f64055807e01523c4c2450c151ba62f086e88a6b2d8429a85550a61187630e83c48bcf14d429d8b6a8acf154c585846883d32c940f4454d937a26721cdc39b138e153215cc9c7052e0ae2153c9bd1306179a0eec39b130626f442382a70f1207743de85671e4107e61cd89c703f127b64e382b88b47271c2d145698736260c4de88470ad1182e1cd860a8ac3260c4de85608ca70e6c32943d387360f4a132c98304c9157e1cd8983137a211c2af4245930626f412245fb930626f42fd455b930626f42ad457b930615ea2b2c983137a1592425c983137a212a187c983137a0c3a13fc98304fd04de4c18136884f26f42134545937a260c2a24623937a188a005c9bd001636fc6e94611873626f44c188470c210d6e4e3835a878b271c1e249e987363b4a4f0c9bd1b791c464de8dba8d7f0e6c76a44c58b7216a225fca430b921afa25eca430e2112d60c5854308e5108e211858683d32d840f483a5097a12d425f8b610316150c129847508e50aa617f82c283d32d7c15489e116b227a45ad891f14862d8425e84b5098a12fc285818b0a8605644fb847311e62b24394894313da17240f481e709fa11d414f8b5704a61df445683971026220416986890bad27de5b084bd096a131425f818b0a8611cc4f6847513f2094c2ff829f046a27dc0f349f996c212f426184c5097e13f423a8b5704a617fc3be88ad046a0b544408753009219d44228b5313e216f24fbc04905a927c63a4806493db08cc23a852a93d312f425a84c3098a12fc40e405580aa16f24f1cb610a62) (ReplayFast.packedGroup 6 0x16bc60c843e8fab05b451546e7911619cc1344199847206620d9cb59115a1fe40d9450196aa00a421984d702b10e6e5ab8b530bca295c37387350a02242a0f4c563073500a601481e882bf057c68b47778c0a2ab412746e791661ddc373890b11c51da62f188428e3718c4501468981be1cd20ebc0d7107503de07b81d6855f3c4415743ed81be0fb2304c8cf1d5516a655784b683672d643a3884f036516565ad82ff0ec2177416143cb97ee0f2a27bc62f15ad05766ea8b591b82361c6ba8ce904e615bc0ae8b5688c7345c2318d14898b18bc50589e482ff06f40bf415d8a9a16640ae44999d3e2d6c74986091d4e3a242d08a7688fb018c2de43878ff21d3441042718aa62be4294425584e2095201dc5ab007624f2134c7f9115a2202095c0fd034500a60148b59164a2c62014cac916be142c0148a6714e229cc1c38b5b02562d4c32588af1216295c13485e109c6231a200ca9d039506ce1e58bf70e5d04ae5aa857716be2b244798b2118122c9458f8b270052142c533844714e229cc0d9838708020a1c4ec847d025510065ad8b57118e21142628190870f2d542bb8b5f159223cc5908c09164a2c7c014850b14ce111c5388a73036614245ab838714e629c459389b9159223cc143438796a60e1a1e2c89714710e1e46383678f020642143ca43118e250c2dc81908367290c4638845032206942dc8843129a250c1fd847d050e0d9c5ad86390b52255c4c9898f12a22d4c5ab841f09ee141c5068413000e221c4708b6b0366103438d842886cf01b4284895f06320e1c5ab831d0f021da2014cb5f0052245c4634029923e2d6c2848b57115a24a449288bd156e0cc45938c090a162d7c2bb83c50b2a2204344823506ce096c24c8689046224a449288bd16be247c5ad850916ae22b4604850b0f3e08d42bb8b2716422c9458f8ab7078a1654440833115922d5406f819510020b5401480df16b6104420089b9046a23cc44386b7152e104c4a089a305a50d9e38283668d132d7c2bb8b27123e2d6c1e28b25167614246048ab716ae22b44948925117a142c2ca88810d121262395c7d50fae2db224ccb530c9622b44948925117a290c46386b30d5625bc25987fb09321d243c28a0b0bb21cac0d146898662247c5ad8b55053614245ab89951252249445e88c7021a25bc2a1868904b116561988929124a22f433a825b0b291a260c787490f0916565ab88ad14862114347874909661fec3c284810be2282c39588a6878b35d442680e1001637046e6862b123e2d6c2848d871b222d5c4568e9f1252249445e8ab7066238045928fc7164e3c7458f8c0916422b245af859d0a163e6c2bb8b5519d2290c463827312de15bc0d487490e221e1424085f11b92063c395806d020237942ca82d315260a0c1e28a4316b623cc33a82250cd212cc5a9862f0d1210441f2881b16820c721e2c88113f6221c4b382311baa377c1e18a39119e3aac31e8a9716a633fc551882f10e6277c1788b0f1d2629741e2839707750f1676d8ef10789259e59d896702992a5e5218b5b11e6104418e8a97068e2d0c23e4a97968a290c31786af152d2d16259839703b213a42d54b4381d60f924b3c96709652d061a38940967f2d4c3258a5701ee289a438ca430b7221c2418cc191061259e2a98966967b18c432185e8922f24a4492891f119a245a59dc71f17b60e9a59cc83304512cde5ed852893bf1664303883513bd0576303854b106a277c68b8d150aae0574002899c966b29c430b4b33826e3404598c88b0ea505b60b68b56944704dc2b7412b8256111436d412b93b20a6c06f83fd00a2288c16a812a965f1ac4259412b87ce20cc050809b02560482596ceab15333b0449f4a879de2183223ec2370d3e08dc11a8833031a0b5423e49bd872e22ee1fa89dc87bf366c6ce8791043634041ef80050bca295c3208669116622ea1d3c397074d0f0e54c89bd1bea109c0028a8686db3dcc7c08f950c320db413883c304a90f167558ec10ca619541e24a2381be288c1f1447d8b9a11f41294a118aaa2842595c66d09592ca653988050e561d143c24a9596a6179445c8350878b3a9c49f8a771dfe2a521e1c3c507860de47c74b239d12182258ecdc11b92165c54c4b1b9e023c524f4c2c301f61d0210fcd9b043e3672304c57114ee27a42c98e9f0c112c66216854311212c5e6e0855b0c0e275c2b54a7b8a8e224229ccbf30bad0a1e2aa85390a550a1614382850701231e33788c6939f37ac6f68293139d27862168a2e93bf35d45aa86070ad61e644eaca7b1b3508b66cd822d1b3924f620886e985aa15fa0b9c3a102e5199e0d182d30bd1169e2d38b528c73248433386e8850718e414146bf927a0a0a31dc6390c750d6e49e863a84e30d6c13846538d7e194a4bec6bf1dd524fe35f8ee881c303844f0491d9c1e24fa388cda70e2111b62368b6091eb19d44ef44d3853e134a30bc9ab0c2d089633982248fa31f445ad48d38192234a455c97d16c11fee078891c8fa723d45a94779819a1f4a274c011115512f621581b909ae1fa219cc3310671073e2b681ce87f713a41fd442f8ff61de2087c4bd16b90416082810e872b10bc1ca4837906e2d5a117c06d045d08ae17e822a925724ac4ea405b80960544106805b01192bce21c8af2962b2764586c83305b52b9e1cb8974944b)))) (q (q (ReplayFast.packedGroup 6 0x2d7a24ec5ad00061d5a18dc4dd0636207205ac33700a9027e04f80b50b7d10d619b8335086a19fa173c49d05cd10d60cb8434966f0cdc4604a87982a252221ac18d086a276a3c9cb5b13221e4a513cb610a8210b4189482d905a06821b7c36f16a91e5640f87948b473b94780865b0cbe198c51385a291970f3c5438f1284f315d419683ec8127024c13c822a90632d7c3218a0b162226b441888ca925b24b459a44f196c22cdc2784b91885a0b9e0d084c105cd2dee0ce819b0b2126de008800f00da17944db870094bb0bac52e43ed872e0fb25bccb7b12951f2e14d87ca96d306e43f44b41854e2d5259fc93517822d2a57fcaff16c12cee212879916b1225e07780d501da225a441c8830a452bb6070884d1ae92abe5388aae8eef1ddc127414596ba290c0a247b192062d02156c2ad16b915160ef87b0861f0c3c2a24a0381ae280a091c12316b504f609e8b5c8f8f1f1c5b049d795da2d8245bc0f1167d1dee33a88b682fb03245bc414182fa275a09ac1350281098e1318b52838311140e047698ef61da21b7c31b06dd0e9e1d38b6096332cec5b04a1194222d8227bc4f716b91c6e38d8b5c94f729ec5b0489991322d6248dc31716d10f2e5ac83cb0bf91d9e1978766921b218c48d433386662432221cb1916c105ce2218172918f26bc463460b935e182a20bca49082d1d5e3ab8f0693db15d419189bc8b1b007400c821a867710b42c642ef85de0cea34acf6d13d9140e0c584e70a05148634a8b5485e30bc429042df85be2d725c7c1ad0b592e365808b0716d920964128b5497172d84536871e899f153c17184ce97130bac2384b878cfe11025c2c4330e392e0e1fb83ef093d2e061fb83ef091d0b9e173847084f709ec0c347579e120efc3ab44ed96a6177c33c84ec85bf0b7c1d64b7f93ae113a5becb53082201ac02042a996b62b8c15441d583aa0d225bdcbe7128d2dde5bb8b5a96f324a40ef884296ef178c571832a96eb2d742a38397075920565aa829b031620545d881e4851f0a3c0ffcbb103fd2dc61fc83e896d30be416b4a279f263e0c43b88d51437239478b4a1396e22d7a4cdca1314362db2293c2f11622149a2afcb5b09f60be41b841dd8abe184c0ee859d1db90bd65b481a085b30b6417a430b83420b941854999906a086a495cf13079d080e5ab86910342064c101483f89ae099a267c18b099d0c4e1898b6083e7266c4cc81f28f4b372441f8de50f491ec62688a268a9315243d8454584e618846c88a8b1b961514495824e87db0fe41f64b1d96c2150c2168528860f2d644578306898b290c262411b822a046c41c4617903e185a46cc99111b1280e07385c10d911dde2ad87768ad7375c2b541ed83da2d52050c0a10f99103620a840d093d275e42c867c91af3a2450148198c3e18745a382548437086c5aa40ab9116153c055829f11ad079e5aa829f0316079a40ac81516a918165aa829b103108662728218849f09cc3108d91151615bc2138b1d1b82156c12789d70c092dce00c801b003a13aa5b8c1a708221c823bcc96f0ef206425b7c6e509ba13323b1cb5f02621d8a4cdc771133607ca189c55d06252da626082f709192d2e0c4849508d521b65a580568f9b062c43643018aea0c021c9c3930f992d9e47d88bc810f021c234409d831a29b406d809c81530dd40548370880f247c2034a5185f229b2147c2b7051d0bc61788b5e8c2b029c30a490f85aa0a8a092ca5102491ff61188dd486ff0f4c32a428586fe0e14142472d94da243a24cc2b5001104963fe8124871f37ac6f68293133a0a241c5838e828305041e5872c85171c241f1428585160a121c4c631070d048e53b84990712048c4ce86068f8704c40d1413d8f8627e41c1409b827a026a3e3ca6d15fd09f65ac88bd10e5015e13e805703410bb602f837484f309e417647b18516095a29ccf7d06f21f1a156c3d905a614e2147c19d0f62078a145c28f05160682137cb59055a09ba36dc2350db52d960aa842896c717d42fc8c0d16b122fe45f8f8a8eb308dc04d4301865a1d6213cc27906012d461198880969f1e0c25149ff881e0f9202bc0a700ad09be5ac855d033609ba1b7c4dd06dd098e45782628383070411a819713fd02be04c80af06f902de5a9814f016d2d3604c80af06e52d2e13d8b4a854710441514b4b8312128a5a4c06b082224244c9837c968f15dc5928b60968b37d448e491b90be246c3c149d194862742596c56316592d066e48dcb1b82227c4568ac6967f035c39c838695f32b2448f8a668d83170437b86c090e319c44384ad78cd22b1a557c1df14e6138c5a988af167d2ab645085fc849306dc12447e196a622bc3f047c180361f024bfcc2112fd1f0600c801d0f812a767608652946733a45a98cff146620bc54bc6070b3e2c5a2fdcb170bf6167c3034a5d91e60562506c56f0785280e5ad8e9d0b26283a4f2c79913bf20d44ea496787fa27724abc845158d25463a482c4929b0fcc20683e6927b248c0d584b6922f0fcc24748e3948616e41b448e19a021e0245dc91f0f79173e47d87d0878737046ea8b590e221d0c1e141458b9e0512453cb5b1d3e168455048978c5e199a288c96f0a210b0616088ba8fbf0b4c3ef841282e70ca40b945cf91da173a40ac29b102920ee5a98d0102b9200602581e48faf21fc001899c887f) (q (ReplayFast.packedGroup 6 0xb142b043ab920628fc44f8d750072361c2b784270f5216345da8bbb017a29b41d583290aee22b416a88f5158d0eae4818a6d147e227c6ba80391b0e15bc21387a90b1a2ed41238d010a9a2d545dd80bd007610b46cd8d9d0446087c3d48791164e0b541d588ad0efa00044458095164a0f443738b5087a32c9c06f81cf168e2534565855904a50eae5af81cf0aee037c5ad858f129a096c0d3841516d62d742dd88310a69091e4818a3f113e35d401c8d870ade109c3d4858d176a091a153c2eb0acd091e3be82331661057e2b6857316d505064c7898d0282113c33e40bd801e005c53640598a961e645164039920628fc44f823116b222b46ea803b085a2d54119877d116a016401c86750fea03ac70087b1053e29b451c8ddf002e0e846fa8deb106a08fc05e883305b2226a05ecb59113e22b433a8dd50f62377c6fa8deb048208fc3cc854b1bda1df45928233168e0e84129803916aa037c00b8b5f17722c8467487f511260a7c05e85c507a202541238b74817b29344c3891f0cfa1f9c17584e90b9a1efc23c873d08e1016645a8903147e227c1188b590efa375401d842d1aea2d541198e01147208d411b886516be33a40af82d5072e0e94363806116ba14242e2805914862a146e08bb51b92035c0738ddf0aae37d4153899d1a020bdc05e415f96aa240c44f823710ca33a45ac8b27168e08d41d5877d164a2d7c5dc8d7507ce0f8412981950cfe17142ac855516b6268c12387690c9619245ae8d010ee60fdc5a0815b0a76057c27082e68757276437440bd875602f41be4a8596ba35d45aa8b310c6606cc68087fb1509268e44f8b5916422c7c5a388ad164a092c363c23516aa0b541cb89d9048e2d72125cb5b123e2d641198bb904a6203416681310b221ed43c782c3055226345bf424796b6247c44f8b5916422c7c6ea89031aea2d544d18a431bea377c6e487b11b8219a412582470366340415386c70aad21965ac8b21163e2d1c4568b271baa2b9c5ae89a7158e1a1c34c82350496091c4cf886516be2d6c0d9891f0f7e2cf4363c98b0d8d269e5738b5d1b8208d46e48b5f1bbe37d44cf8b1513472d6c3cc854b0f5e22ec5258ac30b35267e2e287670c8d1ebe3d78b5a916b240c51f889f04622d646ea803b034e2d7c2088b5b1c0228e44cf8b5b16be2d644568233158e06cc45a499f9b8237246ef8df50a961e643d748b5923e165442888b50f6a0f2a45acb5f16b6247c3df8581065623ec510884490cb2764407458196b62d7c47c891f0b01203e419857705b51ebe48f85948dcf19c433788cc8b772d6c48f876082f322b42178956807700ec1188b58807700ec2dd81f5147e227c09b8d0104e619a44578ce914da005c00a82331c022b1c5d18a391b82224c44386bb0d561adc1188dc91baa377c6fa8deb1bda152c3cc8865164e2d1c5528ab116be037c3258b0d02f11a164a2894305fe0bac0b98b5a82f305bc4a281a3133e268c0818b6d02f21bca341c8b50de516ee01d85bb14da2b8c04a817316b516ee571803b164e2d6c208850b1aea29b417c83a1149a0dc46c385bb14da0e8409c857707c116ee6808137120615bc51f854d0aee163a1d5c48d09122d7c136c50d04d900ee01d806100c62d5c5718b5a80770eac57183ab16be2d6c19785bb1a0215dc5aa8b5b0cc2240c51f8011001e142c119877d16622c9c5588aa5054600ec5de8411072e01642de837516ba2ed42e489a70e8116ee5aa8b5b065e19844818a3f101e33a4008800f0a1635d45a0854d1a2e345429d856f0e32361c5da87af11161b9c134857705460894342868312120e943fd82f70b750eae5aa81f5147e227c09b82731a0233a41d58b5e945b0bfc51687ce8757192c5ab88c10cd222bc007800d04661d9c5ad8a57154a20cc1d58ac4977f0e5c1dd43ab8d561aec35b83ab0de5240609b8011001a35d45aa8baf13b224042a64bbd8b561c245514bbb84622d625dbc23104d22d625dacdc1046237247008b591baa377c51c8a551be92ece33f858e8b7704dc6ba8b5514a6109c2b78d87118233a4153815b0a7616ec2ab4bb19b222a2a18acac914ce2b8c18a4baf90662eb61fe828a975738045494a3f8462380451f4ba9864217325d3c5c516e12e960108023003a15045c8491796a60744461480187fe245a110c22110012e8e4578ac49743378c6fc4b9f8a762952550cb5b1d3a164c5504027804e0dc2468cae311a110de21b8a54849f36245ab8b551aea093a316c4d9111618b2526cb5b05f21daa136c19d04da21ca4c1cb2516c104965a988af0c960492416cb59115e192c09842ed96b60aec28482ed10591bee317898285bf2d74056854705bd161e5a986fb149a161a0fbc1f716a5276e4cd8f08849f0844127431194860c42468c8d116ad1b1e47687e6806300c44ed462d8c5a1b1a31cc7870c712e7610485b685e70b7417949838dea282c4c14b9b8a1a2c442ff49b1935a26c457f4b998b722372250cb53034e22d43e9449b887a0c6a0e8c1d1093612842c4412b926204aa40fc191103e1da25cac183002e29b42a1806884c72d4c52b82628bfb29b42248252823317f408c8590972710b4247846e967b1d341698b3d034527fe18c89fe953710542c44a2196b21d24456874d0795214e585885314422a6c0e545bf96be23e406c443f887e) (ReplayFast.packedGroup 6 0x2f441d28903026e33fc208829f109a09cc67486bb0d2e1adc5aa81f501be1acc59387810a86071c086810b014e0f94198832f0b8a23740d484450622064443a870c838f0e841398ce9079a2d7c1d283970ff62d741398ce90ece0cbc3308d871b22150c5458d9b045a071c0e484f704b2149452e43cd879a0b522b7cb470add111621c8b5515a61eac40a8add0172361c22245bd82a2012c090456f920604dc67f841104e633a45928b610ade240c09b8cff082209cc674832f164e163a2b7c56f14da0ca4593858e8adf240c1398ce9164a2d845aa829f15d2275a2a6c2eb128513d62f288b90acd113e2f2844e888b364410d8a8a884f0ff418c899487db2d6c2088a4c87a3053c48c43cd94da21ba1e1c7a515250ece0568120875716f44fb434194921d2a153c6cb05f50a4e2198a5c851b20143c2402d904a1662013c02d004d0a260ce8583090109f65c787568497276c783424996ba0e7c3674247888a1b6a0c2c209030a0a32121c3f9051508fe2a1842d0bfd058631e864d13963aaa019cd7516aa00cc67f8137120615f451f80bd113e2a8c11f8bbb006633fc09b8903147e227c0b0423f8462380451c83c30ade361c5a9866904622d6411b88b304662c9c5628b470d562d7c325873507662d6c0d387670fc905865a988b315ad02be3a4827c80cb37e43fe8de28073104406f899e806700cc1188b58806700e403e842d1aea2d540578ce904e6240c51f889f115a2d1c03280af19d209cc4818233007228fc44f877f115a2d1c7008a391aea15f40198b5b00fa10b45aa8b310ea6224c11883c30ade361c0db8b2515c62c8416a8b5f0c96092a032cd010a9a2d042b78d171a2a056c29d8d870e3206dc5da8b2505aa01942ab80050342090c0c340c784e615ba057c03916aa00cc5ad80af00722d540dd803316b601f42168d750466031c0db802b005e2d5c6c38b27166215dc599856f11162c7c5908d0104b6240c1348b5f16ba28fc34386990d261a3c2138d9b1b3a1e443d481c703921f743ef823f1679031e593803316b6031c09b8d01115e2b5a063c903147e031c44f80d701aa177448f82a916bd031e01c807d05aa037c536801500662d6c2168233113e22b42bb888b158a247c592880f0d0e1a643498b5f00ca031c0b08b3c818f2d741fc82e30d1902be7008b27147202bc0db8a6d018e2d6c05780df0462375411b8dc116aa2b8c2e68903168e2c7c5908dc9134e377c0d38b5f1bea152c3cc87ae818f07d451f889f026e031c68040af96ae361c057423f848e0e9411f8170848f04dc44f8901123e058211fc2a70bad031e139866919d2380451c8011007200cc5ad807d085a08cc06f80c71b822ee411882491b922d646ea8ddf174637d42bb86bb0d6e37ac2a5879905b608fc1d540c78cd208cc4458ba3177502be6ba884d1b222d5411885cd141901365ad8b570bca22e437686de80770e5c5d340339c0228e401c807d085a35d45aa8233046208dc5ac8dd5164e10442e28033046e00e403e8b270b8a10441188b59177235d44268b5504660a6c06f81bb0076240c0fa8137166634045a38753132a0fb44cf834113121aac359810d16ba2d7c6c387fb0c9636445458d9b0f221ea411681c70cce218c12b403b80722d5459380df082208dc7008a3900fa10b451f80af16aa06ec06f823700fa171420882311baa2d646ba884d04662d1c4ca840b07da267c1a0858f13120ffc5af8d8705aa3644031803b0ade04dc2e68b331a0237043a98dc90d66377c3fd8df51bd637b4149887f051213d4001804d06e102be5ab8577133d00ce6748273120615f451f889f037622b45928b4716be091c0158675177a0b543d88ac713f60be40b989dd04a6377c1e185591bea15bc6f58ded1b0e08fc035850906fa02bc1c78783018e00cc290424799d209cc44f8d750afa08dc03e85c5082208c45aa81d907ca26241f08a4905aa06dc6c3856f0075013617b899c80772d7421383c31b361e443d481c914ba0ab201cc039048e370411a8237007617141248b5a8077091c7008a39007204dc680823116b222bc13986691baa3704674803b085a08cc0268b550072198411a827319d22c9c5a380df0822191a026cb5b17461aec35586b7079a037c1188b5916aa0a6c11b8235177237ac2a587990c6e20d411f8241009a230402a804507a22952026c0df031a0b541d583fd05b201321e6cdf51bbe37240fa85e5079a1a0a124c3311c0228e409b8d0104e619a41188dd516b22d54674829b046e08d45dc842d046620cc5d186bb0d6e17345ab81f51b92377c6fa8deb0a961e6411f82ff07561f8c1248a6c8b9b09cc67481371a0208c45ac82330cd22e8c35588af0bca2d7c2b3c64b089f295c37943d1927207ba1d5c91f05fe1a143f1894915920bac2344247977600e409b8d010466222c3348ba284470b3412940dd911618cc58588b680cb08cc11882530a1a1cba01cc42d1aea2d544818a3f113e00e46c3856f084e16343d48bb51776091c680854d0756003406e8065065e2c9c5ad83310f5216345da8bbb0aee22b46cd8d9d0446087c3c880bd10662c9456386870d321a4c0e783d1072e2b9c4a68535082a2daa1e8cb5d02c22cf45af40658aee1ea43c88b2701ba20240d288ad04b62d7c5ae863305a61df456380650d0e1a643a48b3d108a))) (q (q (ReplayFast.packedGroup 6 0x25f4564891f0f7e22b41cb8b1f1642151c58c8293046e203411a83cb023216440a0864911a61dcc33f89dd1492252c39e88e91652207a09fcb530e6a192c2f287d10cf219dc16188fb0ee6050420c8932826b2c945b08b5b15c610b42c987bf1d3a3a245ae8b47164e25f445683971e3a3f1c58f8b211dba15041dd89e3101a3bc42ac8dd5079604642c88873028202ec3248d0111a61a640c886ed0cfa37040708e010c560d6c32783d310be152c09f81350276215c5d0878515262aa44c085ed1532261a42fcedd1d3a2d6c2c98e890d321bb4070862b06b6193c1e98f1d0b5a1a0c54c898115261e9442f498784961a0a33ecb5b15c60504161806d115a1df40d987af034e292c3b88ac311162de43fa82eb07ce052c0a1867d011e2e024bfcb6114da2c624bec233163125a633f84cc927f19fc25e468d8d1a2d72365ca4907c905ee00786cb02f524e67498570924703ec4a3415989ae0562242c48517b61222488c8af12211dfe5078a1d0b5117e62cc8a5f02b627520e2c1c50efe2d5a147c5f711320a3c2fc49218646259a0f5cb5319fe07ac468491d9f162a7c7c6491989ba0f32451c9231145221e54e89010ca50a963348887054924561398d74901f361c407490395321f8c480c9cb1d4d23be1098bc906e523165a980eb118923466ba857c87db2d6c00b80150b8a0fb2467cb5509ae079a388c96912ba252a139c27315161c4448a80c691872d7c325884688ef11dc18541e383c62d5a460ca5f15a122de5a981210cd21bf421148b58efa1a745ab421b8c0e086c52f48a795aa241c3bb889f884a20fa346c3f90d19226e5a98cff105e15ea43cca8b0eaa04da43aca5f0eaa1662434c06b09012196504872b0fbd218e549825890bf04dc6ba44198aba08c420c484796be295c06c483f9baa297a1f9c3f3144911ae2378bc108d502fe4d98087017d20c66ef8b448c2f185c0c84137826e2a2c3888915144520965118a60901f1a646c887111aea288a3ffc10f16b91ff62be8d74821f23cc585897f021d1fce68086028787188c1e147e796c210b41c886bf8dda1c34315868f0d7d1f961fe8b5d015a08a419e8b7487571c041d542658d3209923f1cec3127d1f76761897c8ca73b0c32947b19d8225f20b0c8cf02c11e6e4678eac8ac7158c0b047958ac63ab23c1cdf712391dde6fb8a388edb378c6fd476995da373238ecaed1b9d002e576800a81c303846e6470d81c2373a376c0e10015165e5a085968b332d042cc457d9682372a139c2730af918861398620826f04dc2be4125824a2d7a21ac1b908690a9e1538b608897069c22546e9864a26da36fc0d30f2917f62fe8b608d031ffc510430f861e1dda2e1c9270b850e9e0de83a68513065c144423f847e2d82250c411094115ae5928b60836b06d42b5442388462d4a143c643050d114600884508c8b19144038680816b03ac05a4099801e2e52049c099012505f6066817c826b04d45ac46db92421da21ecc2c707b10f0e31583c28d7f2a4c35f43c387861afa367cae30a25043627a86a702191b265ac8dd7084a18d2363c8d116ad1aee34881f08d3304dc3104697887a2da234acb591bae10945d0468f96b237542cf8ba085970b2c090468587ca0d961b28b5e8c0722bc56b441d915a10722b5c1970c05156e2ad856a8d073db432b865f0eda1a5233ec47116a90a3e5ab82b7033a0a3a266c4d70dca1332330c3fd06460f92326c71d16a9191e05685470c7b08d4437456b952e15aa2f4c32305b5173631b849c814300540068a6d0141170e198891f16e22d6a280c56d07ee0f9a27cc89d09f2230a08ac115023a17da265c2ff150e28b2167c43316aa140441f82cf16dd131e05c8468884f08c43cd440196a6242c57b42878c62214450585e8820b170408286bc84e3229c4348a7682370c8c479832d16b6131c19b833515562aec2bc8b2516c229b408d855304e214ac5af82d5074a2cd40d482870aba2d620c1cb5b132227a208dc32311e62aac55d8b79065a2d6c19a8337164a2d845368579098e2acc55e8abb023621e40c18b5f166a262c4c88b6114da2e2c286840116c203b43e382d50aba2d640e088bd16ae178c088440185fe0b4c4d8863c8307150c295411b96be0cd419b8b2516c229b458f8b21065a2d6c26584c70af2046c3e3854305aa14ac0c185c30a1a06742ae8b59084e0504504840082372d7c1968b5b13220cd419b8b2516c229b42bc84c717160bfc1698543136214ac08d85cc8c7b046c21f45cd8a1a10fa262c2c5098915be4778b6086272d842a1842d04620c4a282c88b0c661b2220cc5470aea10f429940098832141400441c796ba071c536454596ba26b43f9430585f20c12228c01508a1134611b8a6d08a30b84518444b8c96174a222cb5d014a1142213cb5902822ab41a643cd864615d426643a78896211a16fc85f05022d620ffc3a5135a14a20f1c1ff03c50a4e5b0855d168e08c41d3426f89ae0a4a12cce9f16b605843278a150ac5072617281a0838f101416f410b9aea222c481827319d22c945b081f50d2e1aac09b8cff1166042c5ad85e50efa2b8c48f8b5f09ea113c3e882c316b202ec32088f9022208c4137410d96b6151426885ce8217240c1398ce9164a2d8409b8cff0ade2f440858b27084d042e5928b610ade0e5c5ae8b5f0746) (ReplayFast.packedGroup 6 0x228a2b8c0d501ae12da2a2c0ef01e212da29fc0190036228a184cb5d05a60c2228bc5931531144e5928b6089b7298470083c4857b3a2459185710fb9071e5ae8235057a071a14cc29903e11266271851082071c340328baa81f7040c07d894087073e2c7c688bf07062a7c37f440991aa3f1c3ad43b592222d4a15dc4fd087a0aea1d7c7f90ef50d4e0818922861318a44d78838857706e448c420d885a070c1064219858e190c166420f84621574592823e841b13f426a83cc8413276416a42018bf63a4a0fccd9110f1076e119880310150756077862c82b31dc41e5410f9bae1cf45ac40bf865a15d45c24041968e0102043cb5d0a82139c17483f5076a01cc18c8087057602fc0278352808321ec1068b5516be01045ae810f03aa290c3dc82b700da10cc25e8837066a0cdc1d187c7086615140ac41d5841a10b45af804116ba043c1bc8499164e3c747cd859d0c663b6c5aa85931de21ee46c486e11116076c2cf88af16a62c947e3820107460e844258f7d0412276474481d5065e3a747b682110d32364443c871d001638040fc41d596ba290c43e81d4841b2c945b0420985aa02f40da420180822d745af810f03b61ee45aa8499164a3e6c3708d890d32364443c871d12c222bc5a98b270b3a3b6c2c98ef1001618ac7e38f1d15fe2eac14182011d12158c1e9868315321e5474880328403276446841db96b22c9422141d580da1b5c25f86c3126e1b42020cb550f720adc0368b2516c201040dc8309087a10245ac88af16a62c9c0ea8335066e2e2a0eac4fd16c21014107820b087a0e5c34b89dd09b60fbc33b875d0a6101065928b61085a01020e5c0370545010658f8b21164e12640208ac9123e2c945b0839716aa2d7c3dc82b7111601b42a083bb0a6a278c286855916b222bc4508b5303962c945b083970a82278c5ac8e010dc21ee46c486991b2221e438e84990082258454983bb10161f9c5938b1f16423e6c7e38b550b260adc036850b12f6078c74e847b0c9e25ec74e891f1592256c43688a116be2b641258f1d0b263bc40198609153a195453c81d48397144c5468a7d150229fc0e58b61072e15044f18b59036e076c5c541cb88122e0c10081cb0ab22e0c4578b53072e160c2d583e7081a139429f41cb83c611d40e582e914f1072e5bc81031316263c28b834d070e072c4cd87f0840300440edc88b05c60b045bc81031316263c28b834d070e072c059863313360eba0eac97b1d3a256c564891f1de23a245bc8e9111e63a9c76e87e31dfe076a020cb2516c210b45928b610a8212647cd83971f8e2d542c98ef116be1ee46c4800b0dc21a646c888790e3a18ac15b806d101614c44f18b590d1e22bc5d58283008211fc23a850908e23a7417482e30c9e3a244c08a9d164e3c744d18207041208343ab86830f6229dc7538e91006501065b08541072e14c42ac8535174a2d4c40581e300f611ec23882e30b56268c10086911706010420684e503aa08624d1cb61036e29b201bcb53082217140748036933f3b7454c42c1802e005441982c090db0bac1748b788ce319c45ae8a43108a0b1447382ac828729dc3ee4037806e050a24ccb5b0f720adc0368499115e2d644368b5489332d6c2848e01164e3c745a38b251f8e2d8474f8ef116be1ee46c486e10d32364443c871d056e01b45a9841107da2d5443681e309321a3c35f8193032e3a2454985ab130209645be814311462a744cf85ab16b62d841cb88ff006e1504278499f96ba3b6c2ce810f15321a0c2168f9b065a19324cac7091605261e5b0854115c925f620486910b562df24b0c313054112665ad850906320fb44ec81e3032e243a0edcef116be2b644ad824b1d6a3c540ed44058ab2105424c407385d2150403940a396ba1014051885e929718243e849039d2221a2474c4d115fd23462688b1c8da31b445a9473d94c21cf2412ca6115a907e66ba882503f11b8668086e119fd21b60cd850903c520de25e88370cfd21a63cd89028b473b742d142678876099a1dacb5d05d215041da41f3916207ca42fcb5d05d215041d6485b951e2d82302cb55031a1b943024857901e23420f5c80f19d207aa414c54310d91f4654c88290fc51cf66ef86a5884a241a33ecdc1114d19de2ac855516d5171e2ce8ef31df5152e49a89608a0302b442d43e192de2372150c68f1b821e92149c55309e1059e7488794827f2d841f086b914d22bfa09dc54113c504d60368868811f2d1c5928b21163e2d745b08b27072e15041498b5b123e2b8c456877d12fa10b41dd84f113c620342ac83cb0b2221cc0a080bb058601b435c8135000223ec2d585c7082e08f40d386ef07ce14040a1814b07de023c24787ab1296059c1504135827e2d745928b61072e2d1c5ad8ae3085a2c8458f897d123e15044f183bb115a0f2c35c81410526152c5ae8b47164a25f44568b61027e15041cb8b5b15c610b44f1880d0b2219245908b1f0796050446981910232247c3df8c19026a16ec7cd813b15721e122a5c5c70a962d745a38b2516c20e5c5ad891f027e150427886ef1f3604d22a5c23d0b560b8c3528b5508f211c2149cb5b123e2b8c5b08b530e6a192c2f287d10cf219dc16188fb085a05044f18932827f2d6c48f8ae316ba2c945b08397163e2c843be813f16ba2c945b0877d16b62b8c2168b47164e)) (q (ReplayFast.packedGroup 6 0x8d41d340758f1a01d207bc94b08b5023e139857c800f001c5928b60800f001c592844280f31e1c33c892f01ed001e0038b590c05011e457866908e500d619282c0800f001c2ae8b25085a1e34193400783060e8c216878d16a6037c003841100d600242848b55039e00e40da81970a3e1cec24184870922245c51283f308160d5402d8b65008e1302003ce011baa340434c86ed16b2167c31a80791d120d6c0c18ef116be023c0038edb164a3f1c3c6859d1e3a00d45ad8e9d0b26193c1e98b5503b63e6c341873d15261a3c386809683b70e8c21684d716d213f40c38435032e146c28f84830126099a03cc18307420e8c01a842d0f1a2d4c06f83fd16aa073c425805109ce276416a81b500f2146c235846909220cf41f283f1082a103414c8b92830f135c33f8b68830710b43c68b2516a6037c0c18411027d060e7008dd51a021a643768b590b3e18d40c38e8906b600d45aa81cf042210b43c68b250a6a2d4c06f894d032a0de47be80071db630243fc8b5f011e167478e8f6d16b63a742c9864f07a635d404b870d0d1e2a4c39e875b0cae3e6c32f84d715562ae455981b909fa198c0c184050c5a127c51181ed1b12222c0c781b304d216c4338418796aa2d4c3c68035164a259c1928756800f38046808699164a1e341cb80350a8213c45ac859f163e2c845a980df16060fe403a894d15ce069c20a842d000e36246c8887902062d6c2c98e9d04b63c745af86bf0c9e2d5401981871d12168c3778f9a830f00d42a086d8800f2d6c5ac8ae3000d04ee257818681470a0c2b185a2811f1e345ae8b25085a04ec5ac86030f1a2d741fc8397006a2c94216813b16b2076c445877b07ce069c581807504b62efc2a084f116aa028c74482110b3e37542ac8f1d16be2d4c680894d0d321bb431a81f316b22c8458f8b5d16be023c3db800683e736246c88a8b0e1a2584081863b0ac607cc3778f9a83e7364454581031d12168c01940a3885a2d742a0839709ce0ba405189b304ce11e416b8bac81472d742a082e9067e287c05141c384ca2a2a08dcaf507d100d62898577006a083c28940358a2615dc5af851311162d643fc877b006a0cc43ff892704b500d65ac888b0ff21dec01a8b5f0a261ffc08d85130ffe0e5c564888b0ff21dec5928b2707121d7c192831f12fd046e5ad8b271605030e1e98656806b2c9c01a844714de2d74061878d0275030e5ac82a7006a29bc2238b5d0f1a046c09d8b58800f22b43fc8b5b16be06cc2ca88510c861cdc1e582cd161e20340ce87b50a7a14dc19582c305fa0d342328483000e030a08dc78d006a2adc58f8c0902361f94289411b94e229cc42287f9184a2b1c020884309c618940f94035806a144c5ae839707f21e340e1874b16b20ebc44540358a2615dc01a40979aea07d409b88ad15ae340201ac0350a262c942ae8bbf16b900d608d8b5b15f22b8c2858b59054e00d2039ca230fe500d65af811b0a262d742a08397164a13c40198edd1aea21340fa870d0d1e2eac22d86ed0c560a0c0b083d31e3a2d547cd875f006a3a247488aa100e63bc45ae85411aea213437681f50e1a18ac1cb83f91dba3e6c7e384f1006a00cc5d58e890506058422d8e9107a63bfc550865b1dca286c77d88d504ee0ae41e78f111e0e3c241df83bd060a035c001849d0982080c0c38083090a06dc04b822b05de0ce2039c07316a50c1613e804b02a20a6c1d942a7875e222a0e1c397164a2c9c58180e50e0a0c14153419b9d121c62051cb5d072e0c7c0518bae8237046c2ba851282f71e4c3b0411b8a2610cc08d84fd067605ec0cd81c308a61fa20cdc231060d05ee27e855d03361bc419b8335060e0b54226817a860f13f419d855d08ae14ca08dc11b16aa02fc289411b96b22d6c08d8b530a0a2d6c48f8b5b023611045ac8b53115e2d7c3258a570af21fe433487d30e421a9c35684cb060e213c5b082cd087a0e5c12945058cd22d745858b53115e2d7c3258a57076a108c35086a70d5a037428282d30dc111065ac8b271116144c19187f90ef6110208dc5130af22d5437f811b09791bfe592857916aa2cdc06f8b2716ba110419a897e87131bfc4e386a7050d0ad6077838882b32d643fc81588013156415a80088ee319242d2462d9efa3a241bc8fc71eda29841e28e9115423b947808f1511aa21dc7c18f931032106c29c8f71079e3c447788efa80e73b747e38ee51e02286c32d88d5159e2d644578b5f0c961fe45b083bb1de214341668efb105a21540398f1088e7176c37b856680e7061c24e4035863e2d745aa84e705d20fd45b0839716aa1504216880b10be01cc01a88331096060431684728ebb2d646ea859f10611d6e1e98fc70e7a3bc4341475796c210b412382d511d107ce4458a7f15022a0c5bc81f31041168e5ad85931d3a260454e8f7d06f23db47e38e9115421b442d1859d1de21a0a09dcb61072e04ea364c59915a10e0e00586c8842f22fc48e821707051cf67448b5b1d3a164c59647199d222a8237fc0dd0f791b86478850e83ab19a407681d48daf3b6c48146d18f6224043ee46c39a2e1c6468a4697917e24745b645178e561f22185c5430d2e0c2a160c2c112fd116e74e8b5b0c12145a226c44d08b509c67498ea704e11a5e2a189348d17164c3c4462d8d161302314cded05be37aa2c1c0230042) (ReplayFast.packedGroup 6 0x15142d943a98da20fa20edcb5319fe20bc01640b596ae1df40128b5f164a0ea405a81da84df3c741f441db87ea2d545b085750866150c4cb826f092e113c5ac88c716ae22b45ad891f0f7e2b8c36d82330f3e2ae458f8b21155628ac5bc86430282076c499444f8bfe13c423a847b07420e8c0c1896883b726ac0ed43f596c215d42198390816b2d545ad8b2516c22d7c1d4857508660fd41c88b5715c62a5445684d50a86265c228844f046608dc268879f0dca1ba405a8abb055206ac185444f96c217fc278847512ca0f321fac3a9164a2d845ac854312c50ea65928ce91f362c9c78e83f5168e37046748915164a2d6c5af8025164e0ea47788b57152a3e6c31080e11efa2d5401a8edb1b92110c6ea8ddf16c2150c216837916ae22b478e8b5b15c616747b687a5031611ac24b8e0107862a4c1c483d307d2116c483891f0c521e643ea43f596aa2d1c2218e011b8224546e4862101c21e941828e890c763a745ad85930c9e361c5ab8a93095e14140638d7487532c942218b5887332d1444f878286ab340445382e91a2e34540ad871313a9076e47d81da862713f477241198732046215fc6c3173d0516169814483bb1e4425b41199b0e0fd45ab4025964a2d745ab877d057e009408c8b2716ba33a448a86211b82038418287a51dba2c940ee8b4700690afe5a9866911662d7c5ad8b530d8e2d841cb8b57152a12c45ac82bf0aee0ea201acb61006a26f20eecb6116b62d5c571877d164e0e5c78e8f9b0a8e3a7474485930db6247c3b9842d0c76193c44883d3168e2d642788b5f1de222b44038bab0f7e1e7c39e80330b5a0ce42324119964a2d745ad8b5702322d842a3896316be2a545ac4119964a2d845ae8119164e27b2094c47f030504665938b2516c215d45ae839716ae2c6437789dd0efa2d5c5ad8b5d004a2c945b08575163208cc1cb841916b23b7467486211b82038448a8e0107861e94549838907a61cf47788f7d0a8e10f429888ad149214343778f1d06722d7c6ba803303363b9477d833b11aa09dc5718b1f123e2b243df879f03ba1f3c33a8643023208f416682bf0252211447d85d283bb361c67480c716ae2d64456850d1baa3bc45af8b5b0b263a245928b61004a3b7474e8dc115c6247c56487bf16421e7c3e780590b5a0c4c07786430232113c14b8557059a340433581dd02823dcc1618f810f463e546ce835508e5133e33488b3089d1116674844514bd11de5a2883508ed0c3e6e08ce9122a37246ef830f01da03bc59d84ce861f370448a8dc91bbe361c0638b5713aa17e418744cf8aae1b22187c30f173e2b4223bcb450f061e644ea8a5e889f190437a844e888b1e442cc85f901de155a1faca3313be181a1e4cdc11b0e2d5c56889df061d0e6659d86068627370410d85cd10910ba62228d75032d099e74e868b16b509262ab8598804b2c940128233168e2d745b08397163900965928b610aee0e645928b6116ba153c5ab802505d21df45aa850309ce114413383f50b5609245a984390ea600ac23b402599d218846e080e1122a0e6470083c30f4a2a4c1c48b2516c22d746e48d871d120e5c6ba80c706262d5c5b08397004a2d547cd8e010a0a2c9c78e84ae804b2d8433a8433079222ac11b8b59115a2d5426786e50f8e00944678ac488ef00940f344458d4a14121cccb2516c215dc5ae8501164a2d841cc8237046a2c9c59c4399964e2d845ae82e904520fd41cb832508ee2d741cc84448a0314045928b610aea14045928b6108662d745aa84cf132e0e5c1ed8aff0f8e08dc19b843308ea133228dc53b1339144e0a083ca8a0b37546ef8b59120e2794453450196b6164c7448b5d1d3a370467489150c4203843d283051c020d6c3278a930a9e2c945938b4716c23c741cb8b611f363a2425784f1006505ee5ad8a5702f50ef630483bc886310c428486dd0b8a236a27ec27103350f3e7cd83ce86db19ac1b644cb915217ca257c5a316bd10362068272893f3e6c30c449d87fa1d2a23bc54115d511ce20d840887e726d41f9440985821022232ce9d03360eba1d9cf7d0cd60b5c1d9825487e73e4c77d82c1109209547b883f2875f3df477880f70ede235413b8ee51df60eba22bc5930f610ef62c98a9c875f212414b8379077909f616b8849075d07767448ef116be3a742cc81dd0c0e163446b827d13490ece1bc83b288a73a245918ee51df60cec46a82770cc60b5c12a82b90c323e4c14b884912563c241df877f0c190ef633183ce875f0a5c1d7421b9dba2d74424892b1e0e3c241df860d077a086c46b444d89ce11da220c50910450fce29c83f2886b0f2c39b84951385001e5938006882b11c45aa440d8eaa2ec20f4cbab03d1102615c8254880b3bec2b88a58838704dc3aa81c287e7106c15c43f187a61cf41f4c6550ede197c20443cf85ae0ebe7c983af04a90ece41582b8875f186415c43a786f20cfa19ecf7106790e2674e8b5b0b26193a1aac5691f210cfe43b8664867b21dc7c2433b9e023c5a19cceff0cb10cae77f8f16860f1bb431a43058dda18aa005c00b0c550bbe311862a85af3f1c30d42c19f8e187a15ccfc70c390ad6524878d14520f9a153c8e916c10a6606a82b484cb0034566422b8e5a2d82107ca0510c9080e5df8b6083e715cc20241ed8a022d720edc0d10dbd065e04785968307))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6c2218dd5007e084c5938f1d0b3a20bc67486211b820af47448e0106b60de474f8f6d01c233fc0e18dc90f4a377c549825913023df41248d7500661664115424996c210b42a183791eda14ac58c85591db60d5423f83e884573a441878123075107860c58b61085a150c295806908f20782109c21316bd073626081cd0341084e5ad8b2516c201745aa842d017e3e6c2218dd5048e2d4c1f685ab082200fc2ce806b1a02150c7008e890a120de47b68ce90f1a2c9c214813f1e3a3b6c77883a305aa212c2e281a500aa24dc05485c9133a06147be824883c30784237418596b2231c2848193092a061441185850f560c440f7cb59032222f43a483ca839b2d3423840ab96b60be418b8212807f01745ad80ab00be2d742a78509164a2d84216839516aa062c123803f036e212c536822b014a14ac2b68573094e02440e68349172611e41c588ee807f01740558019003a2d54348818b16ba2d6c1ca8b2516c210b43c6827b17160a7c01f81ee84f72d842218b590f1a10a458c866904662e8a055c44516b60174592827b01562d5213dc05d16ba11145928b610a9e13045aa8b910326061413d8b59115e2d7c3258b4708e902ae0558b5c851f13845c940ab88862d644578b61072e0e5421686690a121e346048b8b163a080c5af806704662d44286864b01560a44147447596c20e5c58e820304660b32222c445164a2d82222cb5d08532d4c02e8577164a2c9c1fbc42d16b60fb42088397171603ac09f43678d821b1414f836687e70c644ec890e871f134402484e70cd213441a781b703cd0df66e08a770fde14fc52a856486cf02cc3ce424599fe3a7c5ad8a3304890d561e98a9d061e3b6c7598583120e0e3c14ec29d09ca0fdc328434f846608c45d18b588623249418841239d3e1ddc3e28122868b18846e080e10f4a2e8428d81c2857f370468081371b9237546ef8b5919d2188407087a516a62d143c182bf0b31010e6e08d01026e37246ef8b5319d2010c4838777000a267429d8598849318846e082bd06b63a7c5ad80e117422a4c12c898107a60fa454c847f1146377c0ad81c31b9107266e08ad50731010e09b8dc919d2377c48387770c52092201ec8670296010c01e8256811707240c4808b08d5065616a819480bb2d1c02e42bd81c20c12137c06d015105fe07b817f15310176137805d004a2c945b0842b09f60cb458c8395046e13345aa42a7882216ac0ec426f964a2d5c137805d004a2d745aa84d707822d645b084330a862d7c463832d103a06fc4b284f1101a1f1c14a80010e920d9a14ac233046221ca13ac4f111ea2d42137c05d164a3b6c5ae80251b8233a448a8dc90c4203843d28d8716ae2d546ba80c71c020f0c54983550782058441d83d31d2621a4593837916c2135c2198f6d1e3a0cb440e8b5f1de206fc4b2859d0caa1dbc153865f11aa2c8c19f8ee51efa0fca122cdc119d2283c13a8545035a18dc122415d85be17d202ec491164a2d842a18b5f1f363db40128ce90c42370407089150f4a0c145ab88ad00ba0e5c0ae8b2708222d841cb842d072a299409f415d96a633fc54a84450cd23a7c74481d70c760de4221842d16323bc46ea880d04662eac70081db105a158c4c0803302ba3df42d6830f1d220af4593826e80bb2d7c2488b57164a3e6c7b68dc119d224546e4862101c21e941828b5d1db616741a28b27164a2d840128f1d09aa08fc02e8e8905290d1654a8b271d3e0de42218f1d1de237546ef81db1efa1e0c141825907a60fa407b8e010eed0a5667486211b82038448a87a5060a18ec5928b5f16ba37242218dd51bbe2d5c77883791efa167476d84911f363db46c38b551aea031c23b856307a60fa44818e01079901765aa83190ab210b42088543031628bc1fd846b069e0d1423c847506fa017422682950851135678e8dc119d224545928b5f1de22d8421683791efa00942088b5d0b3a3b6c7cd8f6d0c4203843d28305046e08d45d585c505061354744856307a60fa4481803289ab2d542a1818b09a20d3c5a14445888a2d52248cb59164a0f061e08b6088532cfc23588410922123c44e84f3070210a213acdc1141e160c29f88a3133a09d223fca990fa2160c29f899d120d0d3e1a5834f08d1076e67481da84eb056c13a444f99d2226a222c54f0db10f366e089151b92361c5ab8b551aea031c282415d9aea2d546ea8b5902ba0462187ca9d110e1684413417f9b82160c29f8545133a294c460412996ae37046808b551baa361c6748d75018e12c45a989151b92377c5ac8ad102fe1e6436183c8816b27e40d1402596b6009405a8129164a2d5c5af830f08860bea187cb2508862d6217dc8c7115a290c36d892d0eea22f440f8b1f16421d24289417f96ae37046ba8b551b0e33a40638445122a37246ef8ad1106a0c3a094cb55016a2d6c5af8025164a2d5c227847f02fe13745b0843d0aea2c7411f896509aa04a41e6417f96be2d5c22788ad16b6009459280b508fe05fc3be8ae304661e7c5b08abb02da0b4c55c8a95164e27b4463892d148623cc40f85b115222a24287862f145505fe5ab8b61087a15d411882fb02fe135654a88c7115a1df4496832312ca0e8416a85ab034a27c438044b19aea111223fcb5716be2d6c22780b5004a231c23dc77d15c61b6c3b9444f96b22c9422143f58b06) (q (ReplayFast.packedGroup 6 0x7763888af883b72d7452188f3088e093c4638627135e2cac5ac417f8c1e232a09ec8e5067504a67788338804f009c2ae8b25047d019e07480eb0d3d009e01f8b59053a077c5af803f16b20a745928b5d148623cc56488c7049e2c741d284f702d60a745ae8a43007e23cc5aa8b59164a04a458e83a509ee0e841d188c7159205fc123850905aa212c2e281a500ce04f45bc83ab07aa009c40d82fd16521de20bfce9f02522d4c14e8b5d164e3c7401f8b590b3a3a2467486211b820af40708b5503d6271431d8dd51bbe22bc334882f19fe2c9452188f31db62d5c6c381db03ae113c3c18563130205fc1e98657163a0e941d183a109ee35d413e8e911d4e077421e84fb065a13320eecf9b075e29dc0ee837c83bf2d6c5af8b5d159223cc471891f1486231c4968191165228b427b8145074a26b4149416b8fd6238c0abcb290c2d04f65ae8a4311e613dc5a988af0cd2231c564892512de22f40ef8b2913f6082439180b30f3904a601f8b55053a2c940948b5f16ba2d6417d8b57163a0e8416c4129807e2d545ac829d164a04a41f682d916bd04a65af8e8919d218846e082bd01c224543d2863b1baa37246ef8b5916ae361c74f803f16aa0a745928b5d148623cc76d8ac9118e16741278129007e0a745928b591252249445e8b5d118e093c5ab896f0e921e1459488ad03de1df452188f3163e2c8455885f102ae1f7c58e83a515221082094c729138e2de46ba80c708ee158c4c083d3025210f427d832d163a0e8c1d084cc82533e6c5938a671e3a2c7c5908f7d15b62c741d28ef109ee04f42a1842d17360b7c58081290c9605ac1168a5f1c020a4216fcb5d0b3a2d5c76d8b59007e053421084ad140a282420986af0d361cac22f84cb02510b661238b5d15920afc4e38b1d0b920e8c16a85c5109624da15fcb5d118e16ac0358411148623cc198892712de243c4c48b29036e24dc27b85c910362bc214ecb25163105165ae8a0b02890a466e08ad51d3e3a2433e812308fe3a4477283391df60cec03c8f0708a616b4314860684fb2b4459d83c884f70b7c3d641299b0e2d5c67486211b820af40708d7504e61e9431d8e9f1de234045ac8dd5057e04a42b18e9112060f4c7538339075e29dc2c185710a8a1974529846306f9093e5218a7114e60644124c96f1731082607380fb09bd07ae5a9882f19fe33a46e481c303d506166ba808f1b820ba412741458c5e143a03cc8d50cae09dc331827c80bb0cb440e4043828a2d7201fc05d00862c945b08b5509ce11441248669007e08cc118823709a22d64425804903ce2e8a01fc03f164a082201fc05d007e010c592824916be09ec3258a57115e01e40238b610a8615dc58e839716ba10b4221818484f72d845aa857704f62d82124cb2516c2010c5aa805d16a60924148408b8316150c034808b145d0a465928b610aee010c5928b6116aa01745a9827b83d22c72132c669174509264ec84d0843714ec226420988862d620f4c247041102966748cff089e21d2048c2d90319010e01f805d19d218846e082bd01c2010c5928b55014a2d7c7448b271e3a19a422186391efa16745ac864b008e295c0c38f9b115e2d84216854306f23db46e08b4718123bc40f48c0916c2150c2168b47164e3c74334844316b2192c52b81871f3622bc6e08397101620341198b511c0220b42df810b06b61f8401987a5175602442b184ae83d33b6c0c28b511c02042c1ad80330f4a07a2052cedd19d218846e082bd1d122c9401f805d00862d745aa8e0106b60384052418596b226c45cd85a516ce1d8a052cb61072e091c334844316b222bc21683791d123db45a38b271812080c57f8b5f1de23c74286823316a208dc023882d021624fc2d680330f4a2eac7cd8e911206158c3cd88871efa0fa2021c21b16be1e340528b271e3a167467486211b820af47448b5316aa2c945b0805d1c020d6c2218dd5030a2a4c2b18ef11f360de47b68d7500863a443cd88871efa168c1f486d7085a0e5c048422b96b222b436d81ee814b2d4c5aa8b2516c2017410d8e01088637540c28a9316ba0e5c593842d0f1a02444058f1d19d218846e082bd1d120d6c2b18f9b006612ba048c29d048e153c0c58009072a0a9c2d585c5065e1d2c11b80a50b160fbc048828f0ced086e02e8b2516aa061e5b081c1085615d425e8187066a0cdc1d187c684271f5c10d41e18cd222bc2d340b989c211a423780b9095606820e6ca5d129106166808b5319d218846e080e10f4a2e841a281c30c52291a01fc05d007e2c940e68b550f1a2d842a1842d031611ac123845109ce2d6c1c78b1d047e0e8c16a84791096019c13283d50309073601f8b2516c2150c2168b3f16b601745a98b550316139c228824706ee276420885ab09d6134427c418596b60c6428483710862019c38584688153006400d82ec807f2d7c01f821300ba2d6c5928b61085a2d54593824719d218846e082bd1d1238041ad80e10f1a08ac1f684110b5604fc1d182d50b8a212c02a8b610a862d6c2168ef10f1a02fc7cd84431baa2c9c78e859d0cd2091c7008e890a120de474f8f6d1b8201ac1f684110b560fdc09f8edb07460b542e281a50ed602a449b899d0b922e840c28a93039a09644c083d303c20d3c0858dc91bbe11fc7be83e884572c945b0805d16b62d54778878d017e) (ReplayFast.packedGroup 6 0x18846e082bd1d1238041ad8f1d01c22d4c67f882f0ea6042c6e487a5175635d40198ddf0ac6240c2cc83d30cae048c1d741079b8229dc1fa8122820b08d411b8b5b0b8a2b245ae823116b201ac1f6884b057e041453640f18012035c11a823700b201e45ae823116b200fc17d8b5b0b8a1df456488c7115a2aec55989c716aa17242dc80f10822041c5ad80010abe06443a48134820f29b437285ab08f903c603c8b5d007e016400480d715762d54119823116b222b456489c705f62d6c27d843d046a08dc2e2877d0aee2d4c33487530d4612840fb806d0abe133203cc0d70aee035c1cb8009046e08d403c8b5b0b8a03c41ca82a281e32c94078850d040503c603c8b5b19d218846e082bd1d1238041ad80e100b21df4004823301ae08c45ac88ad164a0e5c5dc8235046e171413a8d7504e61e945d5856300663a443cd830f1baa37246ef898516aa33fc25881230da204a45a9822503ae041c7cd8e9f1e3a00fc14a882d0e9216b407887b50f461ecc6c38d9d048a3b9c0968edd118e093c28840f1959203c44b788c71dba0eba083c00901ae08d411b807916b617145aa843d09f60e5426640f183ee137c35486a302dd01e602c80090466035c1188b590efa10b45dc8397101a00fc48f8b21163e2b2403c80d7001208cc118803f046e08d43778107072e03c415182e309d1041e012893f16a901e623d86cf0c9222640a08a8116f101665ab800901ae08c45ac8237046a00fc02c8b5b0b8a142403c810712120fb417e8a6d034a15dc2d5806b08222d7447988c714862b244c4877909ee2ca45aa881b057e2de2083cce90c42370415e8e891c020d6c5ab8d89081a002406b80e10f4a2eac2b180791db60f4c5ae859d00b23a7c4c08b5b046237546e48ddf08fe195c0838f9b16b23c745a9882f014a3df40918b551aea3b941088b1b048a2354307827710920a5c2bb859d06da184c778860c80f3035c2bb800901ae08d411b805916b617145ab807907da0a9a03cc00901ae08d411b805916b617141128e8916ae33a43108d89081a370407087a517563a7c4c081071f360af4700835b0ac608c46ea8dc91bbe2d6478e803f04662d4c41788af0c960a945d180a50b0e224c3bb812316aa35d4748830f0da208441228ee7027a2c940968edd0b3a3df4590869700f23bc477d4059807e041c00480d704622d640a28577001208cc01f80d70462041c7be891f0b262b247cd8ce90c42370415e8e891c020d6c5ab8d89081a03843d28bab0ac637545ac8237046a3c7407e8e9d13022a745928b551aea00cc10880c70336297c22b812900b2066c7be8f1d14863b74772813d11aa09dc778846507663bec7838f0902120a5a02cc0590c0e235c773813d025a3b74463859d11e624b43ba824f11c606444c5898d15f22ca42ab8adf163e1fac0a08643112e1bec3878d010d2e184403c4145923e2b245ae81db1486231c479892d0eea1c9c57c81dd11c606444c7898d15be25544ad8b29061a2c7c0a28643035e2e343878896825b04f409488d504ee3df40bf82970765042650b8215042503c65a9866901e103f62e2822501fa03c65648b5916a603c4457864b14ae0a945d18b13161e280444986a306b2101a083cb570012035c2ba8237046a24fc5aa41058b560eaa07ec2a705c605ca078c91f15922d645a981e1115e192c52b8ba3105a0d6451640d7964a2d82013cb2516c100260048b2516c100165a988af0cd2001426c84df094209ba004cb27004e035c004842d16be06cc2bb8b250721035e06b8b250539035e2168577164a0e440138b5716be15dc2168b2510161ffc7b68b5d0b3a3bc476d8f9b01ae2d6c2c98e9d1efa33a43108d89081a1c341828f1d06f23a24347863b1c02193c54983f081af009c5af800901e2035c445857716aa2c9458f8b21036a202c5ae8633148621c42218b590ff2213c4638aff07460e8416a884b0b8a180c5a98411126e172425f86bd10fa150c1e585ff025a1d141668387032202ec5828311154e2312004cb250aee0f040044097955622ea004c097137600245ab8097052500265ac88ad004e1fe4445877d110219d4456800916bd03062b183d3062d025e04b8b250885025e5aa8b250aee025c216880a812f009c76d8b590b3e33a43108dd5060e3a24700835b164e3c746048b251f36222c2bb809716b219d443e800916bd025e1348b571b1235d404b8b5f042201cc3868a610d1e1d741e2856307a60de47788f7d062d002601387ff16ba290c319860316a61fe45908b1f18122c9c4458577085a07fc1d2811701aa170408281070e2e1af42a882eb11ce1c54084895702e206a456182d5117625145ad8ab100c603f42168a4316a615dc0d88ac3117625145ad833115621044284800907ca0dd42f681fd0182125c15585e7082907fe5928577163905c65ae84130411045e5ae863314861fec0ff874d167a05c408b82cd058d07fe5ae82d3148618cc39181a305b207fa18bce8916ba3b6c3ff859d12063db41f442e996ba10b42ae83b907b10b7e5ac864310a2226216cc553137d0a765ab818716a90a4e0c38b5485232d743198a430ff62d640d98681118e0ab4473881e84fb23cc58587330e7213140d1422d92ca23d2104ca190b9507ae674891510ae298468b8d1502b61c4c4ea40278aee009a0efcb8d0a1d))) (q (q (ReplayFast.packedGroup 6 0x294c0778a2a81830f046ea83791eda3c745ae8b5f0b3a3bc476d80971efa00241f480c108b6039c0778319082223ac4c4872281af10b43e3825305c2145423c8a7881832d745af859d1de235d45aa80bd1db6025c7be800919d23db44f08379085a150c17283e9006e294c100886880f7025c004807b093502fe162884504b902f65ac8b250885028e5ae866d07720532033c3b900ce262204bcb2516c101661c0831c808337045ab8ce90c4236242068dc9089e035a01bc15b0435009e5ad8e9d07790026004802704622c945b0402796be016402087ff1eda2d742ce8edb004e2d642cf8ce90c423754183803700123a245928b271e3a025c0d9837916ae36247be840d0e1a0a84081863b0ac61cf41e986570cbe198c05e8b5f00b2025c0d980a2817b3e6c0788f93136a2354778876e812f00dc5af805900822d74438809716ba2d6c48f8b59118e1efc14882d3058a26ac340822b102e26fa04bcb5f00b201043ff83791efa025c7cd8b5d006e2c9c78e8b59164a3db42ce8edb004e167c67486211baa0c1c0048e8916ae3624206870d0542040c31d85630e7a0f4c32b865f0cc603c47c989b511aa2c6c772819b0065025e02c803716be01045ae887101462d6c48f8b5d0f7e0a44162868101de025a051cb55164a061c5ab4041968e009c0048059006e2d6c5af8b59017a0104051877d111611ec3378bb681472c9c78e8b251f36167c67486211baa0c1c7448d75006609cc38682a10206028a020cb5500822c9402c8b57001200dc01380bd1f3633a43108b590b3e362420681031d123754183870d054218ec2b18e89164e3c7425780328083009c5ab803716b6164c744805916b2167c67486211baa0c1c6c4840d0e1a0a8431d80090206158c74e8981153a02f45af8f9b072e2c941dd850d017e037476e8b270e7a3c7409480c1114222c40208b1f020e092c232803281832d6c5ac8b29164e3c7411980dd1dba2c947cd813101823c244f3874f12ad03062328032817f02f401b8b5b00b22d7c5ac8b251de2009c216854116ae08442c98e890b3e33a43108dd5060e3624206870d054218ec00481030ac63a744c08a9d072e222c1198b271e3a03f406a80ef03aa02fc2d68d01008219540be80c11dba2c2c13e8298820f2d6c48f898f15b20b0a07ecac911762b2448f82ff145a2de452482eb049a0eb2060c05916be2d6401b8b25001233a431080270b3e2d5c6c4840d02063e6c06a80ef0b5a155c2bd84db08c902f601b8b5b123e00dc5ad80270aea02f4571803716b601645ac800904662d7c0138575017a10f41cb8541101a0b7c0d988ad11161654377877d0fea08f205fc8510c86088a05ecb55004e2d5c00486ef097901f61758aee806f2d545608577006d01ee0dc8b57038a222c134832d045900de560800904622b040048037065e0ca4536403796be2b0402c888b006e2d643be826911ea0e8c1d080090a4a01ec7cd8379036603f45218633044a180c5a98411046622b43fa8b2713121fec2ab8ef11e3a38046808b251efa01f405e8ac116be0164445803716b21df413481b301fa290c31982250c062d4c2088009046622b43fa8b2713121fec2ab8edb1c023a246ea8ce90c42167c183835b1a022c9405f81c31f36040c2b183d3020e00ca03ecedb1d123754674862100b22d642cf830706b6002448a885702060f14060407b89f6133201bcac1001200dc194832f14d900de01b86731e3a01641128e011d123754674862116b2167c183835b00122b045ab8d89081a040c2b18edb07a619d477888f507420e8c425851f0a4a02fc7cd860316a601ac1088d01164a0de42848441001233a4310805916b2167c560810316be3df418b8a6d09b601542bd815b05e900de02c8b590c062d4c5ab806b111600241198ac5056e01ec01b807d111101ee004805916be2b045ac888b04662b145938ce90c42167c5ab8d89081a040c0198e891d221e6c7008dd5060e0d6c2b18887056e180c5a98b2500662d5c05f8f9b00d614240f1807b020f041c1bc8f1d1efa3bc418b4107820e0a9a07ecb4716ba002408c812301fa08ec11c8b2711fe03ac1cb8b25130d03f6091811901fa1df402c888b16ba00241198b59115a2c9c3fa841103b20cbc1948a6c82472c945b0411981fa1df402c888b001208cc3a98b5281fb2d540918b2716ba002409a80fd047608e447f80eb164a2bca07ec009024601645ac8603026a2d7459380fd072a04645638225065e29b208cc39516ae01ac1cb82b7023201f40e540fd80b22d643018b5f026a2d740918b27001203f415b8ac7044a0cbc1948a6c81fb2d5c284806b0466078c03d8037054e005407e83ec826b0164091800916a6180c1188b5882472c945b0411996ae2d4c03582b711122e944be410985ce1304569854d08e1041e1ce88de80f30a5c335807901e10416082811880b301645af410599d22d4c67f882f0b3103c630c8b470811035e33e821116a901e61bc8f9280b32c9c02c807916ba002406b823116b200fc17d8e9f1d1200cc7488ea71aea2d54592859d1db615dc6ea8ce90c42370415e8e0106b63c7407080f11f36042477881051b0e24546e487a51756377c2b183d30caa031c08383ae821303c47cd805900f22d7400480d704622d6401f82fb1d3e08cc592877d0b3a3b6c2bb8dd519d2) (ReplayFast.packedGroup 6 0x8cc5d1897f063208a40158b550092139c0f3402d88860a82002c02516a60014301803e800b00945a98669004a2d4c3018e011b8200945a98b5d16be025c0028ef107420e8c5938f1d008222e40eb8ce90c4220bc67f89150e1a35d4047827f16aa2a5474f859d1db6013c00480270b423df454980a5078609641bf810909ce110c6ea802d020a181c4258436800b00945a9860319d218840128b53105e33fc48a870d1aea023c182804116aa3704013804f11722d7c5ae80090632075c59380d7027202341418a9504b2025c1fd8f1d04fe3a7c2ce8edb0b423df470080a501ee030c58e82311baa00b477881090c0e041431b8835000a103c176413996ba03b40778a1300f629141f540d7812e0094013804f00822d7c0048b5316ba0c645938ef1135e26ac0e98f1d117233a4310882f19fe24543868d75011e09fc5aa8a951d3e167476d85a1060a3df4700860315263704052828304b20dfc08484e70a86110c0c580d704ea3754024829f0a42041209ac65f0cc604d2020c02516a60104301803e808301045aa40e78cd60f3a020c009004a2d4c5ae8b5f1de22d5c5938f1d0b3a36242278ce9105e33fc48a86210e1a08440738edb009e009c2d083051efa2c84700860315260104141816106fe053474f8109027235d2084c10915321dbc46a827714b6296477d8849028905365a986690c9622bc2c388c70846053413186f9161e25ac4bd883d155e299a0a2c2970cd603f40a28254829b2d4c325835112e6211a046c27f032e0e644ef8b44809f15dc04b40058a12002418c802516a637ac3148637106a0a1400282ed03421a44250805f009e1bf4046413996ae362409c414585720de408c413984222c5a013cb5b004a009c54a8b5e804f2d5c0048027012e0aec5aa402796b600940138a9516bd04d607e88d504aa26d408c82b88263004400a8a74825b203c34c81f882533e5420d41239f260b0208ccf93093d0426749879a81fb3e6c16b40f1953a0ce2075c653067103a654e8654811f023c4e240e794c22712063ca771dcd03062268108814b06145aa407993a20022033c1e116a5011e28381f2804f2c940128b530c0600940138e010081009e012806719d2188467f8b53105e245438687fd138a011c5d58026808f025c0608b27004a2d4c5af864b16b6295c6e08f1d19d2188467f882f122a1c346c487fd138a2d5c7cd8e9d1efa00240238577012d011e58c823304622eac7008dd50c12011c33481e1115e2c8413280a50b0e224c5aa8d7504222a5c1388457025201e46e08b5b04ce18a42cd8ad90b7501e6773813d025a235476e827700f216744248ef11df5030601280671db60f4c0608e010081019e674862119fe2d4c41789150e1a36242bd87fd138a2d5c18280bd00cd030604b802516a62c9c5af8b5d0aee167476d8f1d19d2188467f882f122a1c346c487fd138a2d5c7cd8e9d001238045498b551aea116c1088b170cae09c41d740bd85060e22051c3c30711019e0e4821116a900965928024806b1b9424d4025804a00240338b270069019e2bb809680b329cc3a4828c805326a44c4402596aa002405e802900ce2d5c5ae802516b62c9c18c841101821fe4456888b0efa1fd44758097131201641f2834b13c101665ae863300b205e2033c09701822c9c004802516b60fb412383f280b32d7458587d880532c945aa8e01004a00245ad80c1164e025c01f8059046a04641d283a10b5600a202cc009012e009406080f11b0e33a46ba80c716ba3b6c74f8b5b0b422c9c78e80e71f36290c5af859d1de218846e080e1122a0f0c32783d30caa1e945498dc901fa0c64208803f00b22d745af859d1de23b6c0128e9f00122d6c2d08ce90c42370407089150786193c1e986550f4a2a4c78e8097074a262403389dd079a0d1c1d7831d0fde04e441d4059805219d402c87a90d86229c1d787ef0ab60d9c6804059812e03a4075869f1b0e33a46ba80c716ba290c6e089151b9200fc5af80590cfa0f343c880a280b302f4012800916e6295404b80e901d61a7c5088d8719d235d40638b5d16be16747788edb1d3e2d6c2d086211b82038448a83c30c9e0f4c32a87a515260fec18c8411075e1fbc303823f088615646ea883b14be04e410f805882330c644ee82a3069605ca014cb5f017a2d744638009004a2d6c18c84110182025c2bf83e5068e0d2c18e802900da018c1bd817d05aa0bf40d4877881e32d6c1f680f081fb00240128b5b0182025c5ab83ed16aa03c61238b2707e5039e5ad8319087a13ec18d81bf12ca06f44ee890f05f205cc1a1837a818315dc04b40b592ee120203dc0b516b900de45e8ba2804b025c2bb8097164a2d54004802503d2276406b4025812e00dc5928b550012009403d849b12ca06fc06b407b817a00dc5af8b5d118e00fc23d8b56806f025c2bb8b2516aa025c004803703d2276406b403796be302444580bd16ba2d5c1348037125a1b9a01bcce90c4235d4139870d16aa02f43018d0116ae361c06381eb138a0c147008a930506222c3fc8b5f18122d7459388ad0fea2b8c5928f1d0c6616747788edb012e3df40048f6d13c20de421685430782062c17280371baa06cc1e2846b02c2125c1e986550cbe198c0608f9b00f62aec74e816d08b61dbc46a89b51f2611cc29c8f7110923bec77282710bf6)) (q (ReplayFast.packedGroup 6 0x1cdc3d7404d923e260c002804d13062d742a08397000a001c05087cb015a0a6c058818b0396212c1c6825714da01dc02286910b6d01365ab877d15c62d7c52b8b2716ba0e5c0e581db132a013213dc1b7173902c65ae80ad0a8e0e5c1fc80b084f308c4414427584621b345a8413182620ec2112c00501c61d62101c013072e151c2ba8235044905fe003817e83c315d40f041b1800a15d4101403f96ae1df401f40fd81fa06c2138ca350d9507ae286855d0bed011e0238004804b1f8c592802483ab07ac5ac405783aa2c9402b407d896601f2107c007041d07a60f488c8837b03540de40af819602ba014c029078e2d82024c04916a50236046800483e30cdc0f8425f84f20012004c00916bd08662168b250a69076e21d8b250d71073e1cf8b250da507260e78004812f072404b41d792e225cc24041af92ba06ba020c219008105763d283c310c503d6205848e8107020c246404380860e844c1404380860e5c2b5404393060f74138826d16aa2d7c0028709048e2d5c06f8b530c9622bc33a80f500860a6c0ed822d0e8e057412f40f596a622bc563404396ae03d40eb80430aa621ba139c9b504cf198c07e81190363099c0d842718ad60e8400282350e1109be11a82d484db0e942b74267964a0ae2046cb250119033659280cc838f2c940e3402b964a00aa027cb25009d07560ea8b60804f2c94013402d964a00b207ecb2501f90106592804084bb2c941e04259964a261a09fcb25027d0956592897e84a72c9442d423f964a08fa126cb2509e1092e5928a26848b2c942fe4243964a2e2a11ecb25163908ee59287c684732c9458c422f964a11b2116cb25088508ae5928a7a84532c944f14225964a12ea111cb2510b9087e592825284372c941ed420d964a14aa0fccb25064d06e659285fe82af2c94298412996222d82091cb250a5103360dc8b60811b2d84066808d041a2d5a066cb610aea2c9c0fc832307fa0f8c07289d6811b2d840668543011903362198b60811b2d6c5b085750a5614a45af806f15c62d841cb8b5d074a14345ad8b5f123e1efc2ae8b59115a174404688070c921d8a046c74716c222b404680cd0bc623f4094408d96c20e5c5ae8b5f011a138c0ab408d96c20e5c5ae83a307420e942ba812280df295c037808c8433296410ac21516bd047e5ac8b530c7e047c2fb4047808e073c4a6828f008e25345b541bb8efa06ea102c19316f608140d0406b856e22bc5a9841101be01ac57d42159de2167451e40db81b60b2a109cb5500962052107c0a1048e063206bca0501ad08265a98b59111e2d7a102c0bb02a102c605883b08407001c0e080a1127d04965af8b530cf60492100c1a7149e163a091c543000a048c16741ff801e004419b824283fb0ccc16a411f823e108a0fcc005001a004c07185e882a305445a941c796c22d740e3871e824b2d645a9882d024907de2a1850d084e20345ac415182a2081202bc50d0bfa015c5af41f383160a6c23041f1837e039440441ed81be16f202bc43d0a4d007e00c801f0042015a084c4d70316131c3cb40b1816207b206bcb590e8e117c2fa404f9db62a4c74e804f01ae04220f5cb5316be192c20088bd0ec507a61d289a90e9502be5ac80d3015d079e47d88c283c702cc3ce8b5483c310cc196864c83bb0a0413d8b5883b71434588823e83b31b8c11741af96be262c4ac895312be107c505811081132d645af8191117a19243d08b5d16be0b4c324843f1736154c21081ae810709b4244407f810601fc12b4007800e0012042c085011107565888b5e83a703843d28ba113322ec20e5cb5d05c61a32044c08904ad05560aa84030241072618383050b3e370407041c581be0f420e1c81303c902862a180a0837706ec3e08b5680f7290c03d41bd81da03bc03d41b988662bfa015c9b50055048e5aa829b00a21baa015c1230f7600aa0dacb5715c624b41cd402b80560ae40d8cb4704a906be5ae82d310721ad20cdc4e103e1065e1af8363091105fe5ae8b5b125a2c2c184817e830f1074162418596ae2d6c5718b530b9e0e6a0bfcb5d16b22d5c5ad8ae311e62c2c46688d30bc6262c17f8601167a1cdc0be816316262c3c520834c811b069c5278660809b19a4026404f9db62a4c141838906fe116c3b78a5f0c0e013c1bc808c82fb2d743188a0b0a1d05c65ae885104321c6a0b7c4c3091902d64bc80b482b73b6c48187c51db62d743b7832b080a12a20a6c4c11711051651180e6827b164c5ad8b590ae2151449e84b70e9a10d203ec5d700fa20e209ccb1b0b8e0cea09ac06b06e5031e46b80c682631154225412985762d52047ce9d0c12023a082c769001503de38e800a81d704b438e40e7904a1a9441f877681af160c29f899c804f235414b802680131dbc09e859d001102965ae8a070ac1025e6eb8b59084a0c1a047cb5b0b2603a2046c8d51df609dc4248663052e0f3a027ce9d062501067b6804080931bdc4524041867a0e9c07e825505720de408c403f95c624c201ac2d30fb6083a012ca59004a04f409a4005800a2d645928442804f09dc07340099dba2962002cb25009e001404b8027001200fc11b8b55093600d44b282f9026100fe0048027009e001404b8b550936259458e402b9f1e04a2012cef101d500160128b530cd2009c04b804f000a00244428b271632) (ReplayFast.packedGroup 6 0xff41fc88930bae01e45618412819f001406780d300b200bc0c7861481e308b45ac40ef85aa08940c6401f8462007a074c00500a20a6c1fe81c481b7167457e40bd8c8e00ea042cb5f1de2021201bc0250cd201e42dc8036816308c412983a30499024e09b88e0811f0d9434280430b1d008e1238b548037008c00d85910bea08cc5a7407796aa062c002829b15a61eac11084c080df0834528848c808f057c02340699ae601963b3820e80b701045ab402f805e2d62023c677043d01060378b55130610b4003854316be16747788b271e3a30245a3822d1baa2d640d880050142091c34e8e891b8235d442680e1060a38041ad829b03160de47b6809316b63a742c9864f008220d40348ba100662a4c3e28981011e050c32f876f11aa0cfc07e81191efa26d2020c005000e1a747448dc11aea213407083051c020d6c5aa89830a8610b412380a1045a2d645a38b271812024c74e8b5b0b26193c48f806f16be290c2ce8ef11e3a37540d8829b06f23db40328077008206dc13d87c109822e442388edb05d60dfc46c865f14aa2e84549873d0ede235419f80fd02323df44da404196aa001c4c18543085a001434e806500de290c12380a1045a2d645a38b271812024c5ad891f00ee2d7c10782d5024607dc11980411486150c0c580050d0e1aac35382750e82250c5a9899305d6016c2644041808222bc33488c30ace099435b836a80833a7400280070d3a3a244c18543085a2d1c09180330f8a087c2ac821916aa062c14d852109c237046ba884d01c20c14700835b16b6164c327806f16be16747788b271e3a07240d88f6d16a6340406f80470b12253409b820b0556273c08182c91302023c12081430cbe04843b783f911aa3b6c02040938ece171401c82d50b1e2d4c09188f509421aac13a40879486247c45d88d906d203bc31786430d4e199a03bc005009605345354075948629aa037cb55004a06c44c14065800a2b4c3d58213098101565a380071b0e2d5c5ad8ae3123e2d7c02a812d1a0200fc267817a80ab2d7c032807516b601540038b570efa1b3c037871d130610b47be8ef116ba16740058b271e3a3b6c70085931d3a29f41bc802d152602f422d808f0ede009c10a8a590f8a3a2403b81b30aba07e203bc06516ba23cc585800716ae2d6c02a891f16be1efc3be8ae3061228ac03b817d1276234a03ac06f0e3a3df4778806516ba2d7c2ce805500162c9c78e8edb1c023db40168379152602f422d808f00e901be5ad800716ae260c216891f16be1efc0328b5d00de021c3c880331486024c45687f91362045a037c00716ae2d6c48f8b5f15c601bc058817b099d02c60038d871a02288c6ba409396b22eec174406f800e361c01f8d0100dd021e700810f0b3e241c51b825d1ba9002e0038d8700160e0c07586031a0101f61bc827280ab2d6c48f807d00aa001c5ad806516ba2d5c5a98b5f1166295c55a88c90e36182c3f6407d800e01545af818516b210f42ae81f880ab2d540038b5716be015411681b280df288c6ba4055800e2d5c5ad8ac1123e2d7c3df806516ba2c7c5718005164e037c21e806f1582021c13683a312ca10f40328b5d000e2d5c5ad891f16be1efc169800501be066416a867f03e2015403682a9035618c4260807d148501be5ac88ad164202c45af8b5b16b22c840038b57115a1df448f8ae300ca2d7413680db04da2d7c0038b570efa2d6c48f87bf00ca2d643fc88ad02fe135c21e800500da07c416a818100de09bc0b8406f84da10f40038b5716b6247c5af87bf15c601945ae80050f5e068c51581a700de23b424b82ad08de119c1388519012605ba06dc78f05520b0c300871b050e26340b18a188163248405882a90f5e068c2f18a4b082e23b43fb82ad12a20562058cb590ff2001c5ab8b5b123e1efc0328b5d01de0b7c34082f10e3627cc4fa8b770589021e560855d087a087a004c143001101960328982810b03a4078859d133d01fe5938f1c80cb2d1c0324077800e2d5c571877280eb197c0264065872e1504216822916b22d7c5ad891f000e2d5c13e8184804b00945aa40618c8e02843c5402f915a07ba012c983005e2d74002802500c22d5c2168397039608ac5ac80650ff22c9c3be8397000a0fe4072817916622d1c03a8a7116a60c541f34065968e090a017c00513062d741cb8647039615dc593802f132a2d6a030cb5d0a820e5c1fc8007048e0284056829b0162062c0e5884b071a117412b818d00ee011435d4025968e0092026c90504cd00964c18b5d072e00140178b5b009a00bc74f8b5b13062d742a08f6d1c020e5c00283f91dba001c5938b571b0e3c743a580e301ca037c21c822f04b22d4c67f8157010e08cc5ac88af0d32203c075850d1d12167c397803300ca2eac35f873f02c218243e284b71efa0de4012404d8c8e072c5938994805f260c5ae8541072e00bc5ac842d045100be4c18b5d0a820e5c00283f9009a2d4c06f8061000a01345a980df13062d742a081c9072e0fe413e8647014202b414d80b10316072c0c685bd0a92011409080db164e02144ba89dd153600bc0cd406196ae001c32380a1015a0a6c058818b0396212c0c6838d04ae011403080770242036c348807f164e081c099897484fb22b4571800501be15041cb8b270ff225d45818b5f034e10b4114880d0e5e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b241fc803f0536247c01288f316f2264452a8ba11526260404280151de2151c1cb87cb00c2062c0e484b5046629b400483b704ae138400f821f018a15cc2c44047916e014c0238b5f14ae192c48f8025159223743a089c11392274c2ea8645129e2abc57c40478182290a022c547172201845a5403b807e0014593839707f22d1c3a54015801a011470080431d1235d4426822b1baa025c1ad8d01026e1c341508a930ac62d4c778803f000a2d542c98b27072e005400b803b1d3a01544c08085008e00243e54047968e087a022cb47048500262ac855500863a2400a800501322c9c00b803b1d3a26045aa829b123e164c7be80ad1e3a0064012839707f200cc28e87c507c6002404a88d504ee01f456488f3039212d4270858900ea048201fc22b1c02010c7448d75109a375404b835b000a037c67f81370e1a0a84549856316a619d45ac8b550b263df404c8b271e3a00640128b5f1de2295c1da873514aa2d5c6c48007048e08445118dc1094a1c2452f80e70c0e059c49c80850012235413b8267052e08541ca80c6801b010c00285470132029c5ac8087085a0034001800d16a6021c21680a716b2010c2a38099003200942a58ad3008200fc03388ba8007000c5a988af123e00640128b5500820a6c0dd803f1486019c4e680770a59003604c8019010e00340028b27072e003c5d3805516aa10b400280e5015a151c1cb83f9053601145d285bd0392062c0aa8121017215240a98046810f029c5ac8005034a0264021891f004a2b244798b21163e2d7c4968b79118e05040c88b29010d02a6012807904c9029e1cb82310495010e0028b27072e010c006800f00222d1c5d74043968e029c0218b5715c6151c5938397000a0fe4058825513ba2d64000839b16bd029e18f8325168e095204ccb270aea0e5c00283f903fe02644ee83350866090a04ccb53072e15d400281ff07f2151c05682030446143420c824d16b22d7c11982370dde22bc297864b105a2ecc5c38675076a047c0d185bf11f204c2021c397000a010c5938575087a07fc0e3836f04860b845ad84490642005c00883fd0aea2c9c16a808d13ba2ea410f823116a60bf428688c316b1010e5938005072e010c5a3875e812308d411b8b0c80bf079c5af4043800a0064012867501ca038c06f86dd16a6010c00280e501c61b7402f8003000a037c07280e30dba009404c898280bf2d6c284831900be0e1405480ab07ae0f5411d40438982010c2848b5b130608b404c8b5916be176c1314043800a037c5a980e501c61b7401280b70086064c1168b590912029c2454043800a039407180190342260c1168b59008602445a381da816f2d6c0028983045a2d645a3809e81332d4c33a822d0a862d645af8263115e192c52b80990206047c2df87c281332d7c1198807100a08344898098814f0bf404c409190661a7c048401980322d5204fc42d01ca010c48d823a813b0e5c1fc88df03b60a2a04cc50d1185018e0538b08807b095c5dc8260803f00944798ac9000a290c535826502420ff403c401981fa007c76d8b5f017e2d4c05b80e91efa260c7788025013a006404f80bf130602dc5a980f1000a0a6c5938b53082210b404c818b0a8600f42bb806305aa04fa04fcb5b013d03f61168b58813f231c23d40199d123704680869901c20bbc700835b000a0a6c0538835077e008400c8f6d164e09e43ce8f1d1baa2e84549856306fe197c03e88d50ede240c019409d803e3b6c00280bf16a602dc5af80e9004a290c4c18ef116ae3624123809f0a121d9c16a809d07da0be40b9832905d62d240938040813f0efc7448dc11a021a6407082ef1c020d6c09687a51526158c1bf81ab16b61cf43b78f7d004a231c5938f1d11aa0ac403e8ac911e6093c0b5407d9eda01f200fc005017e2d4c05b8b5f01d20a6c01280f11486260c3238547164e027c1fc839716b60f442e188c700a6011404e800101fa001405b829b1306007c5af86db0316185401740fd91ba2d5c02040f181be001204fc03b072e08dc04f40b7930602fc5a9800501fa3b6c07880bf16a601544c18b270822001406f814f085a045c2ae80b7028e052413582b3090e200408d835d06c2120a08bcef1130602fc5a98b27000a01544dc8e011a02001c407871d005a2a4c216837916ae03c445680fd1efa2d7c0d981ab096e0efc7448e0100160d6c2b1837f164e3c740128005158e1ffc52186931eda197c13389b511aa1dbc54c89811d3e247c3de82ff021f2b4c0e640fd964e037c02a8577160503c61168b58817f260c05f80f10c0502fe2a180be819f001406f8cff026e35d205fc0050536029c5af80f10c9622bc00f863d085a02840c587cd0c2a08cc2fb8b1301fa22bc00280a70f9a08cc14d801f031618541e5819d0c9607ac2168025159223cc05f8925135629c42f78a670a1621aa05fc8af000a029c3e682330536007c0c586150796192c2fb8867014210b431e8025021e247c4948b5b138611640b9818d0ece2d5c06780be821f00944798ac904660014087842d00862d1c0fb410f84ca01e41fe84d281fb03f408788af000a0a6c00f864b0c2a17dc1e580a70c7a00943a48577101a0b540d280be821f2d5c020410380862d1c0fb40fd800a0a6c43380a7004a0004473892513561c240c68a43008a048415282650d66) (ReplayFast.packedGroup 6 0x14fc32e85a9114626842608a0b0c860624243819d0796006c08e885910c22c4c29181de80170bbc0058dc08077009452180cb049100de013800d0efa2d7c01288f31592004c00c8005006e06b431487911742375c59480dd1486231c6e08d7507c2093c4b787a5109a024c09b86a70a222de45d882c50ef233fc250850b0726361c17e8134806f009c34a802d001a2d7c0128a431aea231c456877d11e6004c5938005012604dc68086690216033c1ab8ba3160620144b783e1058a1ca435884f70e45009e5af8b4700421ffc6e080e1109a35d2010c013164e00141cb81cf16061c0c10f401396be0034010822d16b22d6c0098025118e11ea010c00500421a745ab4021804e34045a3800d004a1674700803b045a01546e08d75109a03841508a930146375404b8b5500262d6c0018edb164e3c7439e8ac901863df4010800d004a004c1168b5b006d00865ab8d890042084451180431de2013a013c669008e01145ad803f123e295c58f822d16b22c8402a8dc11baa00ec3a180131c021b5410b8107004e241c3148b3b0b361c1c1864047801a0094009803f11e62b245ad891f045a2d643258a57115e24b437985e1117a02a2013c00d1efa2d6c0018edb007601546e08e011aea213407080a3004a167411682a115261cf406185931d122d1c74e8b271e3a009a022c00d007e3df45ad80031db600ec02a8dc11c0235d442680e1014600942ce822d05422a4c39e80c30b263a245ac88af163e2d1c5908b5500263a745938f1d19fe19a439a8a010042085c013c7c514b204e410a8026807f19a45ad822d16b200340128013008a08b45ac88af18122d1c5ad803f000a2c9c06f8b5513b2091c04882d5161a026c2bf403f96ae2b8c2f284f5007e1bd40954045836a1a7400240439a0237045118a5f0c0e18a459d88ba807f2d6c5af8a570b0100ee1168b5916b600146ba81f5026e1df4680866902161d4c4028807021a2d7a009c0551b8235d442680e1008200ec01983791efa3db45ad800d00322d7c00a8012807700340188379085a3df402a8f6d045a37545ac8b5b00063b6c6e08b271e3a00640128e01000a2d7c778859d16aa35d402080150536062c4268b571b0e1d0c07088ad0eda028c0098a9306fe241c32f8b3b00fa275446a80e70ede288c39e8d010116139c27f89cc80631df402d402196ae36241088144802700340128b5f0b3a3bc45ad80031db601546e08b271e3a380405187a506fe2a4c32f845b009900361168b55001a06c45ab400d802610f42ba850d043e0e841d1800d065a13ec2668b54802f22b405a81d7044e12040808b5f0b4a107c00b8b5f02522c3c589839716ba28141698b1f0e55005e5a381290a1a10b410f401396aa15d4006803116a60cb427d843d164e00840098017099900c6006832d09f615d421e803107460e842668b5480632d7c0578b590c96003419685750efa00c401d88ad000a27f406c803f0aea08cc066403f807e00340028b27060100fe27682c503aa1d8c092820902ca05a42ec82510ea21d9433a82d1093a251a018c57516ba0e5c018850d043500c60068b5d04be2d4c5af80af0aea2d64196864b072e00144fe80310bb213b41fc8547015a0ec411c8233105a11542d7888d013900ee0f0800c806322b400284ef003e096a006cb5503620032015cb5f16b22d4c39a80af00be242a006c00516b22d7c5ad80110aea0034191808d046a2d5459382db037e07ca008c6750d110036006803104662d7c3be8b59115a2d6c377857515c61e7c593800316ba23cc11b8235000a1814000801107420e6c1228057040227745248127123e2c840b685bb05a6190c08a81eb0a1e2c1c0a0400d80aa00c41198b5f16b6000c5ae859d1db63bc474e85931c0237046c381051d120d6c327837f0efa3df45ac88ad1baa00347b6837900fe2b8c32f879f0cc635d4019884d0f8a074c52c8a93042a3bec0ad82af005500c621e8055001a15d4002823d07460e845aa829b0316135c03189650062181201bc92d16b22c8448f8ac911e61b6c4638b1f16f20504017400d96be150c006843302122d52010c00503fa0c0200fc675172e023a00ec0d501da01ec5ae400d8aea00345ad801d07420e8c1968b55087a13ec266401d964e15d4002800d16b60c045a9843d09f60bdc10f855d16b2124c041823304790036006822d16b10036116800d16ae10f4456800316ba23cc5938575000a24b40da8b5509ae0074180896500b9007626b8005001a2d5c571877d123e10f40018b5d004200742ba80550f7e028425a82dd0c0a06a40c18235051226c42f18088802b35d44268b551b0e2d5c5d8880f07bd00360068335066e10f42ba81c105aa08ea006cb550aea12f2004c22d16b1000e216800516aa0a6c04c8043123e02b401283f904562d6400481ed16a6000c4578ac9001a19d400a822b16b2192c5af401588461a9c4e3400d81320094021800507f202b45aa829b001207b400188f3159208ac5ac8b53115e012c006891f116e180c4e380bb0c8e00dc00080ee800708ac5ac8009013200140218547000500261158b59000a2d5414d80990086247c0568547003200941fc803f16be0054457864b008e010c2c98e011d1235d4426822b1baa025c1ad803b1d3a193c02a8dc101c22d6400280ad013200640068b55008a)) (q (ReplayFast.packedGroup 5 0x8cc11c896f00162b6c57088ad0a1a23cc56480051486271c00e87250d621c8c06b85d6802f003400580090aba2d64456877d004a2b240028ab111e6271c03c86931101002e5a3801b001a00242ae8b59115a14343be8b5f004a23cc5648013164e001400f80df08222b9c011800b16161fe439782df085e0c240d1849912de214c07980f911ba1cc41348b211105002e006800b019200ea005c01f00360034004855d16b214343be8b5f004a008445e800b002e061a005c00d004a2b24479800501be004c208802316aa2c9c0098411000a2b9c002829b001a00242ae8b59117a01b400588ad0a1a2d7c59380251642009c4798ac90dc607641818a63097205d451d81770bae250435840278ec6192c0098411000a037c5ac88ad001a2d7c01288bd0ec602ec3248151029606440178059121a063c07f803c80470d4c07d833104e1008606980d10931007e00d800d001215745ac850d0efa00945af8b53015e177c24c88c680370034012801b049e00340128b5f001215745ac88c6803700242ae850d16be006c006802516be00242ae8b59118d006e002800d0efa2b245a38b2700262d644568abf0662007c28881a90e9202bc5aa848116a61d9c0ca401796be2d1c13680090aba2d640098b27000a192c3d38013001209b45ed8329065e2d1c11d400b801a00242ae8b59115a15645ed850d0efa2d7c0098b27004a001457186cf005600445a38a730822002c13682c503d200a415a819f0bc60ffc3ba895312b2262c46180d90176190c040814b022207ec0e881968017004c004850d001a1574012802b08221df43678a73163e2d1c0028b5f16b200445908ae3125a247c4568bdb11e62b24593801900420d0413883a30b8a002c1448197002e006c5718025006a008c300401b887e190c32482ff102206444a385b50ba225b400d402195c6247c5af87750e52254c4ac895f131a174420f87471412145a00dc64913d606442f585b50345005e456812f0045002e5718b5f12e6178c4bc87710ee50026004800d0efa002c3678a73168e2b8c216802516be24b40098005115a00440108411002e10b45a3821f074600140098b27047e08d401c8b54802f006c2ee89730bc625e43b982c5083e19241698747002d00865a9890b0e69006e5af8481033a006c0148271035e1dd200dc36306be120a005c00b16be1ffc5a380208017002c5a3802080170034700803715263a24013800b06b6158c2168543041a08cc1168b59115a0de474f802516be167477888f31efa004c5938f1d0032001476d837f003610b42a1820d0065006e3e289030ede235413b8267052e085452c8eb31d6a) (ReplayFast.packedGroup 4 0xc74f80011eda3df47448013164e3c74700802d02ba1d0c549837f1302197c23f800a801f2a6432f800b8016036c5af400396be0014000800d00822d5c1168b590022000c2168013164e00945a3800e8007380400680011aea2134020801916be0054386802d15263a240018edb1de200942ce8b271e3a3df47b68d8701ee0d6c2b1837f0cbe01f446a876f120600cc5e8826d16ae2d5448f842d0062004c116854316b22e6c45681af002e006c000800d045a37545ac800516aa0a6c7008d75109a010400c8b5f002a1c340168a931d12000c76d8ef1004a16745938f1d1efa3db407b835b0ac60dfc32f807d11aa1dbc481803304da37043ce87430166241c52185c10ff621fa00dc7411486043a00bcdd516b2167c3fc807305be241c4ea8a36801f07dc09f84110055002e46a807c8013004c593800504aa003c4ca400180122d5c0068b5f002e002c009850900320014216854316aa091c3b3820f05aa0004194817305f222f41798459090a04ec041806b00de2d4c28680df0822081200bc22d16b1002e00680c9007500260068009019200ea004c00d001215745ac802516be2b240028b47002e08cc4028807058a25bc3bc8239001627bc5218b2f138d002e00680090aba2d6400b88bd163e2d7c0128805058a201c3bc88f7168e))) (q (q (ReplayFast.packedGroup 3 0x2d1c00440018002150c1168b59000622bc006842d0062004c5938025000a001c0008040800f2d5c4078b5519fe028414d818b01be290c3c08669021602f45a88357110206e40f184a3022622f45af850d140607a447380a50c96175c0ee82d30e8e2d8a001c42d00262c9c0028b531a02037c2088699168e2b9c76d813f074200440068025000210b45a38b5f0b3a3bc45938b53000a004c2088ae71db63804744822d1baa340434c809706b62d640018e9f1eda3df478e80070ff22d5c6c3880f115a06cc075802d027a2a4c327898106fe003a008cdc101c2002c09b8069101d002e006802516be1674778822d1baa) (ReplayFast.packedGroup 2 0xff40098b270ae627fa001cb47001a2c9c009800500020ff43a583a1004a0c645af81e913722d4c03888b5045a2d645aa805109ce0a6c0c5800316ae2d4c32588af004a2c7c521866900921f4c0de86a10df212cc39188950385000e0098065000900061168b590006180c0008dc100261da40058edb072a)) (q (ReplayFast.packedGroup 1 0x4c002822d013e2d62001c01300020c640068b27003200140018543000e2d5402883fb0536139c0c581e5085a0c2c2358b47043a03d2003c0050002) (ReplayFast.packedGroup 0 0x260c5a38b27002600140008003072e0ff4003874a8007000c5a380078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000840000020000800100020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000840000020000800100020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000840000020000800100020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 172, 187, 205, 230, 235, 251] 0x8000840000020000800100020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
