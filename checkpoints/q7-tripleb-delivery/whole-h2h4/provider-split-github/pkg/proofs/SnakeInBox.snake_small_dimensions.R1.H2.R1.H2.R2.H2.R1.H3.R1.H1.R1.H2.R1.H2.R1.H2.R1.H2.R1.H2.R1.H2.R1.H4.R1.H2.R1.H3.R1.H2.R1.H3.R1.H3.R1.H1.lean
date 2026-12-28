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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6a426c7391631212e39c8b1690931ce458a46cb8d9628d2423c6cb146521063658a3090731b2c51748378d9628b2255c4ab144d20d62558a24906712ac511483189562882417c4ab143d1b463688a08905b1b44503482b8da22812413c6d1140520963688a009043002c4fc481f8eb2268a405c759134120263ac899e900f1d644ce48058db22602373c6e712e11fd6373896e8dd31ba44b1475b8dd2258236ac9530eb61b544a247ef8eb62502256c839095907be41b81ee83cb20cc0f24081906e020203fc83700fd01de41980768fdb09fc13747eb8a5a126c27d47e188ee11e4428408f811e189a3ebc0e310751ce6588800116251a962c985950b2e166431686a30d4a2142144c715051209ca371c149107d1b8603680688daf20f427d88bb09f11b4e4bc83c512f51b464fe863313fd12ae50d8a1d020f12ac083883e8d9f282c4438a0c899b28dc51c8121824204ac41e84cd107d1b2e51486591455033e4f489e7110626f2063c9d1018e274a005c00b13c627444e9845300161d5c3ac89e3019e264c4d189b500161d6436c89e3019e27944e489cb137a26c44d087d71321114e4d3887f1351033e4e989d1131221c44c5400b8fc2033c3ac89a50eae265c39c89870dce25dc22986cf0da21b4c36b86cb001632ec65c89068017002c48a46cb8d96248a36bc6e112591b4e36b893a8da31b4c4a546cf8d9e256a229c6e312d1033e3ac87570db21b9c37489b91376269c4d489a3132626544c4898b130625c44b180cf0daa1b444a18945127e24cc1a08930819f254c4a6894f019e114a3f0c7590eae1b644e689cf137a1d744da89a3132a1f5e4c0897910da25ea3aec9bd134e21e44d4475b8eb624bc31789308eb71b44499445388a620ea3acc9990cae266a3abc6d90e72261236cc7570eb21b6436a86d112aa255c4a78943128a24fc499833d12611d6637489648eaf1b9c4b947398e721ba437189668e731b9c4ba46e992ba000c4af46e792d618c44b646e38d9e1b644ac46cf8da61b3c4a446d38dae1b4c49c46d78dc21b5c49546e18dc21b8c65c8cb712091b8e00589128dc31b2c49046d98d9e1b544a346cf8da61b3c49b46d38dae1b4c49446d78dae1b6465b8cb512051b6600589108daf1b2c48f46d58d9e1b4449a46cf8da61b3c49346d38da61b5465a8cb312011b56005890e8da71b2c48e46d18d9e249436886d3196232bc47e46d38016242a368c6cb12311b3e36786d1196632c447f46d180162432367c91b0d9720dc48b400b90662422004c0091172002a362c009116e002a357c009116a002a356c0091166002a337c009115e002a003c009113e002a002c00510c2001a32cc00510be001a32bc00510ba001a001c00510b6001a000c00110b2000a319c00110ae000a318c00110aa000a317c00110a6000a316c839106a2132315c8371066212a314c83510722122313c833106e211a312c00b10620022311c00b105e0022310c00b105a00222fec00b105600222fdc827001517e6412800a8beb208400545f3903e002a2f8c80b001515a6404800a8a67201c005452f900a002a261c7ef001513063f6800a897f1fac00544bd8eba002a25dc75b001512e63ac800a896f1d5c00544b58c66001a259c631000d12c63178006891b18b4003448b8c56001a244c629000d121e3138006890b189400344838c46001a23dc621000d113e2fe8002887f17ec00143eb8bf2000a1f4c5f300150f9e2f8800a87cb130c00343e38982001a1f0c4bf000d0f7e25e800687bb12ec00343db8972001a1e3c4b7000d0ec625a8006875f12cc00343ad8962001a1d5c48d00050ea62458002874b122400143a3890e000a1d0c48500050e7e2418002873b0fac003439b87d2001a1ccc3e7000d0e5e1f28006872b0f8c003439387c2001a1bec3dd000d0dde1ed800686cf0ec40014361875e000a1afc3ad00050d761d5800286b70ea40014359874a001a1abc3a3000d0d561d0800686a70e7c0034351873a001a1a7c39b000d0d361cc800686970e5c0034349872a001a1a3c393000d0d161af800286870d74001434186b6000a19ec35900050cee003835700090cde003835500090c7e003835300090bd6003835100090bce003834f00090bc6003834d00090b56001834b00010b46001834900010a9e001834700010a96001834500010a1e0018343000107d60018341000107ce19e800883db0cec00441db863e00220ecc2f50011075e179800883ab0bc400441d1854e00220c7c2a50011043e0fa8004821b07cc002410b83b60002084c1d9000103f60eb800081f7075400040f983a2002207bc10f000903d6086800481d3042c00240e182120012060c0fd0001023e07d8000811b03dc000408b81ea0002044c08f000901d6046800480cf022c002406381120012030c0670001016e031800480af0184002403380660002018c031000100be0178000805b00b4000402b80560002014c0290001009e0138000804b00140128006804700140118006804300140108006803f001400f8006803b001400e8006802b000400a8002802700040098002802300040088002801f00040078002801b00040068002802f210c42086130ff6005c47b8056802f21041e18737002d015e42087370786015a00bc8410c261fec00b40578d9e210200bc6d11081) (q (ReplayFast.packedGroup 6 0x18d616c82db109d18563a9883a86fb20ec22f837d08b515463b98842882f1bdc20b86ec8a9b1f2c32087b68a43148441f454b83860f5e089887e81d70b1444582be81cf039c316800501d507962a6854910a1016e2a5855110a1006600c891680af18fc314403d8e1e1c24316403b9112053a01cc6410cbd00de5398a8880571d24391402987921632013c8c308c9006601c803d123e00a40158037007200b401d801900ae016c01e80270c5e0f5c336883d108a1f4c2e6807703ca01fc41f8907117218d449183d5123217bc2c883a90c291afe187884e8cdb20f442289070d7e248c41e87d3077a19b235fc635107d19de37b88d10de919ce48886608cdb21cc31c866083cb079441e46359076070c0734601907a01fc0f2858e89ef0ddc1ca8460892f31ac3568c6c884f225c0cf4417872624121ebc05b0056009c41f8105037e054a150c1bf1225060e073883a80330a8401c8029007a060c00c883d0076000c016862f0fa620f42e6886f077a105c138c271115209b2150c039107a1f4c01c883d0b9a00a40168037007a00ec01c801910de060c31788450542235a177cba3176d0a8641e88dd088a0fec24b8842838f302c3378c0c81b3321c06c41838306245a071c83b0386038a0c1c029005a00dc01d801910de00e441e8845107e015c02d803d0056009c001862f05de18040c185cd1236070c0e3883b07ae235c1fa8447072a20f43e988b90c72211427b807f0542109c2c8861586ba18a430388428c0320f43e9886f0c72198434585c5010618b41ca88d70802111a27bc8730cc218dc46b430991560c22213c6610d160e6c47e42ef907a248c48781c31075060e41f81bf02a6060c0ce41f185de07c2151c6351921036631a8c8e803324543a98917007220f43e98018810b190c32f40198032249448a80d907ae00e441e803d0bd2021415184cb00ed0a8e01e8039003224541eb80d9124a18bc001803b0545079e0f38460882f0edc48142a3854620f445c85cd11ba0edc1de84950c5a180431442a3883210a449781e79182118a0c0c18103cd020e41e85c50105079e2ca8590831f19dc3388660810b105c21384608107135403b40818c2a210a03bc83d09ee0f6c27a401b925220f200cc925122a03641eb8077007200ec02d803d005600b4013802900420074008800d0102020c04280190036079c1518845120e063a150c83d09a2124427a41e587c20f74279418f907a1f4c3a9883f0c7222e4330891903e6071c03c86730cda0a840c781d103ca1afc36341e58466079412946c78d8e1bd2497c4190852118203fc07f10791d563aa892d871a01e2495c3ef07652496492891692530f8c1ef84f283cb210c30a81e4924b245401c883d006e00f401680291249249e39e872b04dd24964228923920e173447f49218c361bd248ac915007a00e448fc83d0fa6173446e891d8942210a48ac83b123923be41f82e710f1231634388c50d0919d633686750cc122e632f88ef0cb91c2e38588508c6b322c3578c8c80f301e441d407f875a0ebc279407780fe00dc00e800d00ed113e1d8862c80f3116c469845c80ef20ec1eb83c500ee01e400c808301010e8630e862881af0fec222407f922e01fc31a803b0c7200e441e87d3006e0f1402b803d005600b401380290c5e21bc45c865f038620fc26587e70f76113c42285cd088a23741d0862907f6235a03fc917123a035c31a803b0c7200e441e87d307b200dc1e2803d003a00ac01680290c5e003426587e70f762114483865f089e245403f491d81ae246e02d802b004e246641f88791116054a48bc32d1089245641e85c5116611141d083f90c5101fe03f891382ee0672483c72b120d243e43788b9921e171445c415382a620fa1cdc39b07ba18b2488c68d0d1e2142487c1a10fae176447fc44511a6110a31ac63511fd21be39e872b04e118d6198886f0c6a00a4015819d121b05dc4224909873a18b2481c83d11ba125424d86290c5a18fc300865e91bb20f427a88dd09e518d631a88ff806e0f141ec801d001a01fe03f8083003201e403b4635806e00f401c883d078a171447f80570052009c1ec802d10de240c14f8635116f0ca44224635807220f43e98037007a00ec01c883d078a22dc26385c5005a00a431784f509ee14b44228907088a110c1fc84950c5218d430e865f0cc210fc48488729217187433e4909873a1bd2483c73d046609ba482c4b50c59240e19888b8920319fc477867c91ff20fc0e1883f00b600ac01382e510f122de2e288b691fb20f4279866107c221ca24bc4970c5218d4303865e91af09b411948c98fa6132c3f388bb8c721ee2459c83d0b8a135445948b9916e1f5c13883f30e7a1112302c6050cbd22de3958401088922d61ec807e916720f41ba87d309e922be0fe81f70c4d22b631688730c361a1244fc83f020a0b9437148878dda121437948838c661254268848e90ff069c44d81a090f3053441f459d8b3a21ce348868b0c5904be195817d025e0672438c3730d22198a436c2a910c30c64180485b8df6216a42fc28504de217611e823f0c4d216e37f862c80df01bc2bb431b86320c6c2c640eb81d603b431548598d521aac3144313862615da11ac2350462189a42bc2010fd908a611d82390c4d089e11382290c5521566568cbc8e731ce458e48538e72) (ReplayFast.packedGroup 6 0x319c3ea8c5e90a7125c637484d909a1d4c604484d838e3052425c84b0ea6301a425c1c7182521064208753180521060e38c0e907320e44208947167521064aa8b489073254c5ab4833906620e44a38b38907325545a3483392a62d52418c8311066251c59b483392aa2d12418c95316a5209e4138831128e2cd2418c9551685209e4a98b508e731ce441388a11601209e4ab8b0e900f214c40388a115fd201e4ab8b0c8feb21343fa88a115f91fd64ab8b0a8fdf212c3f788a115f51fbe4ab8b088eb71d6c4208099142620ca3adc4cd147d1c4638888391062209c5084711899a28f2369c80712761b4c3fa875b0fde2532073c3d510760f641e680e68cdb17bc33686290712246a30ac11f0d9d0a7e3e988ba8123024414f861481231c4413940698c62024403e8068919718bc48d40ff8c66048c08180fe912318c4495486d925e20ea3aac755107506060bb81808fd71fac41e486390da2112415c9e908e2279a414c19f1122068a185c57f119615f2182c8450616226c18244f789ee20ea292c525107d0c061808844901b0c2c42245f7800e17da293c527107d14a6294883e89fb13f441e45ff800217fa3f8c6ad0fe11dd63ba884290131abc40643398d8a0ce21f6c65707d912b608384ac83bb00040ee43a780060e9a3afc66f0ebd1ff631980fe898b1964262477b8c6201a201ac62f0069053e0a7883e8297052c41f4141828220f2032c00300c904ee09d883c827f04fc41e448f8c66123a0e9c00703a51dde3bb88428ef31de442144f989f220f2279c4f3107913ee27d883c89eb13d441e47718ef6210a374c6c51045002600488288ac71dc442140df81be20ea181c30310891186230883a876718c41d9446588ca20ea22dc45b1075118e231883a88bb117441d445f88be20ea19fc009067d114e31985630952123a1bdc8430fb61ff42a8404b80960dec41e4099905602644f880cf13ce27a44f984711076274c4eb89c10dd2269c05889a88133259c40489d313a2114c40489d112ce026437489c31356201c49d86d30fea1d6c4a687ef127a218c49f4453937a270422986e88133269c04c89a892a32f3c01e8bd0827b04f441e42118416084431340a9815a02a4313453594da14d453740e581ca20ea4a6c94d12a1202640489da9297252c6404969929631fa4b3c80913b91b4e369897c927724ec4c6454182be150441f4205840208143f387b492cb0f044b145238a4620fa4b1c5970af508ae5c0822b1705258655d859b1579257e2ca849b0afd25762ca857f075a163a380cbcf0e022f424adc747107525661bc8664929f001431548a195ee072c57a488595922aec44e8abc90ef2e043498b82871f09b443b827680bf017c1c7883a90c31f34479460d90e618343164821815e0cb40d4415182a220fa405c1030bc220fa402c273114209b23b2c6f50c3e0afa3aec86110891d6613d829304ed1d5e173811705ad1b6632386d186de197a2f7c4d109ae18a20e5c1cb0bde20ea367c1af033d1b2e0bf817d0c4d0a6e14c829b107619761ea845a89570d3c1ab865c88a31394273862886c718bc1b1441389c2136c31442c38c721f2c33341ef8afe23642bd410d85860aec086861f03dd031e24c8576818b1f2c3b288a880171b3c44286cb09561b9c50c86d11016201400586d90eae1d644fc89e713f6269c3ae80c5135227a4209897a818b26044ca80c71352269c4f489e71312262c06284511075031e4d18991134226dc4e480c713bd201640289b11042033c4e2480b9042033c40589c913c2002c4fd4885899a290a367ca5714aa221452286cf148d22163738a15106a211c416c4cd14811b9e416888510122784373880b139522164fb880913b627444e989f513d222144f348098dce271c4e2875d0dd31b544d646e78daa20144d946d59012253c4ac86e70dd2253436a49598da625fa4a7c93b131d25364ac883b129a0e3c4a74959929a017c4a749579606001c5824955967a001459f4953969618f45a647538ea620ec5ff829f18011d4e5ff875318011f5662d87d518b9252e63e889718f5252664e86c5193d207e6528009194d202e40289b7103e24ec3ab8992900b202c4a486d31009252649d8990928f2cbc30f8b30928b12842bb49438202055c0a84941907e056c0278878927726241ec898a829b279c4f4848108fa18b20a4c6450e560db432f40e9907e0524074814c92730dd439588b8926f18b432b862a8c7f1cac1ba863f0cbd1836306866688f71984333837308f618b2398c7350e62214249ac897061524ce2cb89318b2a21ca494c67d0d0e0e0c34d862d0d2e214234dc6950d351f1e3ef87c70f7523ce3de88f30f6d24961de8580924712842be469b8d3618b248fc7cd0f75246e1f8836b06c524561f783f10c51243e31c87cb0f75241662082c91885240e1d883ad0af10f6e1ac862d07b60f842bc48fd907e14942d183590c5923ae421877711d61de246fc83b07260e7422e459f8b42167c488417182e2213a46bc57d1183231c2bc45a3907e14841d785248b4316842d18872915720fc2f484a90a4122a63db88df0f7d225e3fe8842860f0c1c42248898bce116a437c7610ec618a23b9c83f075a0f6c291470f9076117c1be86c788d618b2336c64b0ca218a21c8c0971075017e1c8805f107d026e04d809f0c4d))) (q (ReplayFast.packedGroup 6 0x18040c0843d1205180605188430f96284441f874f0c02288450d883d0c5a128421d460190861f2c41d8a1908b618b41c4861b0dea12d44d8886f13f9105e1808303144a200c1e68897108628a442188730c5a186c3078417118a20fc41481af107a1f6c250856281d320f40198121141d039e1ea883b079a21cc31688ad0c36017c34388c5107e070c17680e7020203a40a5803301ee1b2c08482c08877186c3078563084b12d437a439b8e9e28ac3a78845014605f40bf817712e61804422874f0146200c468893510861f2c508883f0736286c50b85950302127c481843b0af90e6e4ed883b108a05dc1ea846108d62784401893510861f2c421846b07aa0e6c307862d0302165424f89df12050e6e421846b0cbe199c1b68425085a275c2bd857710de27741cd4601943e0f341ea83d3107628b44fa883f144220f43e981770b2a163c25289f5107e281c0da81af12ba10e43004a078386152c43f883d0066281a516ca17108528ae1818897108628941e68a171453127c513c5950afa10ec2bc4a258602200c3ae8a1e921320ec1ea86f3110e24242304a23861e2032510c1af0a95287e4f08a1d8b2e163250dc3bd0b2e258c2bc81b50942152c41e4a199076116c1c4846109ee0e744eb86f510de19e43df4a1790e618b430782c2942b184c42d860d14270f0436d4a118fce22a43dc876113fa104a507c6cb09f200041b786289413165c1e6858c940720ec3a68a02940f273c3658a07000218a2503c7d306de135c0c789b2940b216c316861b0ded280e41d83d5071a116a500c3710cc2270c1ab88c7089527fe30786a10cc527f61db83b293f7028c141827293f315441ef8770911f067444781a286d30da41b149f78f9e1f824fac4a70b2a163a4f9c3e5078e163a4f8c465119e117a4f7c83d0936165418549ed8f9627ae30989e58cbe0d4c33349c787aa271a4f1c37108d6112a4f0c8870b1a165431649df918e15f24eec4b30ee1276e41d8469079611824ecc3750fb6197a4ebc3d10765275639b83750786173422249cf825204843dc49cd8996138c367883c938f1bcc4e3858c939706b40dc887e939304a409087b6938f165442d49c5894e06024e1c35706a6111a1cbc577072e15f24e0c469077a1122050c7df0f861efa04ec09d0142268a4dfc7e30011267e0bb899e93770f24234846693730db41b149b789ba136431446178c06185c2ff49b58cfa1a0424188fc899f134c267862893670dbc1b142b1856221124d8c8430ee21de4307849f0c5912363bc848d0aa126be4998873135b127c2bc49ab8b7e13542dd499f8146267a01dc83f007621e24d2c1e103b9023601f80a1022a00d2045c08d01160c020bcc17b02f2189a4d1c2af055a189a09dc13b111a04f24d0c15702b618aa4cfc1bf035e044c0d4486189aa2182096c041025a00d24b9c213042a189a4b5c61d0bfd259e6128c3692af3094619484198362fdc420495597a62f924a9cbab178925365d58bbe92972e1c5cd49498fde2dc24a3cb5d16e124fe5ae8b76914322844a4493d95822b5249dcac115b524de3fc8aaa925f2a5c555492b952e2ac23eec7dd151108be1178a649237292c53248bb845e297a42aca4b14bd212641b896b17a920de41b8967178120de41b8957175920de4178955173920be41389531711209e3f7894d16e51fbe41787ef104e2124593482f928e2d7a3f7c8230fde24fc5764823904624f456b4823903a24ec561481d8ff224bc55647f98ff224ac54c47f98fba246c54547dd8dc220dc53a46e1845e20bc53044cd8c62004c11486e0845f20942668a4c845b08bc34c869d045a24da39ac5cf0d8a1cd43ee87f91045155640e8554895f207425746d58daa25ca388c6d513ae1c4445d89ee904b1b54412885513b1125e24b894a92df125c4b7496d92da25ba4cecc3f189d266e61e8c4e933330fc6264997987a31324cacc21185d264e6108c2c93232fbc425498f979a2f824c6cbcb17c1262e5e58bde93132e8c5dc498796fa2e424c2cb7f1721260e5bf8b92930320e45b4473995c21ce24bfcae30e7125f655c8acc92f72adc566497995722b3a4bbca911545002e0058a8092eb002c53f497393ae209236ac9730daa26ba4b9c9ab13851f5664a87d4908f324c3ea4835992a3262416cc931931026604c8a688eb70264533400b8132002c53546e78eb6293a04cc973105a211c41a80990dce285a4b9c75b14a525c63ad8a508fab325c3ea42a399120a8a4a5cc79129525be63b894a92d331d44b4449798b2125a4b6cc57092d214e62a8852909b314c429484b97fa21323a9cbfb1095071e5fc81c70ea630120e3c1c7182125ae5de89679752255e5cc8955970a254e5b7894d928e2d6a41ccb2d107120ce595883290632ca44184949964a209a4a3c849129225345918947166525364aa8b409293254c5a7473995e61ce2403caf1100d1fd657787f491432bac3f74849927e21244a48ae911422be24a4c957160d24fe569893d957e24ee554892f952a24ae543891b94e220de52e882f899a2922412c9ed0e21133645d84cd106e20bc50789eb104913362668a3a9177275442ac9ab137d1b4e49f86d2903f24f436947d58faa207c4a48ca2903f207c65547d590aa1f544a48ca08fab207c6544497892e31a43ea8c60892f125c638485390a6) (q (ReplayFast.packedGroup 6 0x39c37a8a1f0c36200c316893512c90d4617b883d0fa6028c141826f108a05dc1a888d107a60f54073883b0b2a126c0e18a2e86a320f44228177143e200c49a88430942184c51886cc85ef028c4228177144220ec4e38803126a210c50a87cb1086184c41d83d5146a257422d8a3107121b340f9c4990c5101c62ca8181075a15f2037c845014601c4142827304de0e6c3a7820303fe1b2c0f982f105ea0bdc3a781f3108a080c0ff86cb0602200c18180a3105206d40d7883d112e210c3e684a100de15dc376861d053e04842f7819d06b6070c30042f7907e27744e687e7070a23f214fc4f506a213ea037c8450d960c0c44b83d9014620a40d7883d036a0f5441d81c3033a048c313877b00de2472102c5ef0f6d07ce1008845040607fc36580a301ee20fc4e687e7040a1ee447d884281ef21143658a2507b213343138123053d01c605189cf00e207cc1b480a305ee0a441b0869113ba20fc41481b5035e20f41b987d31086285425080f685ef07cc038836901460a44422830110060c0c376861d0d22277441f8829036a06bc421883d0f9612841b9831309ea0d6c2f742c79872312214fc19d03860f5441d40f78bde13d2038c1f306d2211403883d5107603dc4518a1a81ef03dc148c74f13f503de348884507aa20ec05189dd107e288441e83730fa6108c3304071908a05dc0bf817d03e6000c1b480a300e207cc05180f707360a443b240f7908a028c34880f70e9a23b4335883a81ef2114051841f0de61bf41cc407193f60a0c3a7826f073625cc34889dd107e28a414e82950386288441e837300e221143a7869113ba20fc40187ff10022034187831110861f2c21187ce80e31f4c43886610de61bb42c3858d137e12dc30f81070b32166c2c98a3d05ee0c54040807101ee1b140d9885110fe1f7c14f40f7907e288441e8903107e070c16080f7058e05440a5884f030e032c0e94a3d908a203415d830f0622240a514c83b070601e250dc299071d0a7e090829e80e3093412a807114330974315490385da0b8414f8903109d27de63182ed18c927864b6884d054625a441680d9108d240e09089ca8f9f1a4433087cf035e1a442a581131076272c43f8383038a1174427834f0d5a27dc33047cf86e620f23b2c9ed10851cc61a6835708b919d641d845d069e19843e289f68cd7277c4f0883d107e28821ccc9bf0731107e42280a30ffe20041ccc69113ba277c41f883d035e152c41d838308ba1a041a7847908ee1f7c42887310f9e19820f9c36913f61d3c51480a3050609bc4fd874f0ada21140be817f02ee25cc0f9884502fa028c141826f02fe25cc0bb89fb0e9e15b41b48765108a028c141826f02ee27ec3a78369035e152c41d83d5143e200c49a890302fa05fc4b98843014606bc2a584230f9620ec1ea874f142e165c20f88b90cc219ac1ca839908ba19d437a466b8af21db43df818f0cd6237c37a4765907a1f4c3b2883d0fa621143a780a31006234449a88430942286c41e884309421f4c2ca8181146215e425283af0c0e0d6c31483411431286e50a843b0c5a165c2bc8a1b06b61f4c51b85ef0ec623ca3b2ca1f06c20f54073883b093616540e1858f094a0ebc074887f036a106c2bf41f3907e23243f3883d035e28ec0738a1f10062034187831110861f2c3dc84e310fe07cc3aa82950376213c3b285910b2e24cc51e862c94530c0c5128897079a210c5148423142d28f630d88c48ecb041c286867d0dca187c3b281d5057528ee0bb89f511a2271221dc43b1085285630e86070ec217fa366c85b142a1bd4366861b0af228e62cb862c946f0d6c3148343115a0e5422e49038302106c4814a3590860f543098a3108462852519c59707d928c64218181093e0f1c2b14a2f90fe163c25283af01d128ae0e2884e939f0e6c14148a3841e0824365439b84e6228c137436981460e6c1b4856d13f61d3c42189cf107e20a40da81af107a0dcc3ed84a109ea13cc090834b06aa06740e1845e939f1a444ee456d8146105c45189fa882f09bc141436987362114051817d02fe05dc4fd82830e9e09bc45189730d22277441f841707aa0f4c41d8a21107a0dcc3e986630ada20f434883730fa619841e9861d0bde1ee433c83690c52125422084f48adb1a141a58a191085105e3a788450146180414e82951456211434889dd107e1804510883d0fa6070c20b8803101a24d4188830f10861284517869113ba20fc3008a21107a210c25087d30386105c30f80eb139e1a0417682bb020e16442b689cb10fe213c0da82c909ea1e543bc4a2f8d0a0d2c5034a2b8dda161c2c6810710861a444ee883f0c02288441e87d30386105c25089cf0d0215b4176887f02a206d45074a19907a1f4c25086070bde13e2508ca9b155d283e2a784f2940f13cc27c81b5024221fa2b6c83d09421f4c09089c906d213d4437856d0765273e1a5867909e6273c0da887e93fb277447689e093bf0dcc4ef49e1870a1f9c34149df8fa6239e33088e70cc527761c287e70d0125761dd83b28c0320ec1c1845a882f0dcc1a7883d144211821cdc0a313f60a0c3a7826f1146105c1cd88a30e9e211405181770c0223441ea83d31076039c4fa8595107e163c0e18a21094a0ebc1d6883d0fa603a443f81b5087a2572300c84502fe05f44b9817707361d3c50f8803126a) (ReplayFast.packedGroup 6 0x18b2540c5cd09e929fe620878b188529d636989f70dc200dc3ee853514b529ce3a1872294e320fc0df810502a1299e151896901b2299a535c58911c6161a102c7d3040929962cb83c90b1525d63e587be801727dc4ba8a6b14b22834532800a94d71d6c0054a0d8eaa2912505cc17056230624fbca0b1086128c506481f98ca27dc4ef46d38da60de440f4a6997ea1cf45f94a6799361f52532c6e70131298620283cf0765297e04a81c30ad5290604a811d1481297608f82e385c60b5a52bc409070e26ca52ac535148d294e0da84790aed294605184168907047451b404d890612c437a4019809a006401a478b8f161e2431642ed85da0b943dc43778b2e258c1bb858c944302545104a4f8c52104c204838706c5293617682e50f7d292e421860f0cce12cc2b143b5876a258a229c6290932104c314886f08a50d6e141827886830d6c1a08628949320ec521c405081218a205cc4b109061bba05bc0b9016e0932520c055146d28fe401880c947b20f431485ef092a0a7a51bc03f006928d61a5835508b9121e1a0833d08b50d26230834908b5109624384249463210c31689b10c1e12cc3334a2f878a0f0c1294a2988d60dc44f188c7918e111a50ec3c91439289e236846f10a11f1635087c50ccd289641d862d07061c3a50fc83b08d20f242304a1b90860bcc18f849f13620f942be4a0785ca0b5a448c3cf112127be2e6837511fd277e3f3883e935b16544d649dd8b2a127c2be48dd907a1f6c25088dc938f259441f81050d0a1a1c02f82ed0dc525963f3838d0cf9122633084890cbd24b61bc8375006a047441e44fd907a132c27e49138baa17340d0811310790f762bb83dd0af5240e0f581dc91fb1f2c42148d79086078c3e585509183010c01a48bf90760f5403c447388ea11cc42847eb835e047c0d0436190e60d8431646f790e618b4307866689fb20f4296849b0fd622fc27e43938a5a18b217bc6ed05ee1bdc1c9862c90e329b40b38a6e8e23041c2c746d58b8e164c185402990e624cc01440cf8daa033c388481b8982214223cc1af08f120665b08b748f9f29b42a38a6e8ecb31043c58c428eab29b40af8a6e8d9b107c362c69113f91abe37f83cb0de519d66138c348cd729b429f8a6e8c1320fc253858f07c214a2300c69113bd17d60e181a0892317bc24843b18b1a0ec42c34523907e129c2c883e10a4517ce176883e82eb083c104862682e705cc0ba86268be306ec0d045738eda15da2b7c68111da1a0a2b6c3830d0115ae0d78113034111062ca84408aab2e9c5d7455394da14ec53744b7963e020459044af836606b442744918922123a1b4c59306d112b61c6883a8587184c1614479894220f223bc1af107a06d449143e987d217d44284441836a06bc2be849b10790f7e1ef857c8847108c41d443b90de243a211c1c301bd01be037856c86d316644284291978e2f6a07bc3d30c5101c614c883a80df0a44038869101ee01bc0518423105206d40d7883d06e61a443e98843094213cc14f834b0f361a021a8c1c30252067207bc84501460e644e780710d220a4421180710d2221140bb806f014627ec1a888450146200c3ff880111a22034187831110861f2c07b81c314420a5441e87cf06e612842f98a070e6607921a8c3510386288441e83730fa619841b4879b10861284220829e8847277441f442180b202321f3c34f068e11721ccc0a3050a09bc10181ff0d950da641e86810696281c48e43518d2220ec1c183d50d021bcc2c685f90be203de348883b07061174340867508ee11e43ef80e78be62142038c0a3139e21140518071050a09cc137874f040607fc36580f7107e1f9c180880305ee28941e683690c5901c614880e700e228941e6883f0602200c3f3841f06a10da641f83518eba27d217bc61b0dee12c4343416d90b61bca074c1c11225039e14880710606028c4148897035e20f40378a25079a1f4c42184a1144e18b420f8793091901c60b68291108a05dc03780a305ee0a0c13780e7108a05dc0518a2110760f5450f8803108628543e5893500e221140bb80a3144220ec1ea8a1f1006210c3e58935100227ec03785f51032206c25780e9108605c62ca849f11ad03a607484990ad616443aa84ac81d320ec1ea843b0c5a165c460407180e20d4424c80e9071218a40b888430146288441d83d50b2e15bc50b8423076505c61db857a81d320ec1ea88ad06fa28dc4b140e7907a1f4c0b888d107a60f54073883b0b2a126c0e1858f094a0ebc074887f036a15fc2be84fb00e6225c2f787a5049a18741cc4171907a1f4c4228177143e200c49a884309420da42e6883c82db0a4441f87e7108a28ec0bb806f014627ec141826f01ce287c40187ff1002203449a831110861f2c50a841f0b2e1644254816d09420d442bc85f50b8e0ed4488862907161a020b6c845107e28ec3f3841f0b2e12dc4228177107e28ec3f3841f0b2e16442548843142a287c40085f51032206c2aa86010ae6182414a829d02da10841d9416d907e1f9c20986290716149434083e7107a130c34889110aa61abc0b681708c1320ec496460190861f2c21d862d0b2e235a25bc3bd0af507560ea884e883f21cc316861b0d0d0e6630485fe86d301c41a843618c1e198a1a8c397087618b217bc84502ee028c141826f05ee0d440da89ef10b6)))) (q (q (ReplayFast.packedGroup 6 0x14c42924ae1859a2b825b8c12b05412b9e24d85950a5a1312572c107095220fc17582ba94fb06bc41e87fb0ba129ee57385d515c9026653e8099112a298a04cc09914f522565368a6f14b6225452c4b6f87fa26e25b5c32916d308cc20b4b678bd22cfa5b2c3d5069107a60f481dc96bf187c0f5867c96bb210c3ba88e90ef12d6e20184070c512d5e0ae8159109d0ee61dc83b291ef1bb447b86ee8e3b1c7431e826e96ab1d3c3a6826d167f02bc41d4b35948e246c41e8a7714f21d5452c88549667028c0d78427884e068255dc29902ea09c2290c1f915750f761ee862c882720fc2098520965f178c1f98460960b072c0df858c8e170fcc2dd47058e0a1c2a569c83d0a5a127427d4abd9076177c236846491970a944654abb84fe09da4bec60713b125e66228852917f20ec3a688be919717bc465487b833e21ec0d248098fe6202244ec97d12f22aec55e8ab3113a2a9a1cac447072a1112299c5510a661dda567c83b13a22a5406749958c8e1a3c3ef83890add264e1ab834d08c5212e42589949063212c4c947f58fea20c23adc75b14f529f604c8a7c932b2b3c4ca4ac1959e30aa41cc1c717a62fa2419c833096e20e45b54a4990662d9a3f4c83316c9071e0e38ad28ea72fb43a945f381662cba1fbc0b107ee20ea207c7e90be51036058840d1075029620780a50342070c5244ab790de2cd2551c0151665295e1538b0494770fcc5604a158aba28ea0b7c6a7077605ba4e6c737167d13262648a5692270bcc55b4125824a2a8a0dac1af036a11e427a48fd8b82244a0f1c1e103c623f4333439991360e624cfc6411429133626f89cc840f0cb44cf412d840e04b2155c00d0999082e10582aa9573191c55c486780a6219a11cc2ad047121ae1c3886a95db1ad40b749059882310c4828aec8907027c2414b53865e225c183491b92e2246a5a8c1cb0bc621fa5a7c1cb038229aa5a6c6550ca618a25a5c7d309112d2630987cb0cbd2d1e3a7874d0e8620ec0578272968b02bc1cd4b43814e1dea59fc3c3167d2d061b88664967f184c3fd86da85570aac4814b3d97d61d4a59dc38d0a412ce60938b3780b200d259ac629082612a42ac8b2a9667268c4814b31907e17844da4b2f816a189a596c83d06d62b52595c499091d2ae61c38ab894a7211419683068a4f14c429345758aea15da2e8c5d1094215d45294b07907a210c5838ad509ae21ba594cb0710850d961b28362964f0a6413c4b258c26276251bc86f115126464c8899290cf024c08a8a368dc31b843ee80370eaa2962072c83b01ca219c0c14b23988e30c44ab4b2197ae2c7e5698be7038d1e0e3c18c42963b29b402d8a6e963729b40b48a6e81c720ec02e80e2872714c41c94b198ace15943144b1787c618b258acbcf04c22f42078c9e913ce03c4415883a92ab1ffc51348a79702229c5c1484192aa210202bc64500ad1a061c68680962720ec3a4845a96231d24587c7270e452c362c688db0b152c2e3148afb87f60edc2ad8afa9613046c08e8626960f12843e68550960b21644ae48e3912e10cc21483130aeb238c2ba45d9907a0dd42ec84f496072a9c4b08aaf15892a0641e83751501250e4a1883e960317344af4529907e14b4253852895ff0d241d8890895fb1acc35a862895f71ad41e983b2847308e40fbc1e103ee240a442cacb110a2a9c5574875834a21d40ce41e783ce20ea57cc5cd15d52bde055803495eb189c04d803495e70e2c578c4c915df0dac1b14aed8596213a575c72b06ea111a435c4c91195170e5678c288823170c3ec86e8881f10442078628849f0954435824e8cdf19bc4284ae98bc6161a571c5c107861112570c78b000618aa432c83f029e21940a84adb8f9628c2396c72d0e4a093256bc1cb0b1d1f5e0e686e280c71f5c03180de8947128c42140738d8601cc12848578652215a4ebc8771715233630987cb0cce27b4258862c82df10144eb416b94da29bc0b5816f0c551b1e23486c688bf20ec22f88cd08c50afe08382be95ab20f425087cd09e92a1e1fb844894d30e244d949e19086181c1bd4157907e04040ab814e933b1ccc39d8850903f207c61d899d150e2782373c9f714b620fc41e8a470eaa1b9c5318a769417207c4f0499194d22642420ca0b14d221020e3ca69038d25c64fb8970914312dc45047ef93ee12dc36987ef16ed20c625b8830906712dc4194981896e26023adc9f70eb52ac64fb86e6845f1b4c4fb822e813327dc04c482793ee12dc369882692931b4c4fb84b7129124de4fb86d3126d20764fb86d3103920de36984b713ee20da417c6d313ee12dc4178b9a91771b4c4fb88ba904727dc36988228fbb27dc36987dc8dc327dc36986e0904b27dc3698824819f27dc36980ce8ff327dc36987f9156125de005897692db207c4b64497903e125a4b7c81f12dd214e40f8852909b207c4264995941626524c9ca0b13251d4e5348752909729a45f8884a95a7282c60e4acf9416307a566c3f907fa18a2561c73b0dd12b062e08aa8957f048c0938626834f069444081a695730fc427089b88f871f0c3e48850956f20ec17a83810e1d2ab62ab8aab8b2e07ba554c5e709be16ea551c2e502061b8a116cb81045a2e0a54cc1ff0406189a54bc11b0d9d2a564d383f713512a2e1988856951306fc0d24a87989630c461a46118c22) (q (ReplayFast.packedGroup 6 0x9d2616c05f06c52b3e54c88c094bf2b3c4128a5f1379104e41f85e9082530ae3a7807881e727a407989e6985319543298ab68353070c0d44c2590ea21fc04f86ca9823205c3268c1297072b0461c4b8186d207ba40fc1ab03511a764de8a47182200dc002881e8d332e045c1869d0d3130861c1845e97db2fb42224c1f907e296c3aa881c983b2b3c4128a2113792e7e523883d107e296c3aa8c0e874f28d41d349d793ae2e7a60dc0a30d9d30665ba8b8a92eb0ac44ba4c1790de1efa209c4a9082529061078a4092eb25d44214c1596421b8256ecadd100d2dce6208b73188529de53b8a8c98271ee447d87b4982326f4523883d006e02c42a9814c94c30eec5304b8b97162e7a607c855006d29862ad8a6097471cdc5d147bf8f7623843df4bdb931e2f6c4c88b3d1809303601b8a9c9817179c59d4bb9806e24ba232c3c908c9252e5dc894a981324bc49e4c0797162e7c5d74ba58c262e9256cca6d14de05ac32b853a92df00140a648a18b8631cc45047f595b21fd249bc9bd107627444158936914330e4624884d12dd208e41188a0980b265c2e182c7858e282a5d1c8731745300e1b8866098030ac4487884297ff31045e08c428a4b149441f4bfd96b618a41c483628efb184c3e5877c8b43219c42e459d8b4216725fdc8430c261f2c3fd85508efb127c3be4947928e252a1a0c4f5068215d22e7c5cf0dd12fe62ac855b0c5125163fd894481f3067407c819e97ef017c01a4bf590761d341ea84608cdb18a4317866c80ef20f41ba87d300ed2b4e41e84cb0f9a2b4a298c74d0a61159e05783508773159c1dc4bf3839621d25f8c7fb17df12842ba40e9815e03a25dbca59176e20fa5f6c34f0891031e1e187fb018d2fae26d84a916550ee61e983b8976f22ec5db496b87160d8a1aec35d0c51182e305896a97d31cdc5f3c6130cbd2f960838be189461ff25e2c7cb0c721f025dbc03714aa02c23a8c751001128963538bc49187287c512453b8a7614fc3164465866e0c7c36384651186287a489c6c712260e04467c8cf08c90d961bf845106ca18a25d1c8e706e218325cbc6570c592c463268b10972b174c2e48850929325244a54b5594721642570c64309c22e8a552c3ff06da1112341c68311861a1a548c7fb02e12a0e3a18b54834b06ac0dc81a494f70e244dc48918ab6224234cc6990c59206e0d581b9034117c60d585f0897b12f440d49698b2e16541b486970c5903664b480d8903f2a0c5db46e1972e2b04570881e81632a0c05886e0838f2e5454180b1038d29d654180b114e9282e5cb8a0a92972e544a547ef950602c453d87ee93132e544c442ef972a0bba117c0b1045d25260588a83129124de0588a83126d20760588a83103920de5ca8a83016229ec41b48bb816222ea411c0b11506208a3eec0b115061f72067c0b1019d00de54180368ff32a0c05887f892ef2a0c4bb400b9506002c5488aa485472e5c15140d9972e03625cfcb95173d2a3e5418a8e951b2a0c5464ba1972a2e825e2c64d1789009e013846097bf1d341c1841e8b3f21cc2b7459d8b3e16744884899908a203444c830297ab09bc43e827697a70a64057826c9473165451c4043808602b25e6c74d12c92f2e054826c978b1c9c40b840114e5299e40b84010b7520be41d83f30e9a276c512482795062e5405888271296229c417496f972e25bc5334bc196e6195c3c54bbf8f9a13543db437d871a0df44da4bbd925e24ee49d87f49357178c2ab89aa914f229c5b64b979906200c6424b95972a08dc5cb4885956a2212227c2f306760eb42e085770afa0ef42274a85889222f42264071881a0fcc038827087bf0f941ef48f189560d5c47886648233138c08c883e95072a0c2ae8a848da730d45eb86d2918b2014137839b0e9e18f4462464f8b8630e2324c6490c9e18a22e5ca270b962baa5dcc947127b24f44504af387fe193c5794bb7816214d441e816b01e21b8254ac1c1015e223a528c275114a09ca4d4c32d14a123e637888f90ddd17fe3148afd0bfd0906120826c934f1cac39e8276904b2094058c9a713522a54058883a958f2a745578ac68d130e343a68688975b1fa45bc4bab8506025c1394ba98c82191c3144ba590861f2c3b845618abe15843144825904a033c41589d291eb0db4322872b0cc9132632284c88f7b1ef447a87ba910309dc440827481ff268c07f448f89ca123a5d1c38b173b0ffc4dc49f7894615d2424c7f5158a2b62369cb1f184d12de39384b687bb258c1ee4075849a01d412a44b787861b6a0e3ca7b038e27dc25b86d310922fa23faca7b0fe9228653d88a0900f29ec403497f94f625fa39cca7b0e71209e53d8826929329ec4a4482f94f620ba588c3f516212e6e1fa872b0e452e660df819c815b02b40298034972702bc1fb86ae97230c3c1888b5686730c4419c4b8996ba12341f2862c970f01644964423907601742114b8587e617042dd441385aa0a9c41f838d08252cae3b18b2a96ff25845644b7d8ec6218256bc1a1084e2b5a5bbc8730c1a0dcc4734b73859a0b3c3154527907e0e142934b198bc22c6431484a90b212c5e536854f14dd1bee30d86fb0ced168e41f838d0bce168a34ecb810d3a2e0a563cac7152624ba570cc23184d28161678ae094070a7c58b84fa8d5f280c2f4883a8a631abc5024525870a) (ReplayFast.packedGroup 6 0x34406981070dc501a60368068890b1214258867e9873312461c85c3167a335662d8bdc9133225c44c48a98f9622a2607ca59107e20f45228535181d1c1e383870d10a1334e401830099a3028c4e74ccf8e5628a233bc7430ced242e3a1890a999b2f6458f4ccb878a16fc2bb4cc9878a09325bfc0810aa21f6c4214b77907e2684315810110c91fc608281cd030904fe02f867c81c3038409f45018a021fc2574c5e314d51a961cb83df0c5902163e580848d4318dc5bb469f8d421a7c3524a8f8af62ba41ee44458baa06bc222409b8136223c0bf8a8e87af06bc1eb48af8c4e22bc59bcabf166d27ce41f811313e52ad654d8ab516fd2a3e0d78a8e97df17345f74cc78c52290c4d94cc58c7a190c1384cc387ee09b2660c3c30e6e1b6a5d2cba5108530ce412897114c629dc54e87f9186532fe1ba87db09fd2c9e1418b26997b1f343db442390760a6405784229913210c1ef8c8899771cdc1df4cb99076289c5514447944e111a62ac69116812b1e56388069277207449d497f853a0a545ab49758c4e25cc056494796b2251a438c2b118a9115e154897485971d1c4bf416b94da29bc0b5883d0a6a20fc43882ca81eb0f6422b80de81c3038407a886482e717cc0b98b98996f08cc4224cb5841a01c252ec2dd14b905b61d8816c8d430da435086a4964b102c5924be78fb62f9a221c73706ea110a659c73d17a919ce31c867298bf221c51c451583961452592c5e318bd28ae20589aa839f073c19f49f396ae05424a2c3e511a227ca1ddc3bb1289256e3e78b170c5906e60dc8a2a8a5701744ad4393872614aa27dc73716490f8624d84fb07c20c2a46aca030ef1130e2618a2688bb118c46a845c91731cdc1ba88b88e17171438546d182520cc416b42cb82c618aa164c2cb0592213a0b0c161109d191632286d08a2b041c28a86e291cb1624472858a844b089431b86930ccd1e0e3c18c4089f30f9c51a84f88db31b644374cb1878e0f942c4445b80be017422d4caf85ba1d5a656c5e30cb92f2e14c8bca9957017414c86930449211e5498a9b108d32a61978844958f2e7c5634ac5958a201a3b4cc4314fe1da42cb8924936f26dc640421d843608741374beb8fd22faa653c2ad0be51606179849f0b0132963e586390f7d1ed62db85b90f69328e1b8846b088d2b8e1fe8ae297fb11443b1886f1076178c5fe4c1188a23042646c215191932865c68988993f2d1c33e4937926e32764b0893c8ad7028c2b54c9b8c2619a264cc32d0732306a053c17f014e223a4a3cb6d10ee251a4b4cc2918251a5634a896884830a6405788a30481325e0028a3884fb09f414a8272992b1cdc1b688b8992730041804b6783962d9c44749af937626ba581ca9b16052c4e31c8ba292ff0f5437947458bc2137c64840098e8a20042f5800891db08244bf44ad895a2c4a3eac3c90b210a8e15187d48de31bcc47686f0992317045334c8f8d9606a2646c2131909322e2f0855713e9322624f8562990f0d1c3324c858d96306a641c3cf08b524ee4b0893a99030e2c5b7491385e6244a015c40b00551d4e5eb8752835302540d441f383e615d2593c097164d31fe5248b7898fb2f643a9406982f601a20dbc1b7067127d6253859513e9284e37f8a12870b21cc20f83850add23464688590877f0efc37f86da98f70f8c5ae44ab86e212ac2254847925630ca2c0c55714721602416c82d108d230e0b888c293eb164446889f48a732c0c3fa45378a6e14e44284bfd90760f543a6848717f92b8e39b836d15c531e6243886e98ef0f041e683ec98eb2a6462c4c7191620c0a637c1f9164d031e2af85c1018d217e046885e8c171d8430541a9835e044c0d44c6d87d20fb2635c0cf10a92fae5bc8bb5971a29e25d9cbbb12992e86119827f17a92a2603e877a8b43044c5444565812e16841374493947215e2247c7630aca124c252848e973b155c5c24b2f90760e342f488be93af2d644eb4adf93ba18b23a8c8010ea1275e49f89d6937f20044df43b987f20ee2369c6d318892a3e584887e940b31045028c428a7729b429d8a6e94f7217440244c5893e13124bfc23d12050d961fe81f506c91196232883a81ff05f400980fe87e318ec1f88a7a906725fc41947398e7220ca4c0c97f130120d639c898085470a8c41a482d854620b24c4cba113112a365d08bb494f32e845d9475b8eb62a3a04cc099151d201e56f8806949f29e454646a9969a293a305c6a90c1501c6200807095472cbc41d48cb83ea232a52bc1f514ad29860088aa28d631ac453048f18ab22faa448c3b711210d3e3228b9c824b0d3c47840ed824a20fa022c04501da056c027806498d30d2c3f84c6784662eaa574c6a10d3e0da24e7c233139d1d7e1ea8ae88d471a8c3af40438406010a4aec3d312b9319641d85e3105d318e08a81110c4d010e08a804298c3178462fc5570b753176562893a84eb08cc13a4c5b97762f0a489c83b05ea244a62cc2330fd907060bb81c11041315e02f80de98ab210c3e586130aa1314e1fd83ff0c51233e1a286288e1f20ec36388cf0e1d313e196817d114621741c742c7932e0b1a626c037125530fe0e08177111d30f61198520986f0cb40bb8a94982f305c60946e78dce2a3259acb351519305e3e584e509ce2ea460b4c3392c22b12617c83f14b61d54413427584fe))) (q (q (ReplayFast.packedGroup 6 0x23b431685f31226343a3e2c77f13611d7e41d86c70c5a2a1c68d470b8aae34240ca819b19fe2b0c41d875f020e140468981990472345c2f98be1091914066848195033633fc56185571a26210c0cc8191081a140459f88430ec2349a280c0b3015e20ec47d87610bc60f543af8845047616343a0810704660c5c1818a090b32164c3858811102a1e4c3d18851085e017c3e282391a2e14842f9877f0e9e343c05c85008f8b1a7c258860f0ece31a4316470b8b8208cc2f1870b14760c2441e883f02a233a45c884a30eb21ff40ba442f93e20a6c387852113fe10bc30787c49a531e9c3d683089a4f155c2f18d189a3f171468f4d258c1e12c2677ccef1079034641f875f020e1034207851f01a22572691c34d0d0d348668980af18c9347e26a8a669a3b17046564d1b934e28a268ccafb08a2324268bc83b187a1b1c5434d158bc60f541d84d139a1233fc0cd8195015e20ec2f183d51586155c1d84d118aae05c2687c83f0206343617586e29a1720f41ba84f29a1333fc0cd81951a0f211418c823a9a0b057c2a3883c9a072f3c12c8bd08e8320ec237874108c1147e02f840f0a3e1b8a46cc77111b21dda680c4a109fd27c64f8883a99ff02cc05a89a3108933f63838bd08e1713543854cfb8c5a33e6363838308cd181639b860496772cec41f4cf7877a2a1267ac7db150312845404cf3854a246402f838a92df03c43e7896f02d505960b2884e99e3139c1f84cdb907e056c66d4aed876e2bb2677c37509e931de1b68b48950f20ec3a783d5154519561e18a8686c719541b14bf38396178c2b54adb95b6210a4eac8e90cc1234e41d874d12b916262c88bb70b11110e4ea85cd0786234c2214be786de2f9a59bc83d06ea2372574cae917e629aa434ca3910b631dc316409f813e010459b4151907e05444348152972f1f3c5cb816a960705dc5498b0299db18a430e85fe99bb12a42f08a390b1d32be08e8b32978b25440018324977b20f442184a10f9a30e42f788d487fb1d2431b8b9a87f3072c2f081a086cf216c30d86a70ced01ee1fe8367107e16dc2dc83f900f6210a561c803047515ce3b5857295172a9c4b08bbc80f71f9c03d47d987b229aa304c1ef0b3a1fdc3ec8ac28b6b18242d6ca09083d01ee4378bc480d701ac03d877a8b4b1f7c3f18368882b323c1bbc21510cd0d9e42184150b4a10046768803108610541b38caf081a08dc54583fd0f9618e41bb45a588022114206823715160cc42da85a505521f2c2d68cdd19a605f40bf89dd12e609bc39e8447111933761988237055216b42068a8b0c721f2c1fe8367195e0dda2d6c89710190dde2da85a50b5a27741bb88730962181c30786290c5a12641b88cdd0ae933b64218415108a1034200823715160fcc41d81c306620ff444b8367195e0b942da85a50b5a16dc2dc8317062a0c1c656817d02fe25cc13789070f9621bc5e2828104f622343f389f30b2a33ae083858e998f21143658306882b10541958844882b210c20084148b37041c2c844198b360f140f74415908a16d42d2840d0b6e08cc5458cad19d6169465688450b6a18f410982150d960c1c44b89dd10e6267c56684990aee105420c8cc699d71f2c483899f111a2b342528b2a998f1984332c8e90cc932be486884504660cac4314a51852a09ec5284cad877a2ab2640c2110ead15b6348856c98e312343164c39908612843e6848c94172ebc5e4898f1322265c61c8a0a936720ec0e5865c8c972c7c5d98bd8890f0f5424344d389a626ca305c64b0c150c1e4228c71060d30ce08381050b0d2c9e1198b26896312c43334c01822e281a2ebc8250bad29d653a80b11079079e41d83f50e8e079a449c5d50b82067a3adc75b14da02645588a47148a224c5374bfd8ec22ff25cec057198d124615384908fbb1f746194b3780222cda1f0c3e110791b6647d86d8936f07d44db4581867616023bec7fb0ef90d961528364892b0b5424a43918e860e421c5c1f5071525161e389448483226c120495d995a20ea468c2a91801137626e8c80851f07ec65741b7851e06da355c6ab12b91d162ab87448613178c5ce423b908a0c241804069847601a22c7c8d10b1d03d60e580f488bb117441d4421841e10823a8c5ed0ea123b615688ec87731aac1dc40ff801e03fa048c73d01210c961928bce99d3139c2288561123f0edc1894021865208045d0401d804200740b5410b8996247a047c83f022629c2019c10b0066023a09dc13b1079303e2ae8897060524d64018934976f157466946598cb225422ebcbb7181d0eae2eb86e886bb0eac1ae4ce79086225c24c88d699cb25cc5b548cf80ea18aa041c83d0fa60dd40414495907a17bc3e9849487470e8c4674ce3850209ec5ab43918e9e1d341c88a5094330204126432597a22c5450c4277864a0a5c13b4ce190761b1c31683cb08c5222641d8387080e222266fc1e10499337620c866099b7014443c4cd9907e070c4a04cd7907a173456a4495892a2a02031c83b05320174031418f87fa26e41b6818e92eb20fc08b862712ea014c09b89188b3f1f9c2cf4b6f850601b41264491894a1242446c8730c72300c50b41e990e61a0a0efc1df03d112c645e8662888f0ef44b1438b8c8e11445b741d387161f9c48041bd9586111a077c1bd01de074a0a5c51501a722340a540d18ebe) (ReplayFast.packedGroup 6 0xe740a140bb8fea29b4537854102fa05041968233179602ea0a1c2cd0ffe20220a0c4df0bc2157411e83d511362f5439e81410b822e141f980af1382204440a8bd304da14ec3a7838d0c36119c24289550ddd05061c78140821b1fd401f810d032a08f4194826d02830a6405d410d807e0ca4536817d0fea1b2c05480bb05c6015409b803481cb216437d40bb8bc20e343a689010c36187429d80bb16b626ea05dc4d9115502c649a89dc813724d42be40878b2a24cc04d403f84260854365402d966a1fd40ca803f166a1fd44238b9f02ee003c00880e5007e2cd43fa8847173e05dc2f08115001e004441e819702fa02ec2f08115032e09c41ec855d0bc217040c4817d032e01840ba80b10cae0ef42cb8a09088e22d418d858f0afe24d40438107094608f442e81f1021a00b40a1814081cb178408a883d0aba065c0be818d0b8202ec119826d0c72115450a817f02fa05d4058859f07aa315a05dc04314f502c631e86c5138a15742cd859f0a2e161c40180b1060a08ca058c2fb012228b201fcb350fea211c5cf8177001e0044523883d0e9e00fc3a78b35108e2e7c3fa84df0bc215741f98b851022205414c83d519160e3423386c70c36121433f86ef0d2e255201fc9d30176279c43e80b101ca26f41ec806101aa0a640a28ca90bc20a642ae874f02fa27142d38639070a28242238935047a2174132803f15e905162f084df0aba27142e085f918c1039659a87f5031a2cd442389d3001e05dc05d874f173e1fd42f080110aba03940c1805f00a6051c0a286cb191618e42cf8b5f0b2e0f342b245f98c720e142cb85f90a2e163a2fcc6390d8a17e4480861d19ba2b322fcc61b0c7219f22b2c31b057511f642e839881772cd43fa8847173e137c2ae85e11922322c14c85c10e9e0044523883d032e05f405d847d09020bf205dc9e9016226f405d85650c7a099422a83848b3718e41c24455888e24d450442fd8c72107a0f4c867041e18f40f4400f8bf2003c00887e70dce211c3658b9f019e20944e989bd0002178c2ae8d190aba178c0cb81770b82166c11e87bf0f3e1e3c0c6840f07321e543ef87e318ce11542cc8593133a0bf22fcc7f50fce1b9a2cdc5c1031a05dc0cb85e3081e157464883090bf220443c68799047a0e643ef87950f7e319c17e80db0e661b8c1b483d50b351efe223893514391e562f185951756115606d8ceb0dc50bf617e837114590bfe14c8c4e85fb21cc330411589be1574648400f801e014c4ef400f8fce20f43738847173e033c41289d3001e26f2060c8730137300c37b400f907e1fd42f18421001e15743ca87931709003e42183d5107e219c31e87f5001e00343a680c1022a003c317800d102e25cc3e583fd013623ca08aca990466065c22a40c18c7a003c0068a990869026e2728afc802320f415880c105fa0bfc573800d002220fc3738115108e1fd45cf80cf104a274c4e889bd00a6219c31e809b0f7e25cc0ba874d1086329422a83d5086919e641f81050fad10d63e583f30aba178c233846b086210ac21a8437091228e40f74455881e1f2c2ae838308b2115433886790962183c5d580dd0dc6271c0838b548f7f2b9c00886e70fea211c5cf80cf13a6274441289bd107a205c41f886705a618f431782b110861f2c3db84e5102e2bf41fe409b907a20fc433800d1531004657387bf0022026c3fa8b35104a26f4587884311e218bc59fcafb16772bf44cf8628961f0bfc17e89fa8f7f0aa442182b10c721efa4acc9d512b12c0e62a869106e22752573c2ad0d951fd65688b030fe92b263538b0e9553298c53b4a8b90762d6c64186288f7f1f2c3f387be900f2c0c40348d991b2210a423ca93108e05dc545409b85fa030441e8ad10fea2c0c59a80cf104a274c4e889bd01ba026a529c8450466294a144cca9051116860bb85a08d530dd45a546198e86187437646038fce2bcc437810a890f0a9441d85e90d521d1c24345ff8c32180c2ff4a878bd20f545354a3b95662b224f8c7810f0a21424aec86f19791f162538ae68edb175c60444938c1e1db4249477796da1dc643b8c188ebf21140bb8d068cbb20ec2f4865c8e1733645bb44c7816a02cc4d14393898e0e4a2e2c7e7167515c62ed85ba8a4305c4656862c8a032c5c5cb41f78d8e07da217c5c50ac212841db8576881b0edc5f742558dde00f412a41f78b8233da0cdc4b309610646686883e81a3155c67f819b033206540c88ac31a1207dc0578b931a4220ec30d83d50e9a034405c86390d0d07de05780a3107606640c8840d03ee1d1c4ae805f085e1d14687442f8be6000469341f7885e155c0cd8cff1076178c0cc8191081a32dc28081f70a4217cc14d805f0b822aa468745018aae06540cd8cff158610bc65b80b31076342420685e31a2606640c8870b10861f2c2ab8195033633fc56185010bc634241ea858d0c1e1d7c421860f09661dc42b887768ebf18e4258470b8e1e017c5048a3b0ebe343c0ba442f881a20ec2f183d50e82155c0ca819b19fe2b0c684858d0a02344c42185a7102220544228233195a0c0c2cc859306d2225c3e1842f0c7a1d7c17a87c4885f204440a819b102e065467f85571586342441d85e307aa163442282330606225c2c98843081a1d042cc87c30e161a7c1b485a7195a344c0cc8191085e017c25880810c1e)) (q (ReplayFast.packedGroup 6 0x29120a3c977028d167e31d8655113a14f42cf444f8ab2113a043c597010d08be2b8822e8d572e3c53c46a3971e2a3234ecb8f13111a5e5c68a8c8137292404d468994922dea33fc7e9013519e65598aca8cd71d6c54f46598eb62a82005c75b0015026604c8a9e8cab0264550463b8132002a312ca751255188e53a892e8c4329d454e4619904a246a2ffc82512e1033e067891a8bfb17fc31444938ed6124a2fcc5571a310bee19682fa885f07d421745d78c9233b224ac7dd127512464528c8c8113083404442ff85fe20fa011c023107d11fe359861888231fdc208436786760d9a0fec1c31365027e0fe809e87830b542484365850e0d92013c02710750afe1e683c0851711fc15f401f803e20fa05dc28b01750eae3e8880f0e5e0eaa1c5c2a507150a9e153849489bb18ec26e45c58ab61aaa2dec74715fa1c8a2b2c63714e508f62c1832d0352323c11e83988a5f296c3ad86e7154214bc553853d0aca2b1c4194147913a051a2dac61d151507a60d781e8871f0e3c568852f15421ce456e80368b3f2b7439c4147828e1ce22c3c7e7121d150632885408b0701040938581840602b22b8c0cf12e11596067830913a5154e43788608a830e24465453f8552300229ecaa712c228ea29dc817145514be0058aa111390b3640e8c9c810720f416680830d5218b20a5c83f0396041c0a5427583f209d217bc3ed05ed149e1968cd08a4b03c4079894f02990f96439866501810cfe331866101021cb218ec31d067d034e41f82eb020a11540e6805d01a50f1e1e383e50b2113be025804909e90826104884489d30f543a386ec89b3155c2de857087db348c33e43c18782165c37f83ec872b0f045f842cd86ea0e5200ecc4118861e241668a6d14de00742808bff107a14fc256c755107d121642c8cba88fb2054408859c802720fc5ab811710c90036009800d046a1fb2186c32905520c32174c2e9067d119e1468cde88ab20fc02e82eb0cf1113e44181eb15c90d1e19c834708c50f3e41d8405079e12b2225c83b0e8e1972163cc31178e263c5ee8991167a1b842e18b1f058e2f5c3b28950884f1dbc33144138c0e18a21d6c25b04ae2d5a1c7c0990eb62ac44b88a5914be291216bc20106520b5a012c74f0e922202011c05d11dd007e08b80250046007c1728b768673231c225432188da172432a42ff8a4a236c29342fb853202bc1198278857f188c31085fd0c4a267435142898b9a248a136c40f05ca304a132c83d0f9a1b5a120c7370d51083e06986e284130aa468340898c7a22a2033c08900ce094a0f8c4ef09d21eda0f4c11f084d065e41f8a590a6a2aa20a3cab515b900e63e5860700710516605883e82871cf41cd41418376207a08ac5d7125d043632c8324821333f45e740bb83620c8416f83388137260c4c288a716f1024e0ba8b26801f003c4e880cf166a211c5978b9e806f2a4c55a402b904a2152007c00f107a0474365800f107a00ac0498639006e044c41f4093801e2cd40c987f4806f033c4e9800102321f9c1c68113115624543a6883f071a17a44dd89b48057003c0c987f5166a20944de889b002b228c593401187aa1d34233400f802a226c41289bd019e274c0078a47156220f404b80110baa17042a58b5114b2298c3a680928023005441289bd019e274c41e80110bd22fcc41f4011802a20944de80cf13a6003c5238ab1107a02ec00a8639107a3074007855d0022033c4e98cf11922205c39584e515fa00aa008c233019e274c3a683d502ee00442ae87bf006e09042b6841f0b2a06041d883ad013500de2ae8011019e274c41281770f7e1d341ea883d183a33c41f989bd112204244088815021a1d34008883d0aba00da086c629021a186c08a84a519f504560bb80cf13a616240c08cf9147104361ea81770aba1bd437689350a5e04342c1839f0af904362c481810b2607a417f89288213033c4e9874d107a307441289bd002215745c28451006f000430e80370d9502ee52c8a630e9a024c1f9883f071a0f54233842b01761a2c30d86390d1102ee235855d0d8e28e43b9857e81271fd453b8b33107e1574049883f1482321417f84131572000458540938c72154c1c686810cfa21cc4998029079211a41de86e507d900de37681e9126a113c0c0402d8b820f0c3fd8580802b003c0088a47166a211c3fa8b9f005a296442a80370176274c34e80150126083c3a2863d0fea19ac2a984df113617042f0855d02ee08cc633874f05fa16d41de81088127226c049874516d1005659a87f5108e2e7c523802d14b2215405d89d30d3a00542f0811505fd005659a86cb0fea211c5cf8a47005a296442a80370176274c34e817d001e0052084c93512c500562f0866b0aa6045442e847d1352000400a85c112e6043404b874f0212210a086c843195a0bf2084c639136e137c2e08c1308760a241db8aad142d02ee59a87f5108e2e7c523802d14b2215401b883d0bc2003c008855d01762cd43fa8847173e178408a40bb821a137c05d863d021218f426f85e114da29bc29e855d0c5e083c1c685c51086304c21d8811102a100c1e7874d0d02259459884670d1624cc488861f073a2b6418d8143057d042636580010212082420985c516b6210c6098811102a1d341c685e114da29bc29e868116621a2c499891107922b6418d8467057e) (ReplayFast.packedGroup 6 0x8cc19985ab191e077c412834f091e23922cec377191e00042fc4415908a084c20a8213042a211411987430a8b20f42df87db0942135414f85570d9621542ce839713ba1e5c17e42d7908a0b9416b860887cb334442243338c720ccc2a2883b0bc60f543a685570b820fcc55189db085610c421b83e50b2a07ba2a2c817108a080421ec0a316d50cce1998844858f2e9c5d7843d17860bc416343338666182404b881716d6084c20a437f8b8232b42ab88db06fe0dd43f9898503ca0bf42a2854310a110f65e3898f13222e9c6188baf123633545e18a05167a2c5460a437f97de10f41bf40b181623452135c55704d5209631b862b0cae1b8639580c08cdf1e0c412866f1209058e0a78879020e072c5354153907a0dcc507413f90ca054c207813e820304040b188648a4325c43bc40df8aae2114119832d0b822bec53380df0bf2139c00087610d9617f442a852080230e0c235801087172a9c4b086e0868717041c580610685227e1b8889e928b0dd4483866086ff34741bf47e1876e2a3a350c7d30d41038641e862b1342038216fc783104a1f8416f493f96b22db443b8bea8d431c9435047ed96c21dda349c6930d2201145e044cf8c52133c57741f787e60c7c0fb454d8ec21532351c6970fda1a8a240c9e90902279a492c4df12471f9c60948f593a6208a474c9f10ac5013e027891891ab2db43ebcc7f0fad227e2408338903b137c630477196c61dc2405c87712911fc651c88468faf21dc5da47d592c22a9c6068aaf0f1b3174491434d869a321a3c3cb5913ae24fc351477d8caa00dc403477b928a1df2297c1590a5d0b7e6208c430f0629fc3c38472836f0b7c0db45ad9a2a16b23b3c5970fa91d5e59e8c731809027e11c809e8e531ca441d46718f9a19c2355cb6f153119ee17282d785520b5a1a2c5bf0fb612842af4343868a0d0c2dd46718b7e135468046698f1626c232cc2b1047516a63fd861313f21c9435389eb142628c22cec83d0b7e12841cb851a8abf2d7424686a485af045c16b441980fa1fc420c877a830b10640c2451f959e268a28dc843107a13543e684a11872235222cc1bf02ee041418c88430c12044c28f823b04120ac4652437f82e2030219ec83d148a1f3c40e408b811603fa16ec05f020e145c0a742678242045c3e8414b829623a413341438e56050a0fbc33703ed09ae1b4858e84cf0d345a0414b869a300a07aca39124903b64b08ac481bf157c2728c9080c316a4422832d0b56260c28d81cb00be21141bf811705ca03b415489190bc620ec0e7859d0a36072c1bf8983022e017c44f85e3107617942ed82e50296211442187cb0c720aa407682330e560b74100826704d625cc04380f501be1f5c0308cd285bb1cac20088450c7214fc16e881716561044472833d11ea1164339459d8b3a084c10a80a90d9624ea2cec2e5108a073c0ae8159055208cc29f8bd505b609ec297c8b51722203223ec20d0ead0dfe2d7837e88b31fcc2e0859d08fa15f41de849f10e50dfe4218c310f9618e4628884518e6260c3aa88770a36296c22c857114c61e3432c81cb0b82017c0688c130f6e0bb4338867b05621d8c3b0820f16da2b34082880b154e14f408989610bc621e45498cad1076057c54d81cf11b62abc523852f158a31ac4c38bb918ba31fc6508c230d561cac472833d06fe19a4307876b15bd1aae5f1893b02fe31d45ac84b116c2184c3b38b75174e310c5c586ab123524ee422823304760c0c18a831119c624ea4cec61b14712496492862c93132e2c35149858e661a3433049838c12210a47ac72b067a275447a497191b2225c50c496f8e56258e32185bc929f1f2c43787b6927725fc1394275853209d2497c1ff1349001631680050e1522ce4598950839f0c5c14e81ce90132d84404492b981a25bc31049298bfa18b20b2cbcf17a2043412f825902c922ce2a2810888b3274c22c89d08c1320f425088b288fb17040f7847d0c112026344880892472a4c5dc491b974e282a47bc3bd14051f463e8883c91cb2bf444047d189421f4246dc4a1197d232e39587cb11191f7636b8a59107e27444de882b11761f72463c23304fe31ba3cac795184d22d618b8315109d22ae27287b680cb056c0288064914f034407148a5865a1efa44ac129140d2206395856490fb072c2f1819c857b0af445882c090cf20ec3a3840b0e53178c5b2447988f2067a2e7c7db101e1fdc39485ce8beb02542fa4855912e0c1a423c58d161a052c2c547dd9076274441587dc904b31043c38c4285af0b7416b481f99421fb434e4711907e25040ad81cb0e2221920cbc619032e291a40ecc6b17711b5e52c86d690132ed435587ed914e2dd23f4ccbd1085027e04f86268c0b083417386d080af015c30286288fbb303452a86208faf163428a88e48fa320f43ed8cee8c33186453b8a4f112a00aa39cc3d50e711efe05781c30339083e107883e8f3f20ec06183f308e2009a17bc74305ed1e6649e816b17711e5658f8bc517ad1e3e41d89d1105622ea3c6ca77141a033a3b9cbb9141a188a3adc08114c114ae295845a8e731d3447b472d8b9a2cda391c02b17711a5634a8a388dff0f0c3fd8bee8ddf0dd439586608dc32abc56240cf819e29dc527889518d51b5e2b88a63149e065c5238c6a8a6b0dbc43744ad8c4230345238535095a))))) (q (q (q (ReplayFast.packedGroup 6 0x2294414812b07b706d421c88550ba10f665d38b21199a2f3c5e88b15129a09743cc8946876720f44218a80872317944df4007800e210a151ca0d1551059606c82a282c32ebc1c8400382ca000c0b04365846e0d921d6c0d910590e461688bc313220c8c1c84045819e28340224391932e2cf4450437f880223920c1c24f049a0f144af803d11f20f641e6818300be22b21bbc93f06cf262c14889910ead0d96416884d01b10cd6613833484bf2db443b898682c32f3c5e8832504be09640b041c7906e2f640e3435597ae20e21a7c957188d0d16560899886872b0461d43358b8630ea191cbc917b90b465e3898c858f18ec4bd400b801625ea145c97712f508f631d889c846f31cc4b640d998e60362118c3c5076508be39e83350e2a09ca09fc151027d08764758520843719a4421416387ea25ba01dc03b02c5022e04588448203040441f421986ee20fa10bc0cf1255073e19181ce83eb173446d41e583ea0a1c24341d585a210ba039c23700e506de07087f8835308c449741798fba20ea0afc0e10c4904f617a8366827719441b24111866a1c72070c6190c4102762f183f30021025e56684ce808b08bc53b402d88c211cc3164007908a0cb442280a3000e18f43218b68800f001c39b87cb005a0ee43058d1d018e21cc314836d193500de4fc8a30800f001c04b864d0802205c39585650d661ad4228894f0aae0d0a003c0a3108a04f44228609040e011400386390aae00dc47d85c1068621bc1db81ef0ae624cc2584045908a0cb43048049012e001c31c8925006e1d8c3b0884504660874611804516b6057c4d581af10aa1b9c09d809d09462ff41db85c10ae901164228609047a20ea003c283108a08cc19a82730e9e00dc3d187930222205440880e114b6011413e874f008a0a7401b82b1108a08cc3048207000d03864228609040e03841ea85e302220a0c4228233066a09cc3a780370f461e4c2b68557056216b449a8cd302be347421a817117bd001e2f0855719160e142cb83cd1412163c18d87ff147e041c28b8311061e24042b7861f122203ac15d800703a9057e4228233073103864228609040e274c2b886090eaa298c53b8335107604441418845046609cc3a780370f461e4c40a881111c223ec070837f1846027201bc0a3006e211409ec32d139d0446422833519a100de422832d006d011641d83d50bc623c44448bcd071a16d201bc8450c12081c01b8a47156218ec04b8ca50fce1b9c32a889d14b621dc5b68be3174e18243aa8c51154e14f44b08c73184602744e88c6b181a0e2c5578833130e0bbc0888037012e32943f386e70c1201140518c23013a211411984170092086c2e0883b07aa028c14186091076178c08981af0f3e04f41e289f682232d6449f878d16c21ddc5dd82c6813b025c4228c73148e2ac432a853d0c76227443b8b6d17c62e9c6288bbb013a0386422823d0c1102765ac8981130e0bbc04e800f100e2d8446a8777058d02760d48608808b21143048207014600dc04b8ca5081e1f7c3f187e7108a08cc42a800f174e1b9c5238ab10caa14f440388d50c762274419809b05de308c63987f70fe6225c5f182830c12314413984170e9e102c1198283053a2eec163877716c22d6402481b7042e086c10c83db008a01d4127811106ee0eb40704037812e218440a881109aa1f3425085bf108a08cc14186090c72161c48787c7081e00dc22c81e5020a08cc44c8855013a0ab40bd841702f2318c018814f02be236a0f2cb5d0aa2020430383e519960d142be825306e615a427f854903ca1c1c39f828a806f025c26a8587121e103c31c87c710c2205440887cd094216fc4228233050618242ab80a304e6105c3a7803706e613fc1aa834b0a920f841a7815f06e61fcc0f2889704660ddc1ed8984869f332c2a8808104a615f4383828b06d100de2ab834518460a0c04b88450466028c139874f09aa243c20786390f8e161c430881510221fcc2058097108a08cc42a8897050616fc2ab80a304e62a9c52d800b12c225ec31c887718e613543e684a117c62e9c61886090eaa31445dd80370466105c141821703fe0864022824d00ea2dbc1e28c6303de325c5bb403786ea13fc0af834f072200dc2b889d30226063406d8918881720ec1ea8cb887cb16cc269856087c320ec1ea845c87b70864355403796b22db45318a770caa1df401b8833127e2eb433f8bc719422f6a1c8cc4118861a4c21343778222040c432434f92a2150c459433396b21fb216bc30f0c6908563a68684842732542428ba281bf0a7c1cb83e10c59025e04b884481630ef40f740978c12081c45b8097016220ec2f183d5041a0ccc1f2884510ce1d1c205845b05ae17e441e86530906037a058c20d164e211204bc845012e0aa4109867b0c721f2c03d823310761d342f185570e522fd423484310b8202c41b0421390760ccc41e82d70c7a0854100821307e620f43ed84a10b7e08cc41d85e30aae2fd42348431085610dc3658d0b0912198442a83da85af16fc26a8b250879025e04b82d7069e2da4422434f842608541a78c8f10890d3e10982150506211411983910a890b5e199855705ae18dc1a784010b822bec395888100c216ec3e580870d660e8c2c7434f908a18242ce84010c12178408b82e50396250c4a0884505520b5c3e5841506ee) (q (ReplayFast.packedGroup 6 0x25941c687e7142a1bac014856e812b2db404a423f87aa2f3c5e886df0dba1c245828a3912660e0c10a413d98a218e41588c231322095c5d783330fea2aa452d87e7021503f62ea84a1014615741418233065e2da431c874d0d960e3c07e879b0ada00cc05b88971991039e0898416812b0ccc1ed408d8c72267c5fc847708820e5c01985990b2628e450b87e30fbe248438180e6806b005401a80950d4e023458840df8c162fe406f4095812a00d4196823f0dfe210a046c007065e093c41e81131836028c197824f107a001c01a8095047e005409e874d07ae010400a8007022606bc5a883d702fe05f42ae86b10d4e0cbc2d0804907aa1c8454c83c303fa0d2457f805f1472023428f8af50b22217400089350c520e7c2bc423f800e20f40d78113002a32640518c1b047e2d440be8a9910be1022127c24f10850f6e5dd87d705222cf4425828d975e107a127c6ff006b0cb401a4231946a0f9c279412d98be2c12052c8130fc61d4201ac015084e02543a68007014608cc05280351085029641e856b0226081c36780410aba05f40bf8aed1532210c43787cb014a04b428f843c825b0054020883d0092044c1fa884302fe05f42ae81cb002a0f543a681fd0692017c57a80010c520e8c24c8a6b0b121d9c49a8b88814b081c33d81cb07aa19343a687b70f7a203c40987210e321f7c0524035800e028c1ed82a1002a109c04a8035183615ac024855d02fa05fc0e58a9915da04b42f7800115ea1022096c041039619ec1ea864d0e9a2574437880f10261c8438c87c7014b2fd457f8954806b109c00380a307b608cc00a809507c20f6c00380a3084e193404a80150e9a157421b887f006a0aa420284d10f5a1e840968007002a028c43f804109a22bf45a887cd09420a8411983d5051a1d3400081a90bde029430f823106922fd412783c7043904b6365812d00be07f44858a42880b00541ed80a3086e00d45a88095080a04b4204c05f117d101600a83d5084e08cc21543e19052215443e85d107ea0f821cec2a91585093e37686f5126a0e7463840418e9a10241c481fc806b00541ed8007014610dc43f842702fa05fc54c874d049e10140208035087b017c1fa81fc880b1574365800115da17ba127c3db086e173400380a310fe05f40bf8a990f9a1284119801507aa109c326874d15aa13bc1b7824f006a017c0fe84050e422572127c17f0aba1b2c4d1824e886f0d9421343db9086001c0938113025608cc0518015084e1f341ed823307aa10ae2ae817f0d96268c23343db90520f6a213c32d014608cc1cc8095002a109c003832d014608cc1cc8829035e20f42ea812b1086215456a843c884f21f44218007065a028c1198399105206bc41e88550ba2106e20d83e188562fd21a0c83d0e9a0a1c152838909ae0d040fe4095865a02521ddc2b10fd102564218095000e109a04ac843000e070c04a83bb10ea10dc43f8a2106c90eee00381c30776049c114812b012a18e4510883d10861f341f082b1055a22c44e486cb16a6068c22c43e1800e0f844218a21107a1f340e183bb024e08a40958095002a117441e83d50452157436584678b9a093a22ec1a307b511660da843d88721742127c83d0f9a128456a824f08720c4a127c1e108ce093c51f83c50879114e2648452887b20f414f857f12be00f451c861b11f10f861f088428777048c0be887481bf182c41e84a10ff60eec06f4395872a1f6c4f586f6886f05f41cc858310b9037e41e85ef0f9a037a00ac015108510d643b8696885f21dc6504015800e005441d842794421bfc41e441f9846095a097c3d9184d00564218015000e20ec04a81c3025e0cac1a8817f19ca2884094836510fd02de4af81ef0b2e107a019c5d508820e5c20f4015865a001c41d8095038602dc00a887f1052048c2134015800e20ec51081c3016e00cc3a1837b10ea0052213c17f01250dee0958123024e08a40c34365907a1f3425082a715f6176426b8b3a816f0cb405b4257977630c41b240b7800e20ec51081c3012a109c43f80330c9a20f442187cd0942095c11980071076288441e8843006602dc26b84d1167d095e3958afb0bb225f42f74183986231f4327899b046e20b406c884d1892312c6208c430eca30d41678256816f109c003883b038621d42ae809510fe1754510883d10861f342508033036a0a7c1b7865b016e225c1bd85630d4a1d8c30d84b515fa19da05bc0071076288441e88430f9a070c04a842710fe175425084ef053e21d4019864d0b020a340bf855d0e86175441d80950d96268c0f08467147e02dc1e28183133a07ba213c0071076288420bc12b071f20f4421835d8f9a2a0212bcc27178a0d520c3c83d10861f3425085d5030e06d414f885506de174412b86070c1e096e5fc8a3908ed095e42187cd09422ca42b182b10ec61d84437835d19a62bf41e988870d4901a612b825b109d00ce5f18c231076001c1968bbb174e149c4e98a21148a033c1c78ad10ae219545498ab515ba097c177884307c224fc1688991012a2da420a82a102ee01a418c80330475105661880cf0ae2195455a8add174e24fc5ac884318462a6c628853916c21ddc5d7836597860c8c59e864f13360f941b2440b892e0eb21f2cc311892312c6208c430eca30d4167879487c3001c510883d0f9a025419682330732) (ReplayFast.packedGroup 6 0x2dc48e40cf82fe05f42ae80a3065a2f8c31c8bbb174e3394119893f00de0b4409e8842816f1b54185891109e2239a019c027107a18e401980b70d6a1acc2f780150e361c4c53482a70b7902de019808d804e0ff400a4073926a15e2019c033108501a606f85cd016d00ce019883d006a18e427d4033804e03f4421808d17762db401a887716b2001c5688a4515622a4c04c823d106a261c5d382ef02ee14f456e893f05a2009c41e80a302fe05f467288c914b631441968be30c7200540198383162e1a4410a8aa90dba1fd45e88094806702345dd8b6d006a21dc5ac800715a229145588a93013208f441a8987174e0bbc0bb853d15ba24fc16880a302fe05f4672855d065a08cc4fd828317c620f43e980270c7200cc09089cb019e0ac417c813d184629bc58d87cf132207c4275841506c2274432b85970bea0a740b581ef036601a403940cf800e028c41e8035004e1f4c5f1832d152605fc0be8ce5006604844e58bbb16da21dc5ac8ad1148a2ac404c823d106a261c5d382ef02ee14f456e893f05a2232452d8c51046627ec611899104ae10545d789d1066609f42fa829d0fea06cc55480cf16361afc18240fd9086001c051832d1052175400a83d5107a1f4c3a684a101fa0a7c09087bf10fa08c207ec00701460cb4414883d046621542e880150fa618e407e835f02de1efc43e841a81fb001c196823310aa20f425080a3105217543e98639002a1d344cf80fd002a0f54094812b077606d4561836f110e096a07ec87510fa0d045fc80fd0abd05be094812b036a0dbc4a740fd856201ba067cab1019e2aa44e88b1b04fa22d2046c0151086267c41e83e0806720f45404027806a009c01987250d4e0cbc00380a3011a044c15083d70396005402086cf0aba05bc42186390ff61f2c30989ed10de284c3bd860c811b00d4013883d00660054358808d1085037e31c8600811b1a9c39286390ff6182c3098be710de175c5098bf907821a82013c32f000e009c04681131835023601987191086009c019883d094200541ea832f006a1d3400380a30e4208cc41488550baa0dec3df887510fa01041a4808c804f00cc38c884317762e9c01a800715a22a4c0bb80fd144227442b880990a7a2b7449f80331026203c06f8a47001e0ccc5d78bc306462eec5d38b6d10ee2d640038ad112c22a4c0bb8aa7051620d44c382ef144227442b880990a7a2b7449f82d1035e044c3aa801507aa0cbc618874d01461c8411982830ad6272c5a886af038a009c52d82df18d62ee4611893d1062251c4cb894d030631f4628864f05ca0aa42488c4904261b4413c840b061e214c31a8c4503a230d45e78355184d037e01a817701fa157406f803284830f3c22940df8942267c00381af0226288400a83d51026203c19786390e9a028c3908715046615ac5a8804115fe009c1a487ff01be24d415882a915da2cec2f783c10f8e11cc50b40fd81fa210a109c1770aba0f5419780a30e4208cc5a88a3f15fd03f641e84a1082e2eec5d38b6d006a21dc5ac800715a225845498177154e0a2c41a898705de291455880990a7a2b7449f82d10fa6157400a83d50066204c407832f0c721d3405187190e421c5411980fd06ca00ca07ec5f516a22744357834917ea2bfc0678a5b0ffe1fd4635833318462ebc5e183231062037c49a82a918a2060c4a68947127a2ee419e8b1d08ea1bda06fc7d30c72292c51c857d0b8e0dd433940338066210a05bc7d30c720f0c45c82410d7a0f72019c0350f9600cc3fd800701460cbc31c80150e9a0f5407e80df000e157401a832f014603f41508033002a02dc0d78b5104261fec31c86bb0d8627b416189ad12661a2c347868d005221a42bd87ff10020fa2109c033006a001c19780a301fa005405b81af16a2157431c810f821e01bc11940df8f7e306c414887510fa11e441e85d514fa08c41a080df011a0cec35c8394821f00d400380a30542157430987cb0ff618e415888710ef6126410940b78c7202da07ec035006618e408980b789f620f2019c0e7071e210c00380a302fe05f46728c51174e2db401a887716b22b4419780e7054225845498aa7051620d44c382ef17c62eec1cf8007014605fc0be8ce518a215745d38b6d006a21dc5ac8ad1065e039c150896115262a9c1458835130e0bbc1198be30c7200543a68bbb00661d5451081af07ae27445a88571013214f456e893f05a204f4037823f012a1fd4554824f14b500ce01a87cb000e028c0bf817d19ca31442ae8ba716da21dc5ac8ad1065e039c150896115262a9c1458835130e0bbc00a83d517c618e43a68bbb148a2ac404c853d15ba24fc16884050066070c4e880cf0fea0ccc1ed8bcf17a21b7c36e8709160a0ecc51c879b07d900ce5dd8ba716da21dc5ac8ad112c22a4c553828b106a261c1778a451562026429e8add127e0b4425087cb014605fc0be8ce518a215741418233065e2da45f186390e9a06842ea80fd0c5e00c41ae84cb09a21e6c52d89190ada00cc05b8897078a0d7c039824d0c52043c30e86830d16140455487f506660f6c4a885471a15101600a899f07c30d7444885ee873f20f4523800f14422ac419989d101322ebc067853d1786201c49f82d106460e5e59e884b083d0e3e421832f000e028c41485d5002a21f43df823308f2215420d8574849f))) (q (q (ReplayFast.packedGroup 6 0x2ed41b34169822a252a0a9c83f0fce132c17f413d8c261f6c45c412d865a2e8207ac82b104d03ce611836681cf03cc240810c819f2db440540bf907e0df441d40bd9862266a05bc4691509027e1008c58812717fc0cb4007800e2112046c15b009f070c0274073852e0c9c18e406998fe10ba02dc5ef11e5013602685190a3a1f64211404d8a322a1a025c74907ea230a01ec1cb08b500d62ef85f680670a8c30c40278b4a1a1a00dcc511099001e1968006802b214c2054007800e006c0518829035e20f42ea8233002a00cc3a383d5004e1ad4359871b060e225c42185d1006a1efc43e85ef09ee2b5463c8bbc804f005400380a3003600d443e87bf10ea0a841ea8829035e20f42ea823300661d1c32187d30096001c00d80a3105206bc41e8027006a1f4c43a81c5002a21f43df82a107aa06b40d985d5046600cc3a382eb03f20d6c149804d0c660abc08187fd1586128c57484e90462187c09682bb0582156c60788b505920764421877905ba1d8401e404d800e028c41481af107a1f4c2ea8233013e18c4421885500d2196c30385ef0369012e421847910aa08c4025808d0abe0ac4561404b8ab6156403486070bde18a41b781b4807b17bc5ce4035802a001c00d80a3105206bc11980330e8e04ac0c3401b804e05f401a804b000e00d40d78a21006601cc00d87250d4e009c0bf80e70c8600541ea855d0e8e028c210856b16a232144d188ed010200f40968a3f0491012e210885c807b1cc41f3834d024a0e9a01ac03300e6006c00a86b1107a1f4c3928643108616a430986d88037210c11980a301ce00540038035035e2d44510801b00e6009c1ea80330e8e23b404083f5028611842188084806b006c156802703d6000407387cb002a0f542ae80330e8e0bac41e84a1006a1ad42f7803d00be014402e8b9d050e1d8c59581070582012c105808111b22f041b984f9036a2d42025c0010d6a17bc321871912b900f6039883d01ce1f2c00d8027006600d400a855d00021ad42f782ad0c860f5417588ed0e321c6c389808103c619144f289630db22cac22788d90a2a0c6c2598a38806b009c451835b0446009c00388a306b60a5c019817d02fe039c00d82ad03d600d4149804d10fe12bc049883d00020bac00a803d0da2075c47785e9048100f600380e7009a21fc2ea804b0036009c019864302ee157400a8747007a2bb4437404d80360ab405b403d91da020441e84a1055a1f2c1ea82eb16fe236401e8935084a162c543803b02a628e2025c01b107a0ab407387cb000e135c1b781b5016e068200dc0270d96108400d403d820e064428c810a805b2ffc08686d2803700cc0be802702fe039c039883d0b9e1b2c02c862f0f96190c00a817707aa15743a382eb1146024c59c804b00361ad435987190e361c4c57e886f0bde1f044ac848911060f0425f89930a2a28e4316858d08c21ffc4008472803705dc039802702fe05f404988a306b60a4c14b86cb1672012c1418033107a173c3e586430aba005406782b105f2006c0e5808d0ffe20040168081017e0932016c64307aa1d1c042866311b21c5c026873109820f1c016401b85f20ac402582830066001c01380e700e620f42e784a10d9601643e5864305d6005461280f50baa02f404088dd09e6087419f8251010a14cc43c801b06b212e401e871500b60b2c2fd845681eb012c41e84a1000e30942ea80bd11ba13cc1268879061e05a425740cf804e0bac00380e70d96228c1ad8293052e2ce4025883d094201644e587cb016e30942ea81b311ba13cc43c8169019e12ba05bc17700e6009c0bf817d012600cc41e87cb0c8600541ea855d0e8e072c0468935107a12842e681430d5205c411880f4811b072c1ea874709d204b457f83b114121cc405b407382fa05fc013809e80d320f45948535160d00d618a880d03b603aa019c527004f210c01a8027006601a404687cb0d6e1acc35a8007035e288431c80150e9a0cb4051856b040e1c6c3898829039601040fe85bd0aba21bc1ea8383093204f425283a3142e23cc2cb8a1d09ee0aa4039413d8aba06043b38a16811b01a4046410f989203f661a89790815033e45a8a22816f1c5c23d4069800e00cc51089d10ae2044c3aa80350c7221dc5ac8b6d177600545688be3065a028c2b58c1b040e2a4c0e5855d02fa05fc553809912c208f451d883515ba261c5d68ca100d2291c0078333086a0b4405b823f05222cf442580cf14b631ac5dc893d128e2ec407e8c5119c903f61968be301bf107c42140b7908600cc0038207006a18e41968113183615ac0e58069001e0ccc5b68b5915a225845538a2113a215c4549809914762b745d68435177621dc11e8835130e328416880b70aba043a067c55d0c721d3412740b782fe05f4051832d17c62e9c6728baf18a2210c04acc231322107a034c03510ee2db45ac800715a200cc51089d10ae22a4c04c823d106a261c1038961154e28ec56e8bad194200541968113183615742b58755004e18e45dd80b7047e262c034817f02fa028c1968be3174e339462888c914b62aa43fa8095108502de01a87d310ee2db45ac800715a200cc51089d10ae22a4c04c823d106a261c1038961154e28ec56e8bad194200541ea832d0226306c2ae856b03961d5401386390e9a033c39a80df0df605b451c87ff1002) (ReplayFast.packedGroup 6 0x45408f814b023e210c478820d04660ca455c81630eb20c1c15482e306220c0416c88b50516137c184414b907602bc0d98141035a1d1444781c90519045600288430f9608cc194883f044620ec08a81d7148e1734250814b0e56190c1fa8aeb0d52025436381f507c621543bc41d7974e2d644b089bd0bfe2a9c163883f14b600cc32a853d13021d540158c0d071619fc1778005022e2eec61183291056075c321874715f60fd46678b9b0d66084c5688567034a14e449b89d116c220244eb8251175e096c5e18831029d075e41f814b800a045c106823306521d640a581a503ad023e421883d0b9a2cdc41f84a1037e08cc19486090f5a159c41d8095043a0c0c44b89e1011e2fba146c20d04660ca418382a905ae0b8a145cb9301f1088e41f800510861f2c10682330652159c14c8cb5134e088c3218a01134e155c2e088551a3a277437b4223800a0834119832917a5053e41f82e7022e308c421820d04660ca461882a903ae2a4c1808d03185e1d4c4a6864f06aa02f46138c35189600546228c4117fe0adc0a7421388a20c220ebc307055214fc188830105b222d20a5c233000a0ca41068bd3022a210c3e585c1196a155c18481f70bc603443d98143029621544ee8a30822b045c421823306520ac43b087630f5a34a432c8915034a0c5c18a823f02c60db41c4836281af20f41ba85cd0fa200e42f74089876e035a03ccba9076e27ba039c62d077a23fa002c0051085018e19681c3114a223c0eb883c800b0014039832d0f96341c15888f2800b01cc0e7800500e601e40df8063165e296a031c005065a044c039811511261d545d38ad116b22a9c4de85ff12c20b1c41a8a93013214f456e867f05de00cc54d8539101209446118b6100f2061c41d882b13a21dcc49e89d7175e096c418854d00c6156448a8088839f20fc31c8922837f33d441e4115865a1d545d38ad116b22a9c4de85ff12c20b1c41a8a93013214f456e867f05de00cc54d8539101209446118b6100f2061c41d882b13a21dcc49e89d7175e096c41883f701132eec5e1883b12c22a9c6288b5904ae060c5f1894d0c862bec07a894f14d2291a03cc32d03862294057811311fa1f42039c00500e620fc03c8005065a08cc5d38ad116b226f42ff80730126195411e88350a7a2b7433f82ef12c22a9c41f84e109b6138c62888551526308c54d853916c220241288089065a08cc3e580af0c72067444980c5146e334c3188afb0ab60edc1e98b4f15762f942bb4089907604540b1893d17c6275c4c8828c80f3132c41e84db09c630dc41d832d1a0e0ac415682af018a02242f98641198a2ea448385e9033e24543a78631076e0f4422280790426038a039c00500e60cb45b880b3016a038e4d18d0680e700140958073114a20ea04ac37513de00e4047c3b70bdd01ce002832d025622940478a5b0466215404a8ba7000a2b445ac8aa7137a17fc4b082c7106a20ac09588a513a2011432a853d15ba19fc177832d15262a6c29c880904a2308c5b08207127a275c5d7825b10621d546288073065a308c5498961154e2e9c2768a4701ea034e4a9804c80e7018c1d48b591776095c5e18be30306058c4a684d700e5025641e82a70b9a2fbc1ba84d7076e104c583408f87aa144c287851100f22a1c5c9874f15863314062403587aa1f2c4e08a290e822b6c4d8878119621e141f18801144e00d44284073948e03d2031c233065a308c42a8171088e1f2c628825717c6190c370404d9766060a002c04d000a260a026c83f09be018c42140059086001403980050232137c27284e708aa20ec0b1804c80e70c2441d816f01a5018e2e08c6111e2088a026c31905d608cc0df832d01a2023c529807305160e6a002c7cb0466170468e8557000a2d644de85ff1526074404c853d13022584553875518a22e9c26a84df09ca139c52386e714b600ac54d8c4d17720e2c62e867f16c220241778251039e20ec4e8882b02c6208c1968be313ae2ebc04a40058612034441d82990386038c031832d022618e40a187b70f720ac43b08763081e21546698acd13ba013444f8004839f16dc08c81cf09ce155c68e87cb0b821ea443783b70ae607bc2588930839f137c27284e7039e0a642ab8d1d0466170419680d1114e18e442a814313ba227c56d41cf85d6073c02e823302c60cb40e18b45060e2464145c27b172105a64de809315362abc4248b6116ea2e2c5d78b21050e039c0b4428792a6192a12dcc5b064509465dd82d0849f32cc060414f829e20fa120c13d148d056e39b87610ec618a45d48c76829f056c028814e82970bcc17a814b0e1d08fe1068759046b18d423e4179907620ac4e889bd153601140bc423190761d1c4ed42238a9a2b3210ec2b3056a0b4c2f98906842b00e4314421386f22fda103c9bd13a2061c3b941fd846a09fc13c41db87e6076a0f8c46b1841076e2f18464835b0a540d641d98c861f4c3774133822607e402c80b5118101961fa85cb10a1011e0238064815b04cc05641d78fa618e44e441d1813208f20b0cbe302c106d610681b3815e0a6413841ad84f609e20cbcc3106cd064605788c6822b26f408a40f5937a20ec4e880f4830f26f43c7416b974e05aa0c0c84112ce2c8a0b7c639124905b626f87e709ba10ea08ac83b13a220ac08a410f984e0d145c1810e82d7)) (q (ReplayFast.packedGroup 6 0x229410b421d9086308c10b887718a22b44002832f16b226f42ff8a95015e2a9c4478961038606ec0e482c7012620d432a8a3b15262b7454d867f0a722d843448ca1043a2e9c120c233060e0c445dd8c3117c62d6440482511322095c5d78333168a09ec1218905179e0d9a10bc2411086085c123c161107d085e0898ad116b226f42ff82410c720014197872b107608cc54981d1106a02640bc888515ba19fc42188550f96308c41589d110ee314438c8217133e2eec553853912c22cbc57d808716c2296c0928689040e2e9c650893d1012275c1288baf04b62f0c4188183129a30bc523854117f20a22120c22315a22d644de85ff108600141978a9303a220d404c8179110a2b7433f8c2317c620ec41589d110ee31440898217154e14e44b08b2f16c2296c3448207194224f44eb878704a2264412b8baf17622e9c1208c2e84472cbc41f41cf90861f2c3fd81ce824b1a9c092403590760014197889310fa270401a85951461085e68384c70541073e39b8613169227ac5fd8ba509620db425982228113170441d8c6507e60224692413d937a2ebc5d88ba7128e04f449e8a470c4506f61e685971619069e187831506190316363833881131a2c43986c719ed013641e82a70cd900161968004803f1d8c4554005908600140a580c5009a170403d881c80272eec1b34005800a01340448ba7107e210c30487550f9618e44de85ff14b600cc32a823d0466308c06285c110ee2db45ac8c3105520b94104855710aa0c1c11d8bbb154e14f42238a93061e0c4418b896102e226044658a9b018221cc4c38be307162abc45e84b105de24fc1b0860f04a2120404e8c651322274c00f88bb178a2ee41488c5d167a0ccc3278baf017a2f0c59083e5184e005461a8c4518820adc00980d114a1022642187fb011105be41f89bd0bfe296c0198a9315350316002804d108605bc119885501122e9c1838311061e30c46118bbb18a2023e304883f022603445b6887716b226f42ff8a5b0066195411e8a93156a26044c382ef153621543aa87cb0c72155c68e8171119621cc0608be309621cf445e860f04e60d84632814d053a0a5404e8141038624144e9884f11760b84626894301da2f141bb408990861f2c31c85c10e6e182c571861313da031c24285611912183202bc83d0b9a0dd4395808907862a9402b408d82260232026c32d108601340a5883f037e2b4409087bf018a210c002883d027a2e9c4de85ff148a186432a89d10296296c0c38217110a2b7449f883b0a720ccc5d78843000a20f409e8ba716da21dc5ac89bd0bfe291430c8655047a20d44c382ef04a2308c12d8831012a023c3958c5117c6095a0b4c9bd153605e42b38092809b0cb4421804d018b0824062404d809a047c10e8ba7000a2db443b8ad116b22a9c4de85ff12c20b1c41a898705de08cc1968c2310860c1c1548bbb06222a4c11d8cd301320c5c29e8add127e09440b48855023e00a461883d510562e9c5b6887715a22d6455389bd0bfe25841638835130e0bbc54980990a7a2b7449f82511776047c42187cb0c72308c5978179107e296c29c81a5040e061c199893d175e251c12d8bc3129a20c463e864f017a04645f1872b07ea11fc66780a5010e06f42ea81a700822fe458241bd90861f2c4e08a1702e22fe41b6899507e206f43d68785136105a641d89d30ace02bc2f8883f01262a6c29c8333175e096c5e1883102c2043a062c7cb0c7208cc19683190eba196406282af055a1edc41f85f316e1043e618810e82c323c457d8ae11675043e5f18a51167a05a4482810e80530f543a686390ace02bc41f887d179a2ae43f3838d0d0218745fc8523005104666188c2310860f641f28c27002a30d41a78c451082340c482404d800a210c6188c51043a2e9c5b6887715a22d6455389bd0bfe25841638835130e0bbc31c8233065a308c42a8a93013214f456e893f0232210c568882b0e9a01343e58639015e223c0e581c3107e2ae43f38a37071a1a041db83ef0ab626ba026cb6d10ee2d6455389bd0bfe25841638835130e0bbc54980990a7a2b7449f825118a2308c4218b2f02f220fc52d8539040e0ccc49e8baf128e096c4a988310099046641d80af111e070c41f8093039e1b1445484e1153604644378bbb0a72224c57d855b06661da40b042238c261fec24c849f090a18b210ec73710860b0c34586130f96325431c89ed1692182c5fc821d083a088a10ec8430ff60f0c1ee41258e6e210c3fd86130f9627b40ad8cbb006d018e09088a4800b00144214057907a0a9c1ba87d300ad001609280630652001409286a70c261fec65d8afb00c60454119820d0c261fec39b83f50e3e20ec17d82470f960c0c4f282b1006d018e002806315f60452031c6130c861f2c0a483f708020fd41fd883b146e056c031883e824b0014092821d0447171408ac6130ff61cdc1e187cb022a056c2a889f90932216c5d486db16920db442c421d86520fdc10e4125800a0cb40928b9304660e6c12383030c720312092c12507ee0014196821d84660e6c1238306824b20fc002832d0b8a056c1198307048e09245fd839b11da128c07f85f2822b0dc40928338800b001408a82330652218a0ebc3711402270c3324095907a02540df4163907a17bc0df414b8e5a20f208ac005011e001410682330652) (ReplayFast.packedGroup 6 0x31744048251132230c45b0893d13ae2ebc12d8b3d0c9e266c41f875514b620ec1ea889b0aba01f44f780eb148e310c07a8c49050e309c07e4137800a05f40bf8211113605dc05586270466298404081eb000220fc30282d905b6047c42182e70f9606cc41d83d50eb2157446c8137107e339c51f880d0076056445a41378c5224541db80eb095603ee39e890704ee062c29788ee81d720fc06288470076165c0ac878b116a03aa062c83f100628fc162830f178206e466d40ab907e181416c82db05ce06cc41d83d504661d6408f80b500b22ce409b88ef007606e41878a3e80472114002817702fa05fc10888430046031457d80558f961cac47880fb0c5e0154055892d042903ee1148627000229840b28ab6818b2bec002855d10760f542f481e713ea190c55c88f10d8e02e643785fc804721141548845000a20fc44d817d02fe084408f88430f96193464080b903860174011813715ee045c31340b9800a05f40bf821110861f2c57d80b910de08cc317814f029102e6002817710760f541fa8ccf107e226c326817d02fe084408f884305ce1f2c57d872b0aba03ec002817710760f543a3883f0c9a210c17387cb00b202e441d83f50e56210c002817d02fe0844002889b0aba08cc05a8935170e05c424480c4817302e40a540fb8452189c0008a6101f6078c040814911b218a42598ce7147228fc582858b19b6041c5e082c082cb02040a4414f8eb6189a05cc60f017212c20a5c0050aba0fd466783d50fe1050e11b884d081632a40b2413d94b620fc41d882b040d04763aa87228237114432187cb102e1cac608818f129d045e17588ed03d6020408b411984b609441cb4117995612c2088c331015e09c207bc7db0c0e18fa074c43308bd02de1fa8ccf0e56190c03940a9876e1132048c0b706c100160028844811f07c441d40898256044c0df4083877a11a4519407d86e228a401c8914805321544ee4005846601f40148005065e020c4218303112e3442041c2b1108608cc03e80290b82001419787cb10aa155c50d407d810608cc01488430c12001403e879d0f4e1ebc3c888e1102e155c19782a910aa08ec68e80e910060c5c04488730d8a04ec2b784b1107e017c303811705ca02bc49d82dd00762cac07b4083810620ec14c807d041a00143d387af0f2200a442185c1065e32d41198855134e3474088408380fa00143d38029065e0fcc0688119012101e62e08ca3107a0a9c03c808280fb08cc0478005065e01f4158875c80fb0014014808f1086182411988e10b820cbc6528587081e20fc6838319055e0ab442a810500fa18e442187cb005207dc09e407d90760734054820f00a6038c03e8a890aae0612047c029011e260a088c1d701d1023e00280290b7216bc2ab8815102217041978843011e00141978091912e08cc183408f811e044c08e8199023620fc42e811105621e8c3c98301100628240a5814301221b32088c84311c2161a047cc231086001401485b90b5e155c40a881118a21704197811105621e8c3c98c311776034456182330cb2282418183150622052c39b814301222e9c2cd808e8223210c002802911c2161c01480050b7208cc42187cb184625844de85ff154e0b1c40b8c510b820cbc5ac883f14b605bc0198aaf01a2195433c8ac5130219fc088883b13a618e40a08a931a3a073c0748ba70902075c17788bb0ee608bc62e829d0481052e3e581d70c5a1224307836d0cce1f8443741198466044642187cb03ee046439e8111027b0274074411983ee210c3e585c1194618e451840b7877a02da074c843136218b4307819a80c71a7c25840298052018c00288430f6206fa01acc231776262c4c88843152626f4618825706ce2ebc5d8801d174e209c37f8a46805300a4421824700c60014197856700c600141978209005220ec3a383f5199e018c002832f05522b0c01a883f0bd219745438387094e12a457e8908806b018c1548029000a0cbc32188430f962b0c41d83d515f61d1c1fa8ccf0e561ec43ce811915a22d644b089bd0bfe2a9c163883513a220ec41580450caa14f456e867f00522bec42183f5022a2e9c1778005101e018c3d387b105520cbc321811f0f96069411d8317062a2eec6118ccf0e5608cc11a8a9310aa340c0bc8035131614e45c98b611012296c14880e91062275c5d78bc3029e291c250807318f607d208cc233010e11fc1f8885517f218a40b8849905fa0ef42bc40e9830e258441d882b13a22b444de893d15261dca014c9bd0bfe018c08c8a9301322b4408f88a50126051c5ac8ab515ba19fc002832f01d205a429c8b610d12207c057888f03922584553887b035606c45f18c23046606d45b6833310ee1a8c154825119a62eec3d389910f5e073c0148ba713a62ebc12d8bc3021d0466111800500c61e9c3d7811f15a20cbc0d28a9302d2073c5ac89bd0bfe274441d882b008a195411e8835156a2b7433f8ba705de08cc611884317c60014197886305520c1c0d38aa70a7208ec1888bbb12c22cbc404831714b60b4411f8187040e2644199893d027a251c12d8bc3129a0a1c59e8c27068602f408c4063842e0874421814b037e018c41f421d9076085c002832f108606fc3d2883d1086128411985cd060e21544f08575076e0132039c3750b9a1aa40394217843a210c0b0883f0226)))) (q (q (ReplayFast.packedGroup 6 0x296c4a982870eaa20dc6138343017a0f9400a807905e225440c040798f9618e406088bd120e0d84039c3f7011d01c61de8aaa80bb001442288430aba058402c883f0baa0174031c0af0a950176002855d000621140bb80590ba617240b0883f11960f3419b86390e562c0c3a1883b07ea02940418ce10e0a017c34787df0d061b94172814a80471f2c31c8005108a05f40bf889b0aba17344b98023015e251449980b110e5008e00288450b9a08cc44d8a8306ea1f2c31c883b0046241c1fb808f012101663e586390e56232c04380b080af20fc52d811c806f2c5459040358c6e1b82015c83d107e1d5452d883b105627445238ad1137a2a4c16640238c721f4c1ba86610d2201ca00fc3c90105000e002801f000600144228023107a05f40bf84431076015c0314023908a001444d8023108621140018005114601c41dc8114804700ac01a884500460014451889b00060f0c39b8059046620ec1ea85e913c60e046158cc2806b008c0158003000a210c422889b078615743fd88f1135a016442d883b139a2ae442c402b800a24345ac883f137a17fc52d8033000a000c01b88450fea2d8456886550a7a2b74344896115262a9c3aa88430dfe291c0158bb9127a1e1c4eb823d106a19fc40f889b18a2008c5f1870100b220ec4e8882b0069008e0118002806f00142ae8003108a0cac0bf817d04220aa44218233004606d4055883b0d960f54105824504de0fdc52b81148047190c57d81248007000c002801f91362112001c845003e00dc00180050e8a016200fcb2f000700dc001801f000a2114011883b00b3228c0d94023800a0fcc0ca88a3120e01e2001c037004620fc4228233003e2f8c4de85ff14b600cc32a823d18a22e9c0028b59032a064c0c6817702fe05f4451816f07362a4c553853d0716018c03882710eb22eec5578281027a25844c0867f10761d3c14b8c5d05de178c1ea880908b624640ae8159000624146118196803f00dc011884315f6190c40b87cb003e0dfc152811a80ab2bec40b821305aa2bec40b840104260a942de4037806e0014422817d02fe01540318b2e80ab00dc5978843000a211457d803702fa05fc4518054807323c405c4037800a21140be817f006e018c01c883f006e02bc422854b000a05f40bf80630c86210c3e5883f0226228c02e81c3022e246405686ca806f00dc0118ad1000a21140bb89bd0bfe2a4c04c853d15ba2d645d3883f14b600cc3fa880916c22584553813d127a275c5d7825b03a220d433f82ef04a200e45f18b3d1096314406f403980a2210a01bc83f15a200144228177137a17fc54980990a7a2b745ac8ba714b600cc3fa880916c22584553813d127a275c0e888350cfe0bbc0118c51006e2e9c5d7825b04a22f8c59e884b01bd00de41d83f5199e001442281770046190c39588a3046620fc56889bd0bfe2a4c04c853d15ba2d645d38a5b00661fd44048b6112c22a9c09e893d13ae2ebc12d882b13a2074441a867f05de09440bf8c511086308c41882eb0072228c119883f022605f40bf818b016a09a42f988430f9620ec3a383f515f6190c39583d5107e0bac4d1890303d6077c66d89430102078c31582250292195c02f852b10de00dc55e845f0bda23643fb87f3097900e601c86cb1346240c04089d9148e30bc06940398f960fd46678afb0c861cac002855d0c5e01644968085067200e424486610c52052c3638a3910021ffc0b884a50fee1dbc26184c480c705d40d9402380462114421883d0fb606fc2e68375000a05f40bf8211113615743d987a10f6201440da883b012a1d4439d8733120e0fdc2f9800102c60edc22681ef16020da44ff86c680a31cac57d80d680472114002817d02fe084444d802303662cbc42282a9000a21140bf817d113605dc10880230156189c0008be318462e9c5ac89bd0bfe2a4c0e880990a7a26040d98179071619fc1778aa7155e258409e8c5d101209444c88b61108620fc3e5875514b620ec119855d1862298404080eb00be014403187a71a521eb43d587970ec61d4456884b1122a24f44dc89d70c522ebc1db825b167a193c4cd807d0e76269c34f874f01d207ba03ecb5913ca27645ff8a47189203d407d801480c703ac02f8845000a05f40bf8211113605dc01180ab0c4e08cc5308081000220fc30282d905b6210c17387cb036620ec1ea87590aba23640318915157a01f439d8733134e1d3c14d845f0bda10cc2358469085227c40f7862d0efe0da203ec0050aba211444d81771086008c119817d02fe08440d9883b0eb220fc173811f0f96181416d82d90156189c530806301022364075805103d60f5403e80c517820af40838a650b16165450b40fb92a600b2031c081107e0f5424c8ce711ae203451f87f7062e0c540dc89f3020e30cc595858b0bda1ecc03140eb908a00140be817f0422226c01180ab0c4e08cc5308081107e181416c82db023e210c3e5875901d60db4323865f01f503ae422800502fa05fc108889b02ee008c05586270466298404081eb107e181416c82db023e210c17387cb036620ec1ea875917c6308c2ae81370f4e34a43d5879710de1d8c3a88ad109620edc075873d0e76241c13b869f0316211c4778b91147d03ae5d38b59137a17fc0028a9303a205dc04c853d130205e41c5867f05de2a9c5578961027a) (q (ReplayFast.packedGroup 6 0x3174001891701a2205c2ab8bbb1a3a19ec3aa808d15f610040c88b6d046618e40e18a5b02fe01ac42a8b73184605c401680790b561394273886f0bfa18b40a6801111e901e641f81130eaa25842e08a5b137a09b4592894313a61494411402d98a228945d38afb102e00146188771175e096c5e18831132e050c624864f005a1cac60b84110ea6176c3ef810880ef18c4437817b10aa146a034cc3116c61dc4351825106ce26443808555083d017626587cd0b9a23c457d8969169a28dc1ff836b15e21424680405b9846060a02cc83f09961274294852d0396223c1324005902a0012028c649012d013e5a6823110d624a2006c0b30019011641f82eb02ae00f44a14015907a173400a403f907e059c02740358f9a016a018c045012500be0fd8a5c80472db4034401589ae2cb2007caa712c22522002c74b0721000e00180051219000e42280051136001400180150046003c64586390d8a210c26f86390aba05b42c387cb076e347443984930961003e00a800f130500b620088170bf21acc44040138c721a3c3ef856e801f20fc3aa800310ee2d644b089bd0bfe2a9c163883f14b600cc32a853d13020014422877d0cfe2db45d68ca1002a008c31c802f174e24fc12888431862308c628855d006216543b2848f005a2f8c4c88997028631243278b3d04b62ebc199800f0faa0dd43388187075e163c2f189d31176039c0094031802a008c42187cb000618e4611887716b225844de85ff154e0b1c41f8a5b0066195429e8981000a21143be867f16da2eb46508c511a3a21cc46580c1162612c45f188bd174e183c1b0893f029a027412889d3132222ec3ea8078805f210c1dc815b039d00b657d811b054a2cea011c639108a00541948023165e322c11980051086347401f87cb0059008e00a88430c12211400a8023000900b601a824e8047210c2ae8195031a05fc0be85c100e220fc13386390f960aa41198973112a249c16d888d010e277424781ef112e24d41db880d1a2a0c5418b883b12ea06b40008b5719e618a200ac005108a05dc01185951136157400a883d06ea17343e98b01093613f403b807f076e342c41f81210bde163c6828001039624643658031005e241c06b8842802b008c002855d0006211400a8a15108617742f584a70fce18e42ca81710f961fdc3f989110ade12c4282876f09890056001887716da2b445ac89bd0bfe00144228a9303a220d44c38177013214f456e8bad194220fc52d80330fea0ccc5b086a310860944611855d00462a445d38baf04b620c40b8876512c22a9c44d8c31132e0164001887716da2b445ac89bd0bfe00144228a9303a220d44c38177013214f456e8bad194220fc52d80330fea0ccc5b086a310860944611855d00462a445d38baf04b620c43b28c31132e05c444b823302261d544b08aa702fa05fc44d89730a7e0b941548bbb147e2f0c0168be315f600540b88897152216545808139078a0dd4395808501ee02042f7824d03ea098c1d78ad6802b291c02b893d128e253463e864f189200546228c35184e0d545e78bd1162a0974385883b13a220ac0e3402d80062114002883f137a17fc52d80330fea0ccc2ae81770046210c5488ba7175e2f0c43b8b6d15a22d6454981d1106a261c04c853d15ba2eb46508b610d460944611825b10621d944cb81130b2a0bcc4b08aa711362cf43278c49002a00b4622871100a230d202ccc51046e20b406c884d1892193c59e8be315f601645238057127a251c06940598fe61fdc3e586391272076407b876b040a17bc40981f50a862442028c187025d008e42180050aba18e43e580230ff62fa45898447085a0afa011c843000621dc5b68ad116b226f42ff8005108a2a4c0e88835130e05dc04c853d15ba2eb4650889b174e24fc011800310ee2db45688b59137a17fc00288451526074441a898702ee026429e8add175a32844218ba7127e0944611889b0aba0174628805917c6264402880710b9a003c03cc333175e095a028c00310ee2db45688b59137a17fc00288451526074441a898702ee026429e8add175a32844218ba7127e0944611805917c6264402e8c510f9618e444d80c1117a095c1b08baf0d8a0ccc0b78538804720f45228051004618645f18c510fea0ccc031cbaf0231016603c8005108a210c2ae816100b220fc2ea806280f30174628800310ee2db45688b59137a17fc00288451526074441a898702ee026429e8add175a32844218ba7127e2584553889b107627445978179027a20fc52d8539127a1d541998947175e254c12d8079000621dc5b68ad116b226f42ff8005108a2a4c0e88835130e05dc04c853d15ba2eb46508843174e24fc1288c23106220ac4b08aa7113602dc5238837030501e65f1811880bb000c43b8b6d15a22d644de85ff000a211454981d1106a261c0bb80990a7a2b745d68ca110862e9c49f82510f96308c4b08aa702fa05fc44d855d023e008c0078333175e096c418805d046625cc03c80af02222f545dd89070be20a741408bc3111a01c42ea854b034203744e9810e80f301740018845108608cc002889b02fe05f44b98a8315a205dc4de85ff1526026429e8add174e24fc011800f06662ebc12d8be3167a21dc5b68b5903a220d44c38bad194209446118831148e2584553883b13a22cbc4158c2f107e) (ReplayFast.packedGroup 6 0x1f346288855002212343bc83bd1406256c09080348083211411989bd0bfe00144e8883b105600c432a8a5b117612b4442823d107e1d545498c4d01da20cc12f8917022600a45d382ef12c221140168ad1109223541288afb07aa02941fa8749011e314442a8035148e15043e68bef07561734250886f091a1de41de862d07be1e043c28bf9144e11fc2c28bf4806b2eec4228c23137a00144e8883b105600c452d88bb095a31345688849107e2db41668771175e096c5e18831030625340678033954e0c643af8b990116329a016cafb0c9a20ec40b82130466178c2ab8bfd0d66185c42a804a8053001441d83d5014a0fd43a4808f0c9a21143938ac9144a182c35383c30ff6203c119802901660c8405a89a319a614c4379849f0dfa1b2437c87c311d100a657d819d112601040f94021989a28340af40098fca0022002c0051085004642a8574800b21140028011000605840be817f153204b2002c0110fce245c4228003000a00cc5c98639005a00440198b9315a225844de85ff000a024c32a8917108a000c05d8029187e06ec0e48aa70a7a167c56e8a93153614e404d803517c6008413a823318a22eec5b68023100a31fc14a80dd019a308c48289d313ce1db4034402d907a0054021863911e22bec301839d0059010e010823302162154206886e805b1f9c0a98af300b221bc016403582c20042019c0110fce245c42280030aae1d14096823304fe064431e8d1d10aa2d1c0b88384805b17f4314862d079a11fa002c0110fce245c42281c3005a070c00887e7122e211400180bb022600a42e085570bc234743a280d1000a008413a8639028208cc13f8925060e21544028b470b7220441878171053a0a544bf884f0d5a0b84019861d0c3618b44fe835702760d4c0548ab68067231433e869b00be145c0aa810504d500b641e87cd099600542e684a104ca140c2858507005a1f9c0018d1d0e8a0e4c06882750c3618e4119827f193d00b65c98639033a0d4409381230f7608a43b0886f060e2fe448f40299726223a013c01510de20f42e6807109421f340b88c390ef22ef43168a030c3a1e841f64011815e004441f81c3122e211400180510006211448b883f038602bc47e8639002200b44b08917107e070c05788fd108a18e4001819104fe08cc008808d0086044c44780a7134615740be86cb153207840d481df168e2bec13c81ad0c3e0a740148b770066203c40987210e2a1c6433b8261145e07bc5f684490d2a12ec0134033937a17fc41f8a5b00661954422816f110a02bc00881c3122e223c403800303222b4461b859f0a72026c0118113177602341198639014e010c4d186cb035209fc5a3817d153206b413c829d0052250c192898b0176206c48281df00022db463f8aa71526152c33d8053148e00d409a85ef0ec621bc1ba891918a630b2029c8450466245c31c800304fe2d1c014819116da26f402b893d16c61dc43518003108a245c41f8113177619ec6288755011a06440e18a5b1862250c5bb832501e20a4402989bd175e2ec45d380cf0d4e2c444e9405397861d4c4258997046e20b406c884d189200fe611864e805b2bec41e801510de1f3425080610e3200fc2ae807100ce049c029858112320de456a84f309a200b2033c17f0aba20f436589a3000206a43148a3d0c3e0f0433b862d096a122c46c4061907a12843e6801515f621bc41f81c3015e23f4422800313922934452855d00e20184029858112321b8c1bc810709e6220c0164061908a1b2c000816280a304b410181ff0d961efc4478abf107a005431887cd10de00fe41e84a1038602bc47e823310aa1efc2ba848d0ef204ac47b402d8a9e151c49440298c3e20fc08981c311160ae409f8b91060900464228003122e064411980d10b8230c44de89610aae01e42ab8845046620fc06885c1122e000c01f804300220c640bb841901c500464de85ff107e296c01986550a7a2a9c5128ba715f6205c2ab88450006245c0c88639047a19ec0b7838b1066097c1778011148e347c5be8bbf00c21d8402840118006211448b883f01a2205c2ab8113177605bc5578a93008619ec0468a25174e2bec4b0819116da09fc11986390b8226f402b8c5d11aa094400889a3005205f40c486cb153200040f081df03fa06b4228829d04da2ddc03a8067112e2e4461180ef02e201ac0164029908a20fc00180430022268c0b78aaf12c226f4549805718ba245c06888170aae044c5dd867b15f606445b682330c7217040e1882110aa05041808ac30052308c18b806b005a1394273845115fa000430e862705ee03fc081840f0262219201fc83f15f6289440b800304fe211411989170c72170441e80150f9a128426a855310de0bb427a8265055208040948379007e04042c08d1d0a36225c66381e103be233a03ccbe3004204b44028c51040607fc5dd8a931a3a0a7414a8cc7112e05c434c8079198e308c188830f0bfe20fc52d80330caa2ad454d86cb16da034411e81c3011a1d540898b9102822464482884f01aa032c06d82e113ce274c5388943043222ec553838b064a189c6268bb910662d0c62e825f049631fc011816a80f320f400a851b03aa21ba016c845000602ec2008817107e001431c81c309b201e4337802c80d71cbc3e486e8802321140b78aaf12c226f441f8a9300ae))) (q (q (ReplayFast.packedGroup 6 0x79c23683f50bd21d0400481e515f623c402e886f009e203c4f887c480232eec01a400f937a17fc002883b105627440188655001e2914011823d001a14ec5688add1066005457d886f094217344b087cd14b620fc3a383f507aa000c00088450472245c1158c3103f209fc1198059008e2a4c37f8bbb00422e9c424809b002205dc0bf817d0d962a9c55f85f300322ce409e8379127a335c27980430bde13445da86530bfa00cc4ad8051180e096c5e1801f10761d945ff86c70696118a00fc0251096265c020882d01b2012c01f40118dfe12842e68233008e005457d886f107614ec3e6874707ea0f54183885500220c4418783ab177a30e45948779078a015c359808107d6280c15782530dda1bd409585f30e1a0964400887d01f2213c00f8460804b20ec3a383f50ea6023c086401f8d5a289a007c005107620fc0068001122e0fd42e68afb0006211411c82330266331c44b88430f9a12846678541167621bc2ac855e801b001441d83d5000600044228239122e20f40078c3d03f208cc3a78293052e316400683f7016a17cc5848b93198e1b2c4d1883f15860bac5c88103007600f40a8400f801e210c48b884515f6001441d83d503ce11b41fa85e90e8200240f2891304661d1c4788ab7185221bc00f8afd0d8e28e450a84a7093e215418388e30b7a203c4f884c50eea14dc1f587ff0dd9003e4228233000a20ec3a383f5137a17fc41589d1006219545238023000620f405d83d5000208e448b822b047a30c441f8a5b05d61d540898133036e011466386cb001e2a4c44b896101da12544218c231066026c0268ad10056010c5dd8053154e01640168051004a26241488831132e010441680d90096193c3a98bc3180e00a45d34059838a0c5c14b82e880a7341c1578172809b2bec41d85e30bf2155c4338d1d05aa0a943b0865302e224a2023c3bd00e2157400840279322265c0294025907e0bac002883b07ea310462187650f121b1c2308463039617b42ef805f19b621e45ff8159068e1cbc337400f907e20ec5e2832505e6336c00781cb08e21182007cb15021a089c0234001800a2cbc4228233001e0ca4001827f04020aa4002883b107e19ec41e80251086150448e85cd0dfe0f5402b855d02fa0004007884504660aa4002883b00060804194883f0cf620f4421827f004a150448e83d500ae157457d864d004e24d423f804c8003215c1fb85f3011e00044d281e10c3e01641db8b0117de0c4c49a825480b30014026883a80af20f42e688430022215456183bd076e21bc5948bbd07d610fc376400f800a2cbc00740558522014e0208b3d105a193c02580d8806f2f0c1918b3d0c9e02f4020882d01b2012c00d8a05006e19d2027c913009e20ea028c495059a2d8c3f7401b9896006a025cc490035010e5b186888083314411b403999420b4201ac69d05a100ce17782d0805b32844c5402381c2221200fcc29007100762f08b668013204c004400f800a274441d882b137a296c45d883f108a000c0168961065a003c54980211092317456887730b8203441f981db0bc6155c4698aa707120c640bb823318b21d7c529808b1532210c158889700ee05c460f882f1872291a007c02d18a2003c4de85ff000a274441d882b0062195452d88bb095a22144b08a9300422b1411e803500461d34422802d065a2f8c6288c310006034404e83f303b6178c2ab88d3071208cc62c81ff0406331c44b8843184629fc0b8882f12a22eec1b388d5174e031c072400f9086000c422823315a226f42ff800513a220ec41580310caa296c45d84ad110a25845498021158a08f401a80230e9a0cb45f1883f16da30c40208bbb001e15740bf817d02ee2a645538c59040e0fdc05a85f3127a023c4d181e103ba1dc430f801d174e1c0439c8801003e03ca00ec9bd0bfe00144e8883b105600c432a823d117612b444280350046018a007cbbb137a17fc00289d1107620ac018865514b622ec256888512c22a4c0108ac5047a00d4011804104a22114568874d065a20fc5b68c310006308c4c8825700662e9c38086ff06ce20f4523802b1882310c3b2801d02261dc41678789176208b4363800f10d201cc5cc4033908a08cc1968ad1137a00144e8883b1056296c45d883f16da2ebc3b88089127a00cc3b940218062296c45d84ad004220fa020cb6d137a17fc4e8883b105600c432a8a5b117612b44428ad115ba31fc46a8435174e1dc437f802a806b20cc12f402d9086001441d83f50e92023c016855d014a2bec025800510760fd43a4808f005a15744228c51113605dc5538b6d137a17fc4e8882b0062195452d88bb095a22144038aaf12c22a4c41f820718ba08f4419825f0046029401a8ba711aa0104568893d0ee22ebc57d8755177601440678043148d01465e1825b04a2253463e884b00b5012e41e8043800a20ec2a0886f094217343e6864d07ea173c59d8af90abe134423787f30f8e019200fc83b0f0629fc50f801f00e2177c2e9870480832bec41d83d5014a19343a483f5102e17042f1805517fa02843a0886d0e5e2e0201ac6a70ff62a4442d84b7003e1842016c845046626f42ff800513a220ec41580310caa2a4c4228917005a2b440a38a5b117612b44428add04be010441e86ff174e0bbc4b08a4502be212446a825115f6005443784a10b9a) (ReplayFast.packedGroup 5 0xfe400c87e70b36165c504858f10021ffc28680130ade1a340084003908a08cc4228007107e1f9c4688027014618e40128845000e20fc3f38283168e008400180050aba05f40bf8a1519ca166c2cb8a09079a20043ff89350dd61b7c0e98687108610ec346868f18260d7c63683b4800b2b440128aa712c2001c52c8a930cd628ec56e800b1066097c42280271352028c41f887717761f9c5b6801b035e185454b81a319260c0c0f680150622308c5ac8c3104462b4452c8a930cd628ec56e89fb17c609f406e81bb13a62414002400380422b440128aa712c2001c52c8a930cd628ec56e800b1066097c0518639107e21dc0138be3177621145b6801b039617a400e87eb13a60e640078b5918fe20644c48039108621dc0018007107e23c43e58009180e2e9c3608c9510b100865688025154e25840038a59152619ac51d8add001620cc12f802713f621144d4887717c62eec0518639107e1f9c5b6801b035e00845688025154e25840038a59152619ac51d8add001620cc12f80a30c7220fc43b802717c62eec4228b6d0036072c2f4801d0fd6274c2ae8399001e2d6463f8819131200e44218877000600246038ba70c261fec660873702e20efc466402180de15745db8615152e068c1818021039200541888c2304fa03740dd8b5913a624146188005801e0012004c007107e30c459e884b0d8a2f0c004831f184600da004c9511642308c19a8675017a002200aca9900920a1400a8b2e804f001c41f8161108500964228007107e006c051817703d232bc2668a9710ba20fc011c7e70632324a010c83f10760e343a689b50796237c378401f907e20ec2f380be8037210c003883d107e132c0df40198aba16c460d401580da0aac06480c280232e54038400d87f20032007c6d715a221245498a10801b28540cf40038522096c38080028013010400d83ac800b2eb440c8989007200144c88ba7132e1c0402a4005980e004412d802680072e9c6034001800a20ec42280030002245c00482a9001a00bc41e8239013e30f411980b50e9e0f543658843123a005402b400d9086000c0008845001a001448b8009055200bc41d83f508960e1c41e85e915f61734478886f15a6013a006c843000600040048917108a0aa441f800d03f605f411c817f112a17cc10f88ae801b001441d80090006245c0008845055220fc147874707aa20f448e80150466015a004c91700060004002883b108a08e40068019001a001400780091085003e0078842803330f40fc82330e9e31641fb80b50be62e4c663883f112e210c175810317de1f341de83b70a82023c110886f04360af2004c83b07aa)) (q (ReplayFast.packedGroup 3 0xc0518027139d000e4228233000e20fc00184df108a1f9c00d81af000a168c645883b00160702002c0050011002e0c9811f09be008a004c639000e20fc00184df108a1f9c00d81af050626a45a38009001607042ab859b0b2e0f340de88d11086334c49a817d02fe25cc492890f0b72169c3b081ef076a2c6421c896a801720fc26f87e71076007c0a28bcd00f6101c3da8403074a0e82004c283168e2114003883f0006137c3f3801b023e064c00485570b3606f44018c928013137c3f38843121e0c6432c40058006001c3a2883e80072114119884305062d1c003883f003606bc012800309c6028c422800d0c72) (ReplayFast.packedGroup 0 0x60008917108a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 11, ReplayFast.get4 done.1 0] = [0x802000002000002000000000000010001000000000000000000000, 0x408400080a00000a000002000000000000090086000000810000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x802000002000002000000000000010001000000000000000000000, 0x408400080a00000a000002000000000000090086000000810000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 11
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x802000002000002000000000000010001000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x802000002000002000000000000010001000000000000000000000 (by simp)
  refine peel_all [84, 100, 157, 181, 205, 215] 0x802000002000002000000000000010001000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400080a00000a000002000000000000090086000000810000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x408400080a00000a000002000000000000090086000000810000000000000 (by simp)
  refine peel_all [52, 59, 85, 86, 91, 100, 103, 157, 181, 183, 205, 207, 215, 230, 235, 242] 0x408400080a00000a000002000000000000090086000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
