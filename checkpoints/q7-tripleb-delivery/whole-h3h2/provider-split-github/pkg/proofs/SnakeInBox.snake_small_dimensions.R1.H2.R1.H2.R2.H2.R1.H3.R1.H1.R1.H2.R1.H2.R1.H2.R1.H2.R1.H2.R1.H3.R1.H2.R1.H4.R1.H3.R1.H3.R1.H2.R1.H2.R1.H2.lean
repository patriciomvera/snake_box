import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239471865)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744a88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a473869)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xca58d240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233464851)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219422825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be36c6b8d3)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x118a2f)) (.fork (leaf 0xe61ac31843) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c578a7)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb6565234)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c437869) (leaf 0x132834))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3a472865)) (.fork (leaf 0x19623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xda1a432825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394668c5)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b435865) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121812)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xd619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e234466851)) (.fork (leaf 0xf61b43584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4561234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19422825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10617b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122894)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xd219431825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5602c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb8569236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x20238440861)) (.fork (leaf 0x1622b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63cc69873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x124898)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45288d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da334658c5)) (.fork (leaf 0xf21a433865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x73066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x128820))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c54869)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcb58f240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234466851)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb355f2bc)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xba15426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc558a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f63cc6d8d3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1942682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcf597242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1a432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622bc568ab)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c72869)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11b806)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb5563234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43685d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x120890)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e638c69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1181f7)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227448821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd259d338)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d234464889)) (.fork (leaf 0xee19c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc32855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239462865)) (.fork (leaf 0x1962ac45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbdd742e6)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239454869)) (.fork (leaf 0x1a625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f80e)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f478881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb4d62234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc5388f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1b432845) (leaf 0x129822))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43d83d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd0d9a244)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744d895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc5a8b3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469853)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5a034)) (.fork (leaf 0x1be27c4781f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd219c32863)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc59873)) (.fork (leaf 0x117197) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c6288d)) (.fork (leaf 0xd219c32849) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613d) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0xde1b43582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4581300)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1181df)) (.fork (leaf 0x2022043e841) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11a804)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce19431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x122814)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e42c839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2ec568ab)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x124818)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105133) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11d88a)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69853)) (.fork (leaf 0xe21b43282d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x106a0b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2dc578a7)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4d88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f42e83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xca18c22825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe21b435865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10962348ae708d508de68e82371a3d108e3fe83e884db09b453f426984d229fa20ac8cd0efe18742e6440f88f62bb423e440d8ef628dc3d743ff91960832196c32d15010fce114853884e729fc14d827287e309cc53f43cf84520f3c29c43e99292188c32842f985fe0be4103408188ca11b40408487041d0e56182839487cb28e43d743e384321dcc35886ac87c3286450143d984e62b7413641e1876a0ec410741dd83c22a3c0fb81dd0e6d07860f081fd0e6d0f4e5278a1313a629821e8ca0f14560e721deca19143a0dfa1ceca0916aa28121cbc97b12fa08321cac301040d0e3e365897d0d590e3639f8b310e710e2e094812b041d0e261b48367040d06be54188db035e237a1bdc35b06ae081a1bcc3330672083a1bbcf1b1e550a9e1538d8086e30a9c6bf436f854e35f21b6c2a71af508be1178c9286d708bc6484363845e323a1afc22f19190d761178c8a846708cc64243598466320a19fc23319010cf61198c7e863b08cc63e424d849a319a186c24d18c90bd61268c6285e7093463042f1849a317a177c00b18ad0bb61408c0085d30a045ff42d985022ff216bc28117f50b360738bde84bf097c5e742c984be2f32131c26317810a1e1318bbe846b2ec4143823517450b161438b9e858328642ef87a0857f29dc05382bd880e046a15cc62f14b21fca15bc365040d0ad6362873c85672a0426f82e706490ac634a8697152101ce0398206855f08542eb88b90b990ab608f8a768557364c6ca82a985d22a02153cd75000235da142c7bd0f7e1f043e182111146229c548402394ee046c011812084cb0d3c1d882d90751095e5eb8bd904a7178453d424d98b6086462e423398f231ec368423198d22b1c635422f990e087c64440e18c4a038453f4113988e31145608c1a821f30bc0878c308017002c6208c2f186208b40058251050231040898bf11802304c005828101ce31040898c43184e30a460d8c0f17fe0a9c5f7422d980a2af46034113986230bc5f38ab117d1002e15481130502300c1288bf504ca2f9412f8bd5046208bc119824d04a608b40058f291e4e2d92005c00b16e508b61168b8084a7094c5c5424d849a2e62119c233175108be1178bb88463095c5e3411385020944073825f04c6305c60c8c05180e30045f88bf317ce2fa45f08bcf1782044c11a823117422e8c5ce8b9101d22e3a089cbb117562eb4089828485530a0412880e7185630b460d8299182630045f982a797be2f5c5558bd88533306c6028ab9180d0a1e1438b8d04262e3a143c23117210a163368a7685032fdc10d8bf884a3039c1328be281cf0a041428251046a08c45d98bb5175a2e845d18b9d1722039c5c7428584c62f0a140c25f17a10996132826304ae2f12132c25f17a5098e5dd80031779097e5e482151795095e1178251176d08be119822f174d08ce1268233172d0936129824d1711094e12982571e4e3c945b1425780162dc2129c22d16fd09461178235174908be119822f172908ce1268233170d093612682511e4a3c8c5b0425180162dba126c22d16f908d61178231172508be119822f170908ce11982351e463c845af423580162db2119c22d16f508c61178b83046208cc78f8f1d16b508ce0058b68846308b45bb422f845e08c47908f1f16b908c60058b6a845f2de4116ca7316e9002e5378b6680130024584800a84570024583800a84530024582800a844f0024581800a8443002457c800a800f0024571800a800b00145508006843f001454f80068437001454e80068007001454d80068003000454c80028433000454b8002842b000454a8002842700045498002842329d45388a8c841f29cc5378a8a841b29c453a8a88840f29bc5398a8683d7299400541d794be002a0e9ca4b001507464ee800a839f25ac00541cb92d2002a0ddc875000d06de4398006836b21bc00341af90da001a0cfc86b000d063643480068317219c003418990ca001a0c3c863000d061641c8002830720d400541818dc2001a0bfc6df000d05f636d800682f71b5c00341718daa001a0acc6ab0005055e307800682ab181c00341538c0a001a0a8c601000d053e2ff8006829b171c001414b8b82001a098c5bf000d045e2de8006821316e400341058b6a001a07fc5b3000d03d62d8800681e3162c00140eb8b12000a074c5850005039e2c1800281a3001c2c080048187001c2bf8004817f001c2be8004817b001c2bc80048177001c2bb80048173000c2ba8000816f000c2b88000816b000c2b780008167000c2b680008163000c2b58000815f157c00440ad85ea0012055c2f30009024e178800481230aac0044085831a0012041c18b000902060c3800480ff0614002407d8306001203dc181000901e60bf800480ef05f4002407382ae0002038c151000101be0a6800080db052c000406b817a0012034c0b90009019e05a800480cb02cc0024063815e0012027c0ad0009011604280008077020c000403980fe000201ac07d000100c603c8000805f01cc002402d80e20012015c06f000900a60368004804f01ac002402580ce0012011c063000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1ab61d58aaf07491aae3298b150cb11aa64978b27126d063e10f848902de076c0b1818e89df25f427740c18436030223ac47515091a9e3cd8a7a8d4b1e6453d437f86fe2a0a34bc00110951a564d18a848d0f26ac5424685934a2a12341c00510ed1a064d08a848cff26a454245618456158233ec7ed14fd19e63f48a7e8c23086c30842c380020b0a2fcc0a914ea17e2339c8df1505171600185c48cdf08844b7466d8432056a1bec37d15050e061c08a8287070e0c5414387870e2a0a208c22108210e161c28a828ccf087c3714661842a021a32fc21300650bde00282f688ff11fc542447d88fa2a1223dc47b150913ce11384f280eb000c03a465d84321ab215dc00705750c9e1938a80865f0cbc5404645864a2a02321c7ef14fd18f63cb8a7a823b047453b411b823629da137c26f14fd09c61388a7e87b30f6453f463b8d0629da2e6c2150b9918e63438a768c0719f453b45658d0229da21ec7eb14fd0bd63f38a7e85b300242b242638f7e10f2065c2f50196313c0898c45188e31443498a77186230d460f8263180a0384603422d980a18cc60340cb8c060b646188c2f045a0b6461786030196098c6108c0905ae16e412b82c9050e173c1628b9b154a2e72116cc1b183e08b413140cb980a032c6034625852a09d230aca7f0fd22ce43f6461386120c3c10340d981ba0364103460f925a2d34499460d99921d24665460b883e081a304c0090a8e1592090c12114ed0ad63a082b482e30e340b887450421181e482890d1521173e2e78bae85b30b6461c446988d23bba302c4691dd9180e16c8c3a84af095c5ed45b98b722faa19dcde50676379a300cd1d0f8a347a2ffc9490ab224bc43d820c8bfb0214185892e8bef1d5c0fd82110beb001410745e99ab60a846ac45e19a56347468f8ade8b1b207c3f344e989d22a02195c2e708fd0bbe5098a0f15210ba62f983e48543208c53f82a1105a29da166ca7f04f614ba14cc20b0412081a140c5f30cf909463678734849b0cac540423384261632118ca7b0f3e2cb43cd422f8d8e1efc3d94125917222d4106410f94ee0ab45578124821b0ecc1d78a8e81cf37941a58de6801708c42f0822f0466097c63b824d05d20b3400580e704a20a0462b8c4518b2301414c810d180e311c31c8bd8821b2f7c5f9810f180e30146238c4517ce2fa4086865d14ed043e6008bef17fe3054613810f18790b361668c0f05de044c61142e985de044c1748c27187e002c62c45e183463282118ccb5196617841188ca48bc3097c639835906d60c360d18c9e84bf0c342f082d9187e097c1748c288bc3315416c8c39185e30c46298c471586311216cc25f184a308c14c8263846a302a12fc235059a304211ac2d90bc217a412f82630b9e08d22f4c25717b917862dc8bec8b9f173c53b8bad0b5e2eaa2e7cbab00c22eb22e5cd67000e35a22e4cda1000a368a2e3cdaf010a36c22e1ce610812398a2e0cec109923b0a2dfcf0b04563c32176cf1300123c52174c2cd182a0bb42dc825117e10b3617485bf04ae0b322dfc5b917dd068e64a81a3192d16f620980808b771b3c40d87b68887110c1ff8a008b732f9c0548be88b6f311462386a30d3a08422dac6cf103610322d9c949140224bc43d84428b6321ec4a48597112116965048a0b1196110a2c8c21b041d162e4a485a110f222422c4ca170ece28222c3c2e106120b0a2c2c79d14f5126675384991d51160e30a85950b1905c639a81710e71160604f820e856f0d8415b457f833a13340e0457d80b60c922bdc68d0421121e2438489041d15e606680cf040d15de2198431040d15d645088ab04210c465418859128222dc50a8572810b0c44540407b950a01ec042847a84d709ac13a8ae10fe515ce46d8a828a0b142c20d85048ae33a9c4da8ea88adf242c48882108adb058c212456b862212da2b4c4b915e212ca235c48902c611aa2b3ca7f0536064c1ec4479950a0b7c243847f159611e2030c0611501158e21084b2848334741208d1e8abf1a943538a908abb01e410743ff919a0ffa2adc879041915664658879125d155e30e88cd125d11a67748eeb08d2286c541454f950a137c25b44f1929213c22a6c9b7137a2a42194c329150113ae4b084ea8a7b333c67245398d1e1a442724123824629da29bc4270a6b137c258453393b6146a298c8250bda1dfc22b4445945a111220ac5cf082914be1358a7e8a3b127c54744eb905e13aa281c89d0a05146e2588afd0969145676a82271dad144e56d826a8a1338cc1db8e348a0f3a9c75489c3138a0842281c69112dd13fe0928a7689fb209441482ac815302a42fa8a7689f3382470e44f79cda088473744f59dea13d208fca770536047a114c2291dfd13d61148efc89e315442aa8619118624ca246c48d150510262048a8089df1b9436583e289d7295453344e5946228ac54844ab934e2a12253c68316221a12249ca8513462d644d34491844e2a3a247c6130b99114651e8450891b0e0c573838488ef3a9c2458ea888d33ba42888eea84533be41148efa88c31b3c4d0445f904a115a226c44d14ed117626f8a8488b71e0c3c0820c88b30e5c5004457946e114636787ae889b19f458f867e888b28cc54844438efe1df410644418c3a194221ec7b916861ec221dc735166a1cda217c651163e193a216c80714f5)) (q (ReplayFast.packedGroup 6 0x1b1a425c341041d212625f8a8e901729fc149880a908f1d0410848459d5e3ac423b8e951d351226542816f0912103a3e6cd1d0f9a347a268c4d10d490fce28683f28d4b143c2b042879c2a389c71c423594f61a9459586a6822708d40898286908737146ec42c18d6e201c16048419506023c1da848c83c733240f18cca878b38cc1e28e34907f083c392873d8086071a0bfc6c50cfe05fc39e483d9d123a6a41dca77014e046a082c2510d9e041241cccc90eae332a41bccf319f515be14d826c82af38cc2b78e3482ab055c0aa867284c71b0c131483583fe08041034833851a09b2418ca7f04f6064c136482f99921d3c665482d9b060b546c248039b06216c6c24485890a200a082c1050e7920663de88188d8f1efc36348298cba0832411ca770536046a40cc7c31521204e7158e3c81130224330481186161f4a405c1ab04d1202626f84ba8acf159c53f480389062a3a2b3c27b0acd20063e082108fff0a7454747fd852a29da3fdc6e50dd208323faccfb1a211f6e27087da8fe31f043da47ef8b3a224c08b814b1626195a3f6c5d30b991fae53f8269159e09ba3f4c2f7041d164e2c9823283031b0c3df87b682f706040bd87b68acb18e458d85648fcf167434686568fcb06743f1c4c70ad11f865418859144e15ca3efc9510b42177c40386508fb706ac25847d38356139c25847d18d9e17cc51e87ae8f9f1ff43ce47cb94ee037c14a811a8a2328a42888a82822f052c08b86528f931a2c2ec86548f8f08343c382328f57147c2958a008d8f1b1c3db42eb85d623c41d0479f8fee1e7637387f28e87142c3a141c783822b140e3479b95060b441d883868f3306c40d982b68f2f1bdc0ce82f48f2b179c34586888f13165c11947878dea1bcc10647858dee12ca3c1c199040d16662cc82328ee3106420b82068ebf05d4336475d8d761a923adc97312ea08323aac8530d2d1d4654185dd0d4e055c339474d8bce1f043a5c7b916661ed2296c5110a16281a0f4c5210a5a28020f2c1e503d207823a4ca1714051d0e2888a028c171074305473f950a28da163c2c705851ce60b181c48e5f0b2c161472782e619b2392c1db03be083a391c0df07fa0f52390c4c50ac506b601f81ad0cbd1c7e31385cc8e3b25dc4bc820c8e3338f471f85091c4e382c70a43d3950a121428b847e8457251c115880907a51c5e26282fd096d1c56542852902ee11d2389cdc11ba90cf66e08dda85930b2419e462b9a4634e22fdcd231a7d17de1ae8d0c8bdf33dc68645e999ee344a18ec31d19c9068e0d18cc08b8f32a466045c1834632ea2dfcca91975140e1ae85c71a1d0d761ae85c119f10d7618e85bf19cd0c7617c835d19a10be60d1831d1979068e17881a3195500ce007800d0426016c17c80328443253411085028bcb10244b24087842a03340468201010d16e63a781f30bed145653f86f5103e18ac3f3448f9192174c10a87750bde123a20ac2150bca1052234c8310bf508d611a85e8850f08d461a82870b723132178c23505e2145461b437186e211a22e5c3710b95170e2e185ca8e233a8c75a470f9d4a3aca386cea31d651c2e7418e928e133a0c74847079ca20db2382ce2f1c851c0e7188e408dff38bc72046f19c12387a377cde11bed1bb66f18df88dd70aac6e642a79a8a0a9a371cd47054d1b8668d8d2e8dbf346469746dd9a3634c236dcced1a05002e0058cdc8c0b002c66d45e9986a0bc211ac5e9046a30322f4cc0918410bb678182ec86d73c0417643599e063c1a186cf011e0d032e0658cc4858b032c661400b8196002c663425f858a32b2065c5e9061a0dac1ac80cb04be31d22f4c2c51961173e1628cae85db3c1417642299dee08a2234cee708d1172e77284688b933b8430243719d7e0dc22e1cebd06e10dbe75d836e86db397c1b643639cba0d8a27bce5b09ee170c73344f789ee39ca155cd9105550d7e6c7835e867f363419f433d9b120cf2153cd57054d0bce6aa82f285af354c16b42c99a9e0b222e3ccf50b83338c2dfcccd06bb32e418ec1a3194d0bc66258286834716e40d1835d063a31b462482f08347068c64c45b9986614566048c1c84af2e7412b43779736095a176c37705da16fc78842ed85da3c621bbc3770a2a16fc787451585da3c5a1b8c3711da6170476443718a2a3b721b7c36f1da21704763436f8a2a3b6a1b6c36d0b8639aa1b6c4f71ced0d8e1b185c31cd10d8e27b8e7485570d8c1b682ab1b3d0db62e48dac86c7171c6dd435f86be0d8c1558d9c86c717246d5435f8b8e36e219fc33f06be0aac6cd435f8b9236a219fc5c71b6d0cf619e833f0556366219fc5c91b4d0cf62e38db4854f0a9c19e85e91ac90cf62e58d7285e70dc417985e91ac50bce2e58d7085af0dbc16b85e91ac10b5e2e58d6e85930db416485e91abd0b262e58d6c858b0b141b180cb18e20cfa162c1a319390a1e143835f067a0bcc63742878346326a12bc2d70b72095c1648287058a173a36ccecb09d23b3235ac9790d6a1dcc32e407394b2296c53f84b5097606cc03946d794fe067416645878002161a0adc219083205840ad45838426160a36ac215014a021a2b6c4890ad91b4e10a808d06a6021a275c219034a05d40ad4009801213aa360ca1712ee280a1c7c219071d1afe623869318891ae61d38aed07511abe031806b0749) (q (ReplayFast.packedGroup 6 0x1b521f5c3eb09a117463b685e30ba21c7a2e3c3770b8d26f64a28619126526de2aa8a06936b29dc04d812093670a8414a87b0936328d4505412394ee048c55d811c935f296447649ad9432281a4d5ca39140d269e214842b040d268e3b78a029343206c4cec7870fe52666358863c8f9f188c40d877b0f9d265e26284b286c739341b1499580ba197a4c9c0e5040d263e0c68210931b016c09149078ece241a4c5c40107a9262607186609303035c06d82068b9f173c292497585ce2a124b9c57115090d161a28349151d25be17c831d0a7a078c65b496d928a24ca27fca7702422a9c27f44f79c72100e2018e4909ed25ae4a085fc92d304dc3498a76823f29dc02f811e92cb19545858656908f1d1442347778ef21ddc1064963988e311409b88d114ed256e21e8b410cf1254e23b850715090d266f283491bcd0d166f38de5068a2a021a4c349150122064408de6929f23b42adc87b0ab5253653f82f51642190a4a3c7b5165e1eca288c51114f5250e53b82950241231630e85d30eca231249fc1970336081a0a4c485028a0524243493b9a0e18046888d2688fb2a14270847b15da11f249ccde51bce039c18c8341041e078404c86b89253184c18c80390d711d7649b8b231259090650c875c846f090411b8a8e918b23142f885cc924b06cc0068305007e244a490c62f0651212626188488bc334b42f08d071a21246e2ac820c8a0b0d442908504923309c455b8268840b080c1028a008653230c4af860e849b2a041268ae90651129e2538a768e5f0b841a7872e922f201c488491581b6197a457c8b7115d244e10385790cbd08ce3748595046524464a485a10ca5243e45b8945125d160e3748582921b035c486451d9d4e3aa424c851c8fab34743ea8d1e83f309ec0e041f583ea07e4547490d8146198247ac48b09422a1410789c311e9242e16a8e8c92130b9c356445b8ab224bc43d845a87072b941c1463789ce1c5a23aca8509c211d223eca8509c211f231ac6370c6a08323afca8305a224020d3c1a70ebd241e51c8a0c920b0bf454043a5874e2ba41d2455d838a009c2ae490385b6083a480ca83070e2aa41c048ff85a2083a47ec94b125d23ee15482e70d0f2a143438b310d0923e62668049037d23de50c863c8b6b02a405385b491eb000c10848f1932a2632476c623129224ba475c7f914f51d5643c875491cb07d40fc810c91c7252c4a0837e90c308341cb886110f21a5a39fc1750e7d238615087b68847168421148df82ca070a0b5c16b033219b2031c2ad00c6046a46eca37140107ee53b8129013a04820a6c34d01a60fe40a641f39992332c0f981fb041d226e20380a7074115ee345857a877b0b4c1de486d837e01fc0e045a5946e1692172c12d025e2a3a163c34f05ca0b1a056c0ad041d1e7e40f879e90b70294369482d8aaa152c501470b833606fa22cca3708b11c26541837d15ea0dfa383c21f04211bae5418a1910d91b6e53f862314b218522e7c89b0e0d13de44d84f686ef0ddc2e742c990060b2219fc803067d0d7e401835e858b200c375425f86ee0b1212bc37704bd068e12b83770345032e1bb80ca8bef0ddc12b85f68a070ddc12b85028b83095c1bb85c0863b0ddc12b831c85f30ddc12b82f885e30ddc12b82f082270ddc12b811286bb0ddc12b835d1a251b6600586da8b871b642e143718db20dc22e5c6d90b950dbe36c836e8a8b20b43854525905a1c221b1c89b06c50db644d8e5306d9100e4168e7e85ab20b474042a590b60b5454141a98a4a137420182a50a8a0b62013c1bf004e07120d2c1a50352081a2c6c58d14fd236e541820d117a21442b941b1836206cc10347d7896e2b5425d47d58fae1f5410848d98812257c54082e7074108c63e0823091af29dc2038121055a028c02d8206917f09ec0ce81be917b22f445f820c81270f04049820e8ebb25143ae43c187720f0454748d58ef628e450048d3946e1b3c3db48d1988e1a4c6224287950638342848286919f15442aa893291930a4c13848c7928a188449748c1899a06742598aff096922d653f827b033a0fc219ac335066e2a3a459c87b115f250449748ab86763764453cdbd1b89228e6f78df1067636f438947b18f622cec3d747698ed229ea302c7c10bce1eca005c3770c0a002c65b81e280170b14005482d9cf2108473d437798d231ac0b2425784ae168c1bb4803900620b4541489b9cae255472a46298c5217b42e6483194fe031c14d8830911f0674446c4df097918b631685ad0b31222e3068ca491132a14173888789be11d2442c19b0c75014602880370cbd220e1f383ef151d1ce60ed873890ff252c1ef86a88acf29fc06385668f3721043cd820e90fb02a42f983a490bb0b7c1d886ac909b213442e8696831b063433f414d87be0f52074c14d01d2083206ac0d501a624ba43bc6290c5a083243ac05b0c7700f432f46038c7603fc3014873947214ac1d547e78d1a16743f388719626194a3f8c5e70fe121be3478691152121b6541885b0ebb177c2b945858b0a2c4c3ae486b900e1684217475d94f61efc3ae458594f61efc35d858485c70b2c171419f9126067c44848698b46197c0cd417d8c7a05f435342e385c60b0a433c487081d022604c8088831b0634340486594fe09ec0ce826c90c7067426384b290b30a6c53b484f946e) (ReplayFast.packedGroup 6 0x371c6ec88a28e9f1d3c3ab82109527286453d4a8d835e05541084a8b813e0e8a4b2c9650cae168c0df42718ee61dd446d404d84e229fa01bc037009909c613b828904e12a260b088be950f0c8c1d14a6581fe193a4e0c9bb13822a424e5c6210b2e19424cdc9c3042120ce53f8277051609b23d3ca7f04ee20ca2e4c7a90f4e1a0227ac5c909e925be30c895f1269038653280e112dd1bc64e586f089f3272c27c41a381c2068a2fbc0e114ca17da281c0e114ca140a2e0c0e10b810c760708a650639044e07081128a7b299429e435d94ca03841ae46d994ca1b62005ca65001633b46824229933608a227ac99b09e929f64e58e0494f329946754a7594ca33a2539c9cb1c0d20064a885a30ca11f864a887e0809b013432f466d8d46193a020c7bf100100ce02080328137026c08e428f82c219b2099c28f026626d2538c1690cd929be1a889dc94db078454145fb8bf60b5a534c04914d1268e50b89a294d710244af83a294d3058426a81be870b0d5445b8384935b281c5ab89dc880b101416c499f916e26b24cdc99b150a3bc451f8ef293373bc42958ef28bc3345c2f045758aea2a0426f830b05ce0fe419741e7933e266c1ce41e583ca079c0864a678f0e207c3f947438a1614443a18b59140d196632a8b0d0cb11c9e0b08726915b2a0c45689450ce5299666f876919c1278621089e0914337944508de694c704f408e4a618056083a52fc90b1d3d2016437880512211e0e0d087828c571d9c53d42c98c560b22043c0a506a6021a1f5c27d07d5295e53f829513021faa529c621129221ec4984a518c1606c4259468787522acc1d541b7831206dc3434a4d88da182c04583809497256433741bb94fe0a5406f87ea8317062c0dd86868fa7132425a42f9810a1f4c54042f181c229dc61788d105f108b617880e1980a301c11680e114ed29260c381b50d0d291e47a8ddc85e30bc408988d1186129162cb887b1292225a521c41b0a961f92316c87b0c59290643a83f9142128ce0ce84cd09691f6640787d9102112ae2558b4b0cfd1f4641287d08e1700f43854081841e0b4404047898c421e2247fc8ff03c228cc107489b85ce14a444d4a3b876a027435c461594fe1fe430a4a33890e0bda518c0a710b928be16b8d271a7928a61a7820690bb21741d045738ada15ca42ecaf50745100e5148a00850f0a1c201457383c221741d3809d041d119613b81c684830904541438782c211921bfc37f00d20e1a2a2ca830bbe15ca0bbc17702b50b5e2a282d68593151416442f38a8a0bca371c5450dc50a9e2a282a6945b008c0f04a2b94721d9c5004573950628642b94a29967e282a513ca83041e078416783848ee3081c0b08771090e1092512c2530b9a1dd453d407780f201dc0e2499994f6177c4cc4a2394fe0a4c1344a21904a1b3c2f387b0917729dc05389428d6b1b2435a435586aa22ec5414a1f8826287626384b6806b00d401d83a094370eac03283a08a3f147c2958a0894230f6c1a683d493ff0ffc10c872e93fb24c45aa893493f728644588a0493f30c2c4fbc4e70a350f8645b83e0904729dc02f882293eb29644618a0093e7012445f49ef8c2e1fe43f948379a561784300883693db29dc02f810e93d709b428988e082af0f140ab8003090d27a62d6861e93cf13340ce84b293cb209436787ba910b3a9c75489c51109039e6f28de701ce212a213c42715a214da4f1ca590ede1e7a414ca851052137c03e847e93c31e142b4463d901e18f20f6c5ad03d9221e266819d0ad120a64438a848d6702cc05b86e50d661b24414492194b224823a0c7730eea083235bcde50aea379a333c6b70f7e1d0433344ed950213b402f86448ffb1ff43f549dd935228024edc5110a1628224eac6a10b3a193a34cc6990d3e141a2a2cd4b101e3522065c5450196274c65f40cb8196335a4e9ccc919962b6465b49cb9bfa37ec1aa88bb1505221675388851d51187e30f878890531c744144785833a1e1453f49bd903620944de8a7e939313a426f867e91fb0f7c47e480990f6164a213c4271011271e0d08584937b037c53b499994f62864403877313311a5e65285c719a633540f18cb70b7d034e53f80d304f6144e53f851304d9049642881250d2d16be51b87670d8e20043db40618b5e018453b49a986aa22dc54141ed904a09420f3c1e703da0782496c8c312be24b24d2c40912be078435c481194fe14bc55d82708dc3154440846dd8dc21b7468e8d1f1a2a2b7c683499386aa0d3430741538ca6054c32848a98022005415b82e107f20e82401ca031686282a292ca77185e08b4089436d9bca22a46f3426b84d619e216ac36d05a90cfe1b6852485af0b5c19f425f84be335a2a2c0cb19b10b5616a854486bf0b5474742ab86be200c1558dce92330d7c6e548f586be372243ac0e31325186e070861b14ed18ce070863314ed203e4078a7a8c6303843188a76864b2a0454289a9134a276c154832488b72d1422d472f8c26081c305872e82ff05fc54247518ea229ea1abc3f90812101c4de8a7685c70c1c1ab82e282d705740b5462d8dd218b22c2c0c510e90c162c28a7a85d714ac17543018ede29ea0d6c30503590b1e1808429058d160e2d68582910b128c47a42cb883a0d3c16585868e3f246453f41a78856069a2f1c0cf1109134610080e306ca)))) (q (q (ReplayFast.packedGroup 6 0x28dc2f387ba852329fc14a88350fd504e653b8487090a014c148813905592c76263888e913f206444f828485bb121c16e847e9637101c159484b942a212a2edc5db0cb5212e38e8a02805f00bc0ec434b8696212a240c9410ab61aa203ec08300fa07621b0c2dd09010b0e1b082c2962f13e437f4b15832a1c940ec4b13938e081a3ffc28b0ffd2c463b78a5907c110162938404961f1dbc57bca19159d026e53b809b15ed2ad650a8ab493571dec4d544bd8356154425e4b0b832a287a584c0a9054213fa50ec1951439125e24b84f2960f3adc1b74b0582de0762581c5c70c1a1d924ddc9bb1d4d093602b833904992bee1fc83d4959f281c5ac8a028c8719e4592864285e7349c1794a7d988e311409e8963159e04fa534c8f514d11aee05e86bb14f92be62ce868d0ca52bde09e820e95eb29644cf4aef8032005c00d883e955737cc37848df8592180453d45f794f617dc30082c88c7b071c46f863c800f2aac003834495db290c5404aeb88361f8a573c98311210c1e3d78ae70f6d0b0e18382c295d3031c432445d916e11721cac6d70412082c1ca4ae782a205ea572c03907412b8e073821b0d6d26f615089bd0fd50e561ca89e695271d9c4fd445d8e7a2b8c5498a5b15022b9422e4a9395c61cf453f8a9309be2a02549ca85146e2a4c4db876714f52b8e39e8ae715c62a1452c8ae482f719fc0c6817b04212b9e263873d15c629fc0ce8a85146e29ec50c8767140a10842b48a8095cb1dec51b8a93140d0c4e189841d09652b8e26f8a80956b1c74401454581461ae2176c9510a8908a611482ec8e7b29ec5408a430db50efe1df8ab50e7904fe09f8c468bf717ec30047cd8f9a16da570c0c913151cd640f873481a729fc0ce80d294eb24646ee45f58bea1ada3adc6c30f7e29d22d6c0a910b9094640d86f50b5a09423aac75b0eaa083256fcc470abe311256cc0a907512b4e054845694fb1d8402087a086d71b3c0c6430d861a0daa36dca7f0ede1fe436d4a798d8a1a5253ac7b9163a060249dc93b05ad29ce08985be94d3377449fcdf31481232653f8193119124963b089ee90f336f419e4341996e329455e833d11420d0443c47139c5a38f20fbccc903ee332a19ec33d14fa374438948799542140c16445b98b7233221ecc93f07b11d3e664874f1995049643c80b902491ace05c877d0d651b8e008800f12490aae37182aa854f0a9c15542c58dc60b121acc2a7058908a61148358861b08a418646f194e61bc2526ca731c3529065398e1884bf097c53c40cb819629e2179cd4305e528fe66a8a748a5714ac5428a3e93d3293454149e385f62902138cb3f04e105560aa8a82887b10f453f48b98dea27a23ecc62f13c51e26210855509711de61da8529069a0fe404f82e70759175e5348a7e8b5322e42eb43c5878a2a0a255c7690fb1105e43d8788881f12ac54242e3882e0b8a0cdc40f150905ae215816a8067066c0194075808604ac0ef805300e911463bc85f1103611422c9c5a90b2527064e08ea8959f127424d820e95672acc75349bb93763aa204dca7712d2026a3d9c81b0ec21fca3b1cd270bf504ce0998a768d9b1b343b187b2958b1874310820c8a7b14f42f44abf8bde2a8429e47358b5a1cd2551ca3d0be6209436787b08387071455181c28d2f1a5c53a4a7d9be229f2534c617103a2afa4a6c81b1299065e13d819714d121f63008d268ea329ec0d7827102fa1d4223cc27b032611e441f47a586f20c52393c27709091496292822d1062306a226c6ad075621f4204844c88db311c09e8c4488cf11b456284668067036c01941f583ea083a2eec1910e4d04fe622813f0bb91e8e02087a50f4606323a6c74d0d8e08423eacb19045d1cde09880ff0e6d19a64dc82108beb087c07345e590de1962151c2a314ed16467538ea90a0e128c2508590847f347468f87c483d7073c0f586690bc908ee68e8d1f0faa08fc11d85f495970d7c74f4ac984ee09d254bc9b910dd04260848650859b29fc2bc82cc87872a5c53b43bb87760f0c5474ac7869a04341d545858a4a08b42c28c1a828f051c0a44ac3843e083a560cd4105e52afe3b087f90cf91d966698a7482ef065c0bb45b98b72332a2ebc5d70ec92af66f78a7c957701240fc42a385460afa55cc9410d510abe05482ae956f385471347658eca18a255ace331c6a0efc1e183bb03e90cce19982f6956703147544ab18a7a33f2340c2a90d012abe29e85ee955b07842c04aab9bca379c1b688a515212aa66e38dd8954f17bc1644aa59c4e1d5e6f78a7d1c290d066f283411bcd05fe3ab8a7c820b04140bf4aa19992332c0f9821b0e9d16061d583a705b6160216bcd3d05ad263e29e8cfd1a2102b61d58a1b015920263a083e08bbb050454742c385c20b0a0d6c3c101320ea20bfc17f131d031625084a3041d016602c80c503590e2e1c584fe8b1b16a4404443d903e163459e843c846b0cec6de415594f617740aa8234953f1d8c3b2820c953b34743e28d1e812309a4048852e8ea31d4410846ab852a037c134459b8b361a34355465d8d9219720b8c2b5042216ac0b84a9b950a1b144e284aa95330a8438f4a9785ca043a54ac9c30d051f8665b87e08213042432a48a38ece29ea3f0c5c111450f162ef87e0877f0f141078e33077e38d2451c53d111603823abcdd11502) (q (ReplayFast.packedGroup 6 0x2b261468ac8974b02145ad890e974725242ab47e18fc217ba5d0c3b115052e7e0f082db07512e764658a66815b02b423f4b9b918626a444d4b9988121d72376c6ed1ba237724cec9490c4629642ac855713392e5e02f84e70c89005620380a705c200522dfc22d0b7d2e56094809d024d2b0e4b1846d158616da5c9ccbf0ec910de21b8ea697232a0c08689008be302a42f685f114ee101c42e479d90361e724d6ca170a522a144b8852089f714ac4d484fb135924b6010801b12591136356844d14ed2e3e3b38a7a971b0a2414b8a8e971713a45194b898dee287a17ac5530aa20bd25c3c1a1143d223617e888c970b345469546678d86199a553c7e1154d0a0653b88250501230642e8a8282f7230451984b3150a13a42108a370d9e05ea5a9c34d16a515fe0ef80470afd2e0e2e986289703027c2fd433186f20cc25bfc2fd146525b645b896c925b078416783328a4314ac2908a0883b32964496405780ae077c0ec44b189be0c2c2584b7d842201042f587ba96e72a046e880e70ddd2d464988b51125d2dbe4a48b6e969f10845918b728acb159453b426784ce1dbc53d463194b217344a741239506078409142678c62099c20e841f10ea15e44c08a7714b225242ac8a7b0ff2299c2e6c7f914b223342e985cd169e183a133c2671501298e53b805314c5099e13387e496f701dc433488d898a22321e6c95905dd0df6541850d079a0df2538c397167d057e0af8a7096f3105c1ff4b7782c6083a021c20f0e4a010c0fc436b86d62a1232ec7fb0cb92dd6541851105a61c225b9c41315092dc617e89f68a9f10844b8854e89af2a1426b848315992dbe2ad893082a31edc0a887ae93f306ac4fc4b6d810a12dc26f8a80833705d40cd4b4392e2268a1bdc37b07b62d0a3a2c5ab0e8a0e3253cc9c514f12a6644f8a990f612dae07b80ed0e1100fe067803f00212da64618b3e8ac309fc2b046a794f628642ef86a696cf0a8440d826c8cc313242b4435186a2280a04ac08b012a19822b6c56d15ad2d96029810e8817102c3044b499692225a5aec4c716552d1e103860b051d212e45b884a8137311c04d8c4489db2a0420382e709d9219e542841310cd0e2e53b829507152d0e06f898a8a031da42804b3f946a26c459f8a00877b023402283ed0779216e42d872e967b10843f245018a022802598c43b09d212da56bc20f090e2d1a536c6d102f21eba44cc69913812256263856c87f7225444c42d987fe07a20edc3fb05b1070e0b181db03851c5654282e70e2902d615482e716ba02d20a4c149167917ee00e8017135222dc53683a4894f29dc30c895f094d14be40787f90a5d097e12f8cc90196095c6528ad7199516662ad859886bb17ec53d409b8d26026a18ecb4314fd069618e835c802300440d242d7863a0b5a4a6c94d14fd1aee06886ba80cb230c4d488b700ca2a0a58dca59115d2c2e58d8a80938f1384585424d849a2a02176c2ed1505249640e89248f031bcc3c0489d811e2cc21b4c36904160334044428385062272314c8cd0c510f661b383d88ceb0a8433a495b92b629fa092c30f138d02d605a812496072c0c34b4b638036005c0f94b61804200740f9464394fe1dbc3fc864292cb23343f646558caa203c4b24b5f813e0eb25aec97b15092d6e1858a8096a707843434b4f8cc61962012c32f004a191229ac53515012b462588ad10975294626287d68dfb13145284535959e280c54284210a691bee37d86fd0ca12d365ab8a0096972a040ca808509ce12c2566ca8508fe2b3423d40d394fe15440694b4785a2119a5a2c76f142e2822182ca7b142e0c120a4c30b1501051e0a481470286121a58ec4130aa20c2c58e4895961a22525a1c295106a09a2486c08d12192aee2668aba95c310241fc860e9357296446189ab16ae235250aca1515c12d0653b840702392cf654083f905652cee52e88cf14fd2ce652e8a7e87130bf45404015802a00441c485210741266626484b28fbf29ec5418a190fbe177c4cc86210c3a236a3e6c19d0dee29fa3c2c785096514de30985368eff17dc3e682c88c531dfc3144b378c5a13bc10647e792921f9a1fbc76904060e72097c767146e0e72090ca77025e0fdc09042dd950a0b7410747818f020e3a16bc35d05ad23de47b8a7a964322dc54182d116412cce5998a7a966b23b404289951501218646188609627184c589416d82da2c5239cc1950e712cce2a586da84832a0c45b824095131bdc25b49e7898e0e1a4cac4e71439227e40e87b0913b0fbc2694837898e2a222c3c54b13cd0a1644f889d05090f6621885868707203c13d865080cf29fc2bc87eb0416019a0d2c1a51329048e5418383070101ae67d8d17106d019e53f827b07b1019600e8017013a07841d3404f809e048c03580670701013e02780650701166610688770b312cc61da809d02520302597c06105651ce6263873890fb152c4db435d845a0ddc65f876519fa0d7443e8a7a929b1e1c4a64ae194b222dc501476d87be2b822e6c76d0b99130626084b48bf7140c2fd49c193823a9a596c42108362812595c41309c212e2196ca81064e2bc419644f3868e13ca33ac0a90cea046a46ec77b11b92ca63fc8a7a964f1dec5004b2586aa0d343544a61838e21b45304b23946a27d2590c9a907622402352c2130c15134e26986a4855b) (ReplayFast.packedGroup 6 0x10e0c9804285eb1dac17a4355953e0d521aec6270b9906960d2835c8aef29643e741838dca060a07cc8c301f10536185814c822b230c08a406780ce29fa2b3c8c31701153650c8b7488170a7c20542ff94f22a1201fc2ff007d15261a9890c8a872ba453f4191918617ea0adc19102b514ee16d892c8a031084280452591ba2a1228ac12f1509142e4b8812e854f1b745d382a68a0b044c1bb45039a0e18045c244cb8252023c08544c98be628f44f244c194b212ae3fb87610c461e72222c0cb0016340436e44338152251a0adc17502b510c628188de87c725243118b5081eb03d453243d98dee1f8a1e6cb9715010ec61d88a828783213402043b187621d7a1c6c783168d0a8e53b805f0545025e045809706b608044c441538b42054a1b4cb330a090d9e319862304d10d5610686b10cb90c96152824085eb1bcc4f742e9950622c437542e1904a1b24174428194ee257c14042b38b0a1a5a14cc19513ed09ce4e4818d0cd109461338afa846b182c3f1422196222d6457a41fd8a22142c1cb812e83cb2a144d38888829b15440a641d790e2195a0e9c4c505fa27cc02481630f49072e1868555045103c607880eb0719060e36483e282f7374454086ed0dde08d447a414989b2130208cc12b00aa049a000c001194a201c53d4011840e184c01e801081930ffc22c409394fe15444184067832609ca00ac87b1171000600a800100ce1b6c53d40679606044c617822d183603242a8829511d6219200ac015160608b460d86490c52044c61780010c7e228c0338a810616024c45188250232131c185819d163a2a1453d8a370ac6234c3c58a0c82332ca453f4093935222dc3b68a8280cf209417a85490aa2253428a88cb08b22a142a88a7f15e62a0426f8b88802b2c0c0898c2f045a306c00080c90c96193412b8a5b14b221942928b8f023232dc65f8765002a007c2dc85e708be052454240159072249c0f98aa1043600541858a80802b296453f819d14b6019c0cf89990fa6108457f84e9150a28dc1b54001960608b460d864b0c7e191c3268649022630bc12b80011502101c04981d714b6296452a8a7f018e1b5c4328525033a1da408c8295196e32fc3b28cc919961d640c1817b199633243ac8839003e00142dc801514f505ee55081cb0ed2296453f8a5516aa021457882fd126a067c4ac84c914f611143c4817a83970acc542845f0d9e28dc59e8677064a062c110854c82f70bbc1ce411586aa22dc5d0868681f30d5445b83a9076a2a0a049c1150d122c0c0898c2f1502101c000822d183618fc32682570396074c04987f914f5024e0898c2f1502101c1168c1b018e017c273817b032a049431f864d0c92203c29282730ed220d453d8629104a024c1738a8508be234c33b878b14a60942049c22d18362a040898c2f024a101c02f84e702f620d43b485410a8e031c14d80930c8a0cb404285fd095212bc498890f06aa19dc541845f150a03e4038847d01562c5207cc113185e0a6c1168c1b018e065402f8125080e081c49480a303ca03e409341d38db629ea0e5ccb7197e1d946648ccb03ee1d640c181fd03961fe453d41cb94fe031c0e58113185e08b460d8ccb030633243ac883915020494203863f0c8e192400f80050b720a640898c2f045a306c53f80c70c7e191c3268649014e0a5453d88b5101a20d41328a8303a619dc4b642998532203453d4299802a29ea0e5c1f3013a0a6453f8113185e08b460d80c7024a18fc17082e7150a072c45a8769106a29ec22f8b190cee234c4b687c5113a2a0a14cc2990232072c5428b0b010a17f4487835514762a0a14cca7f10ca22d42a385410ed20f041d483a314f60d542958933140e25841e641cb94fe08b460d863f022630bc15082950d9e28dc0e5876714f5072e3db87af0cee25b4541889d0f8a29ea00ac5e7104a1d9c02087f10c221ee4222871b039600520e9ca8312da22dc4b089590c0e2a4430881d30ce509461cb812e81f303e40fc417b95020b8459d4115900e29ea049c22d1836044c5ca8c2e80cf13341168c1b022630bc4078a5b14b229fc063819d15d212ac28982a102f500063448b0304ae159c65b8cbf0eca00045404015904a1e52000c567000208b460d8113185e049418480150ff229ea00ac22d1836044c6178a7f018e0a642a586d68003044c6178407199633240fe81f716c22d8c03384e909c6137c5428bad00020d9c218801505c20f6441286cf04a2024c3fc8a7a812729fc0ce84ab09661ab4265809280cf08b460d8113185e04940fb8b6116c6019c203836708620b841ec8ad10c8a14ec2a1811501260ea2033c06705b607cc5d58ad10aee0da453d87f914fd019e0898c2f080e08b460d864502321ddc580843311d6019a3bbcad10a9629fc3fc8a7a8d5b0ea45d786ac84a3152c29d8a7f012609441d486ad0eee2ebe054852b0f5d2eb65d6854b14fe1fe453d4bad845a306c0898c2f024a29ec3fc8a7f018e0a6436b4bab8a9629fc3fc8a7a96770c243224567845a306c0898c2f0ace1fe453d46899186257c581822d183618fc3268113185e095c4998b3b175608b460d864d0c7e257c4998b3b0c8e044c6178ccb0d121fe453d4bab8eca32fc65b88310ff229ea344c95f14fe2ba40ce82a1052a12ac2f986890e360ba25d4ccb70c1a2e4a5d3c06b1581))) (q (ReplayFast.packedGroup 6 0xc8c1d540098012094c2e98a3700e61a3c3208691167a0fdc288834d096a0524274810d04720e0436286cb054a08442ad81b7112d01ce53b861903ae21a425a81490646043454786870a32129c05483ac8013203c53d830b07f2154430c834d07aa25543e481ff15f20f5c100872f00a2084c048827d04ee1da40348b3d163a067408084c70cb20e0c34786910b4621a4299800911860ffc36582390a56277c556863d03e205c425a4009833a154418580690a6607fc100872f04260b2c53d82030ed22cf458e8101098e0fe40c281db146a123c59f800900e60bbc13986c50d960844524886083b729ec03483f9098e04042a88b3d0ed2080410182cb030a284c1a6830b03b6081403984d90646089a0beca7b15061a9c50c85df116e25140be842f0b3a2a3211cca7b07ee00240c6867f0cd20bba113c10d0d0d076e29584e5155a089c0c9c10d151e064611c849d07e506161858acf140a01cc2958a3509b205c61918ac6820729ec10081ff01a606742a883f90616037c289880f02060c2402d8369122a1a4c2d189490c32194a081c60b063a1cbc19282c28123131c2a880910ad20672080c5510a4e0a5c27181da81231a5404884d100d2061420e8a830616154445b8191036214cc081810082ab2a2c1074103885a040c541885505da29ea081c1030dce034a081c5a10c322a0c4a08103103e034a081c2b502e215ec2ed4101950625043ef4091830a2a0c4a0841f0aa20c2c20e887502062bec15b821306ca064c1298191030a2a0c20d8421098e01a453d8b110a26024443a8551150629ec5888513101e0c2c45b8253143206bc33983f90ed20fdc1f0815511ee05f425a852b146a24ac358821109c613642cd827f0202244c13c83bb0646236c15783a2812309a4405809105420a5414b82710aa20c2c299880f1506107420f88b704a629ec50c81af0ce6106c21083f907c22cb40aa88f702fa24ac48f80730a5628d40b882110c06136437d80a904fe040448983bb150d040e081819112aa094c21685a1085d064620e841f10ea106c21081851506154453b830914f62c44148418594f605340d4834d059615441fc830b00d2201c0c884210826107c43a89e307aa25542d081b30c1606c410983090c320f7c48885d30b4208ac277853307fe156c106884d0af61b141dc89cd137222440c284928323053440381a90596131c2a8830b00d225242d084b30362085426882530ca2272c4958923072e06421dcc6c50a7219fc00489bf10dd0da6053829500b6049a184c3f914ee029c02d87ca8367134412986511256248c0c8ca37080504ce18584e709790366150881f04d101a603480d9150a104c26f87d7098d01460d9805080d30364542841305ce01a426f871b090e1c5404283090c260c2c0528133032210241744191950a14a417384df08261c5438d8069090e0364184830b0c2602940998085129206445418619174a296c3f242e98c3225244fe41d9929225ba0c8c85d118625ba099ca77080e0a544c0802281b329fc54282e708261c6c034848709be036453b8407004a29dc042830b14b22e6c47640d9950a14a453f84df08261c541738a590c5e0364042861316b6076410a80a50dd6232c3c3843d14f5036653f862f14b22a1426f8b89087a29ea034ca850a52137c173809f00d203640998a7f0c5e064452c82e9171210f453d42e994b218bc04281d90dd504ce09984c68353080c1b44133950a14a406c809f0826137c3eb81910c3225242fe8a5b0fc9037620984df05fa294206cc09f150a14a426f82e708260f4c38a84d714ee101c06c830901ba102c4c08133128604d454785410fc9037653f8623150a01a406c8a59010a29dc4a486ac81b32a1426f8413098e1f5c36d8a7a80d3027c542852909be0b9c20983d30e2a135c18583f90ef22a0c06c87a50aa62a1418584df00d212c453f8b890c8629ea06cca770352036453b83f9077204d41d680dd056d036625d813301b222a4161895105d229ea25dc849151e14fc25d47a5950a0c2c20984df15a112c61858a8505ce104c38d84df0aa213443eb84b1088e0b0c0d84069950a137c18584130e2a027c1fc82e70a5201a41d682b7170d037653b80dd13191e66558888b0b8d1e5620483f9126d1ad637986b48c7329dc0958b648acb18e42b28ad88f0710844ca451d956604d428e46958aa227e217fca850d2a0bfc4cd422d845a1d9451f89d30b7d1dde3bb8a7a8ec72abc3b14777945e18023b6ca77185e23442e0476b8eca078a3afc3f900360b6c5a943df87be2554435473585de1394504471b950a137c566407f957601fc47c46f79502184c27646f18ab60f8a376c40705ce2172375c96b15c22302372c6f50e6915f617384070af91ab64978b511352226a2beca810c2615f410342bd80be0af234bc5a11292224a344c4e11629197668882f28227044c3b28a3f13a629ca32bc505197e28fc5d48ca514e519362818ac0854f1b6415341a38a0a068a325cdf5148119266fa8a4c8c8f37d4378464592321bb231fc9191bbd189e47a86ec8c0f23d46ef425f84be33fa2fdc25f1a01002e12f800a8197032c67f45ef819634022f4c0cb0015038607085e88b9b03842f745c781c233f2116c22d0b8d0dde11683768227044c2e34105820a2a122c2c6870d59064e2a8879915f5) (q (ReplayFast.packedGroup 6 0x95415f8061043229ec373809107160b44034855516422d0c4f340d3898e188c0b081bf01a629dc053838b020603dc07682d1070a1d0a081ca77014e0e2c1688b6a81a71fe44a485a30ab219442e9855b0f8d024620b809081571dbc53d404b80961dbc53d404b8206025c25684a501560024130824b15aa155453d84e701a6004c10c84e90c5e1e7c0b0828f037e1b4437289ff0c62012c317860f0ff2253c4a487ed0ba60506331865a81a7207c397821514f60bd43fc80d2820702ac004809715aa1554081814111da15ac26341418c5e182c10a830114f625243fc855914cd040e53d88cb119a18bc3b787f914cd03ce30585dc815729ec0a08069012e15542a5810316863a143b78743001208847068267061e0144007800d0c5e0b2c2848edf04962b5472287d9194a0acc2638b13002218ec01e825719e217bc3858921185e32dc43685e919f601ac36e81651c4229cc0f087811ba205546de82c50156099c18780510012025c2a587d915aa131c1258141007a21b40f0870b03f2040c2aa862f0c1e18ec40f876f00d21d0c11085410a8e023c079881f07ce05c43eb842111b903ce384810b087e27bc0a28171151102ae55980e7041e2dcc16884f90b7a1bfc74a85cf0e1a02ac47e855b1d6e17442e185b9039614f427a836f1d5e3a7c48583631c7a38ac49f8a4705e61802055c2d105b601a400480970a961dbc11085550e861f640aa8dbd0c5e37444908e21196e30bc5708cf1194a2d0c70685091c8a1c240558a731d0a152c76f85410a8e1364256831f1d6e119c2e1849b039613d41b78eaf1d3e242c1b18e3d1c5624fc523817d01e61042055c32f0156119c21081e910ba02a4512894e82fb08dc54782f303ee14f20b8c09f00c213a41918a6b0a320774367415585a60fb4384808f03a505060818097001218bc2aa881f05ea18c2081c0970ede18bc2aa88cd11961fe4533409784ce00240348a7b012e1da40ff8adb0402080c123825b0c26088452c8a830e5e084c0288101103e131c59e8b230a361f9408182f507fd040e3ec881f0c5e296413381e915c2040c31d803d0e160c8c18f886d087210fc42e81e1013e1fa2081c2f50c61040653b805b057d025e04b84210fc9025e53d809715062c440ce8aea812f188c59e8267012e29dc2038295014e046c030806914f606a4080876f1646040c53d81a900d21dbc1e8809714ee101c14a8267014e046c02d84ff14b2149c28c81e90a420b644ff8a130de61e0404387910f26067456487f30cb21894410814104fa12442af4103880e21741908323033a146a080c6f5082d025e04b821514f61fe43b7800914b225242ac8a66812f29ec3b7800914b206a4165826700d206c404b8613040e014408087d914f504062638b3d1646207c0a488630a36138c080881f0ede203c13d82b906ba1bcc069410184ea0a2417a82130ede296413383ff05b218c4570870b050618ec0b18439087e0434191831f05ee0552069c55b1339025e00782cb036208d2048c62314b2108c4a485d3123501ce27487d6801329ec0698073029a0c2c0048551069a09441338a590122188c0d482cb00d22cf40ce8101098e1dbc3fc8b6902060f5c1ee8955069a0fe405284d1012e06cc1b985a30d0e0e9c43681c105b614640fa410382e201cc0d4830b07f20024133834d14b201a42a88091167a2da40a687f90ede034c12889550c460674263821300a20c243f387c9103e0bd40be82d90ba62ab4081865082fb1fe43b7881f05ea299c1ff82d90ab621343838aac82e320d430583d904d5040e2d1886c81a701cc18580090aa20d3412883d707ba0fe452c81a900d22cf40ce810104ee29ec5b480d3014a13441b983a70a32052454740d394f60024121855104ce01cc52c81a900d22cf4069807303520c2c1fc800904ce0d3452c80690aa22cf453d8b690ede09dc123825107ae0f740ce8101046a084c02880d905ea052416c810d151e064455640d386120afc51b872f0c160184201821907b22de2039ca7b0aa2002454188b7167a1dbc50c8a590e7a280a004c551033a034c00486ab14ee040c289880f14f608140ce855106160024081851304fa013408083f9069a0f541eb80730a3205245474073833a15440818513101e034c53d80090d5629dc18583f90c320d341ea89550f921f9c1eb81a900d214cc13e8269167a2c740be8185171a05c451a848f0fca064410b80510c1602940d98073075a165c36586c511f606d44304217842e126c24f820f11f62d7a10bc3f3042e08f448183ac82e306742a881030a2609f41fc830b069a0f541eb800904d206145c6817102fa0b2c1d380a5042e0e341f98051093a2ab2102ca83116e25142ef842f03b729ec54185df143216742cb8750836b06d41084185861615440ce814882fb0c2c0818551033a144c13e8009009a04040a4810c82e306742a881030a26002418583f9069a01a4299827d04d2013459e8b1d02021b4410e807302920432039c073074d040e2a8819d01ca038c11a4073946a1a041d640098aa20674100800901ca08d2004c10314ee29ec10081ff0ed2034c58e855100d22cf40ce8101098e0fe41858513101e09dc13e817d05960d344f1872f07aa18644aa83d715f21f2400483d514f6080c3b483751432177c45b8a05100212d42958a350cbe) (ReplayFast.packedGroup 6 0x374453440fb85621712077c0ef01f61232199c333078e0f2c547424795060b4c1f68246885b173c21644758e4a2c141074471850a1ed2211c5090e061c4c19f842288330ee420c446187ee08a2223c7030e260fea21ec447120110be0f18b928347078c0d1440d94be1032216c81308450dc61b884278e220fc423b8e9487df3a241f744238e1a0d8c1dc8a5f083308a4206ceaf07ed102e40983fb8b9e0d8c3868a5f07723abc18683f786de0eaa1afc35f0e1d0fce1af8ea087e3242c38743ef92163a821f4ce2b0e090f7e7158e3e87b317a436f400b80161b7a1e2c6d90dbd0eee2f486dc87733b7c2e143ad9dbe172a1d5cedf09e90d061a08a80815b02b454241db961a076a083c4dd020d06560ca8b5c86fb18744b2432f80421d7a0fac1f515090bd640f82f484a3104c44641fd8a8207f20d9c25114ed05f60be8a7680a30c3c02840e1899e06ca01fc2bd01c10036006803e85230a4454042bd845a171a117ca3d045d063e03d818e8347068c3b2419989aa0662133c8791c29091e1bc8335011e0df2110cd070c02197207bc8990d36091a044c59d065d00460088413011102663c387b281130044542876f01122a0c20d82208113130436d808900122a02044c6db011209ec542876f057a088452c8011084206ac0978a370a2229bc1d88afd03862bbc41f81e10f36023c480843f117e1c2c07b860b013203043e285ba8113188c52c876f0022108415e8a8511ba232c46687f914ce004415e8a85083e1b6c1338421011204ba15ec41b002102263fc86db14ee0a6c3b0801115020a8c15e805f0152028c305861310d20fa440d808887471dbc1c5c7f906e50da654188b707890d960468a2685ef12fc26d84b880231b6c0088009150107f6261850f07de1582029c0530d1100463118010826729dc54083750ded004652c80110fee1dbc3ce41078a461822044c78f0e95010e203805f1729004600886db0356131c1b284b88023010c36d826103560bdc0e18369150609ec577876f04ce022440e8011150102260218a850db609840ad82f706d22a0c53b85490ded0046542815b09c20b2c00883530da6022405482dd10ce14ac53640439502131c3b78a3702660e2c1b286db035615ac40e884f04c20bdc0e18369150609ec57781e114b2188c1338949166a0ba45d18b2508120e8c0218a83059602244208011020e20da021c043000a0b6c590857b0e9a07f42d3856487471b3c33b889e87171b6c12a8267150229dc2da82bc85ef0bdc54286db098e1fe4099876f03562db41b942f782660bdc5a587f90ede0dca1bac0a305790bde0998a590c460bdc4a4835d124a15643c342f78db6095417b8a8086e7206c4ce42f78266296459a8a77098e0da454186db04ce06ac27386cf057a15ac4ca80a901460c3c20689ff0fba0bda099c4c70db604cc54043698c46296445b8a8112d62652156c041055902b610782df01590bde17b861e86cb139c5404351857a29da18bc959127a24c2048ce2101210bee1fc82fb1421024638c80911c550c2671087050dfe38ac2848e0b012d02460488648835b0c5c0d64283988e1a8c62240bf9a0e05fc55e82830bee02fc184409f813e0ed41d2419b950a10640cd432f8d46075a192c9a906a1007e010801f01cd02f605d80bd0d6d034606180d10d6d0c8e00b801901cd0c564208866858728dc135422f858619d4117430992c617d215bc76f056d0c0e2108b10860320d40b9838c85ef1dbc39887f90c46296439687f285db14f43bb42d9997e1daa161ca3d0d8d0afe28684628573106c4cb42b794ba154433e42b5935a159a0b6c16d041d0ace2388424855f0a9416983fa852f2af43244283957a05fc4508282852329d412140979b8a025a144cab10a7904e653b8487027604e2141c5b70bed09fe08487a2823b29dc04e89690239025e31f809684eb22f4587427386060f6c391426f93a21a5a135c9711689096e69a82671a65094e65b80ab0b821e62128c0ab02f9092e45b8a0c82fb32dc6178c1b11a217040be42478d32254c35089c0848724fc455864a83330b4c18a40138026003c0cc82348387131c0e1423d9502137c2be42398a0633cc03542379b8a181a113c92f010a109c540421d94ee0a6c4f642178c320ca2102c64f029e251a101c69d0bb2193a0fcc17508e907de0d58a7e83eb28dc23041f186a628a20f4c085061624c20e9ca7f018e15ba0dac5cd155e258c2dc41b383e2125a0c2ca7f07e22b541374027898e009a0beca77185e1afc3cc40e781ce2a020b8c0910c8d055630b881f0f2d040e1168ba9194903b61738529080e28c2055ccb70cad025e32580919ba23762004c069012e15542a58009150622dc5878a7a809729dc05380228013025c2a5826104aa092c56a855504ce0024034804b14ee0afc0808407014e015427f80ab01221cbc42d821506a61b5404a8a3714f6094c3fc80ed00420fa421185a3098e2982076c069041e0b6c08a8a0112fa253a069c5190321024603480090156025c2a58ad5049609840258a77014e095413382bf00aa29ec110841f02be078410c84ff00c215540698009012e2b54130804b14ee101c053825504ce0afc0558a7b083e057c10c80610aaa01a4373809107160b6c07681150e8503b604b8ad504c2107c0af8267009629dc05380090a96))))) (q (q (q (ReplayFast.packedGroup 6 0x147c192806510ba028c01241d59d0a07ac04b893b031f33c467d415b89ca165c38e403586ea056c30940298c1229fc54284130fca16f40ce84df098e15ac58e8eb71a6a36f46838c1b06ee18041ec83591292186435482e9115e26a42048e0d0a1e182453f8a8508261f942de8b1d033a137c263856b0c3222bc7068a831ba2252435489a91c8a287c1738eb71a6a36f46838c1b06ee18041ec835902b6063c30989390dde13e41a38a8509be29fc0ce8a1f02b6184c30484130fca16f458e84c70ad618644578a8305d210242a3854105ce1d9c50b80290a3e1844444847f006a0ebc0ea872703090d1e7428347148e2b042818cf10195143e08185ef0a062b0431384f90a1e24ec6788cfa8a1f2a0c2848e210dfe209454282e70bce38346e88e4508ee3a5c3b38dbd1b8a025c6ec881303d60fdc7428287142e00a455e851f143617d2238ca7f0aa226f2234c0510e5d053e7068a831b7a341c60d83770c020f641ac822d0bde140c5608627148e13e41a3814f03d510ae45b8a19140a26dc59e4429832a271c2de85fc8707124c30182ec868f2a0c706893f03d50c1649d850f04a5007e6e8801e847b33c40bf401f9bb2007a0edca7f033a2a0c4a885df037629dc45b85130a5e18940ed838283d72a1474b84770859067e2cb8a7f033a1d9c33087ef033e0c14108416b8ece21ec2ad83ff06fa281c29585f0829f025c28782bd127502b60eb819f0fde01044a3814f0bf20844234818112ce07aa014c97900522e0c2ad4029904a18643f389790ece252449782e913e20ffc4b081810fe2165c10881d710ae067c3318a45139e11c2012ca851212101c26f82e70a8e15040ce823d001e10ac0b581e5015a01b402a802511ca0cb425483470052043413b81c8847b101c54284df05ce08f43098429004a20a4056462b8c560e72317ca7f0c3618643fe43678c3221641b34611873a0c94439454586a61512285ca170a151036421893f081916b629585ac8187030c156c7670559179e3b385d90d16179c3e087f10c220edc43941179292167431781168c1318c452c86088c632a0453f8a428c5f11042ad4625950625442ef861b163e14bc0ed864e89bb176426e461792a6176421acea701ee10d421c865489a7185c53f43dd87ba09f4269449385da183454e8ca5092518263048a808bd717ac3e089468c3f1d9c51b87d5109d185e4c0829b0fd518263048a7b0ede1fe43118a430b4e1f3433c4609948629fa05fc61b0c320a8a00fcabd01a2306c05f8abd003e2a82303cc1b0206094c5588603988e31144b1869d0b7102663fc8098855b1b3c41282ac86bb1dbc3fc89490ab20d7453345e98cee117a2eeca1711862314483857d0e39176e46286f08b97172c1b142058bb21f0410241178b3a1fbc08b8b488ba3054c10844418ba611022e6c72915a6208a101c5a1100e054c101861b0439172e28487128b8f142438141b394ee23446178c1b19f6068c0d9449b8af626fc24d440b9d0a254c35b840a89372a5c2bd4495892a126c5474053802e014a2b2c88507f511d62de80130ac9008600e802108e9170e209863687e70a441f94361890e0d8410745b78c32201454841f78b7a29640fb8b7086531864490832914fe16dc2dec555167116de34a84e70356146c5aa808503b1159627381ab0ac9166e2cd8210888f3a545428e85110a17d43ab84468b570ed41c0411585b604522d3cb3315d50dd653b829b01ae0dd2286c0db0201118645889b08673032c1dd417f9d0a0ddc065810300d62b041538cfb1a2228bc32284f91ba20a441f485cf10260d8c52f871108c20ee4744822909ee0eac713836f1c2a3abc286817e808f0ce402344618e22211423043f39b8a204c6ec8363157a2adc1f9457d816602c431085fe816f02dc3be84588adf06c42b2c6130a3515864128a850d9e10ec2d5830685c3252446182e10ab625ba29fc18b149214fa2a9c6210aa5106649586210831157e53b8055027a2d02133c267088d04de53b81371369154e30e8396820b07b41cb81048a7f2a1442f81b7152914f620984df06162b42170c77d05c114e665b8c1b194a16fc0da4047808e06621f9c70309ee173c1f9452798361db2290c4f715c62a92287cc47188a258c34e85f4881724fc2054171955605c419d88a68a1b3a9c24c82c914fa1f820dacaaf111606d227ac01f01a22a8209ac13509090fce74483f28833187422c41b5983606d45574273869a154413941b5905e17340da80c30b6d0fce1f9835f083113964c38ae689bb1a2c32c44db88ee25ca26bce151b8a3a1471083090122142471385cf06c613dc1b8ce851d120fcc422836f07560dc40e544d58a12111a081c377020513463b384c087ef0d8c16a835f15960ee475783f703950b7e16f820e899f232c36044c3918628aa260c8c3147226da25dca39097512fe51c89fa897b29a421644bb9162281a259c7c511c10f2e6f28de7017a03441b688a507961d32258c64d148d063e0c78a84885b3884284842c849728643b38a37049512b6046854c8923220c24844a58756072a206c703157a173c3868e1507721c4c20642df85be23fa216c6ff085910361148363081911861dc8460893b004453f8a431501125e24c84371721124e01f8a2e892304341fa834308210f2e40b882b15210f1e40c89468563) (q (ReplayFast.packedGroup 6 0x28dc3b3842b15061424706850b1d0a02945278a550b7a1f9453b86190fce25240ce8617000a01342098e951d6e02446e888d1185e39147108d351b7a306c1bb82930346139c23a8299144623242f7840500760214407827d19e20ba426e82a700d610245608627148e13e437f83fb0816204c10f893f1bca0d240d680e6829732dc081817d0bde17841dd82c51582189c52384f90dfe0fec409893f031237946f3836d194a22942db40a58c12024453b86190fce23446178e45006a00144a48a7f1836156408e8eb7030e329417881911d2a02944b88b591d0a36f41bb8ca5045a17bc1dd82bd0bc20b1469a8ac10c4e1d9c0b3899f1c1a13e4216809719e2124a052c60914fe25240028a770c3200d40488dbd1ba234d460d83770ab2061c652822d0bde234461782bd0bc22b0452383bb058a189c08e87e71c8a052c70684f9014a34d46de8c1b06ee30bc53b88d1034617bc1dd835903c629fc00282930c12024430c89490ab2052c7068035033a3adc08e87e71c8a142c51b8e850b66233459b8ca505e20af42f08ac10c4e13e40e284e70a5205e4209889502a5071674a8167085a025c67882ec814b32dc0c48eb70ece142c51b816713ba3a140528e95085906460ce84df143e02944d485fc83130ddc11685ef057a17845608097127e13d416b40a5833a05dc29484df143e07a430980a511b1061e4a488070b42110459b417186c60b541fb857106e1059e7538ea912a6270c15641538ace015c1b0414b916e22cc404411d92922a0c2ef88b7143222cc1388ace812300145ad83f914fe06742638551009a004c189851b029221d427185130fd6076c13e834d021a0f541eb8b8d0a3206441d38581014a11a201ac06900090096541824110a22022002ca8114fe067469a8dbd1a0e306c1bb860107b20d6430487671c42252475b80250a1628dc3678e8508562a0c70685090596019453b80050b7a2d545278a55167a1f940098811140a104c2698981101e3a540b8810304d233c472285ef054201ac67d86c711a60544560893b0f7a1e3c3138dc5012e13e431f85c71026102c0e783fa800b18240128065186229dc53f8767146e10ac7068a830a163a1475b8d351b7a341c60d83770c020f641ac8949023a1824012806514ee101c6188a7f0ece28dc2158a830a1238342858e851d6e131c0ce8d351b7a341c60d83770c020f641ac8e21129211dc20984df163a287c44a856b1c8a2e8c01a81030bde140c560862709f2052c4bd897d1322154c1cb85ff135228ec0738091100e1fec0a986671ba2164c10883f3000a24ec107846d04a5052e7068d351b7a341c60d83770c020f641ac81030bde140c560862709f229fc2638413163a3914541889508ee101c2848e850ece38844ee89db1476039c2b6846d04a624ec6e883f2823b3a540b88e4503d629dc20386090ece28dc2158a8305961b3c28584c7033a25241ba84e7023a108459e878312f6154c2b5830f0c2617f45d1838d13fe05840e6842503aa09240e282030ff608cc2c987330e620bfc2d78189030e291208eca7700be0a6c2738375080e18243b38a3708562a0c165850b098e06744a4840313b606d42b58a1d061e184c1c689ff13ce059c2cb8621054a0b440eb8897023a06dc0a5820f008210cc53141eb820617bc2818ac10c4e13e400f8ca5100e168410280ad09de11044bd8553041a1fec2c689531ba210b4523893f060a090a0e7c9d5138102b62d08807146e1d9c4a4812f0806284c46588cd03060d544e5855b0c42294c3c78917015a234c0e789cd104e205439a401f9d0a2a0c2848e211c1a34d46de8d0718360ddc30083d906b2040c2f785031582189c27c86ff0b9e32dc53f85bf0c0e24ec6e2809710260d8c1b8801f050d07562e68823082e02a43988456836b28dc20188cb025e29dc3b3841f0c16260410985cd1046110c054838f0f1a1b320b8c40714fe06742a8830b01be11c41a68b3d07ba052428d85331592115c46984e30b9204341548ad8812334d46de8d0718360ddc30083d906b2040c2f785031582189c27c8cb714fe32942df8cf10c0e14e449d82c91b8a21e431f84d680cb29fc3b38a370856383454186cf0a163adc4a48d35183618643f3882508be288446985af12a61f0c03280a90c32131c0ce894905ce104c26f8b1d112a1f942b582e90b7a15042a38b250812198c4d283a10752245c0eb88e508de145c1d785a309e6119454740659d2a00a46e880650b7a2d545278a55167a28140c6878f0f16275c2f240659b7a341c1bb860107b20d6451b8a210c3e1adc37784f91c8a14c42858e850ab22cdc652822d085a17bc258893e805306742a8830b167a14cc0c640259d6e29fc0ce8d351b7a341c60d83770c020f641ac8609150a104c26f8b1d143e1f9472285bd005229dc01a81030bde140c5608627004a34d46de8d0718360ddc30083d906b229fc54284df033a287c0148035020617bc2818ac10c4e32dc53b8c31163a131c209856b0c121f942de8ba30a8e150472282e708ee3a5c75b8767116e267c4638ab50a563a1423f848314fa094c2e0893b1b8a18fc0b883090b9e1c341dc81cb07560dbc7578a5f06c6024419e82c919e206d2012ca831c1a13e40ea8a85163a067426f84c7082615ac2de8ba31292056c50b84070b7a2a1417387670e92) (ReplayFast.packedGroup 6 0x8c5004015918628e42de8b4d0981001600286091b7a306c1bb894914b2188c00a8e8514f61fe43b780d91c8a15641ae8c310aee0dcc3d98ca51d6e021443d86f30f0e08b45408dd10bb6110420a85ef01e602d405280110b3a22041dd82391506383474a8cb712a60b142df86ef0c0e13e411084bc81e729ec0028a590c461dbc004861481b72a1426f87d681b318240028a7b14b2188c3b786150aa21fe43d986f50de60ffc54080bf898e0c2c29e89e10a490056002860914b2005405f8a7b0ff21dbc50b82c30d6a0dcc5428a8105ce05aa05fc62312922a0c1888b1b017e17544bc855a802b005400286230c12296453d87f90ede285c1b484cf13560b0c35a87b3150a045c37a878707fa0d341ff837d082a174c4d18a0701521ea435d82eb0d721e841088575076e26144bf8682802b001453b862314b20364304800514ee207c00a862314b22d6c53d87f90ede285c17a82b702aa0ffc29a40d986ba29ea05fc8b708b6285205ac6f3014a09d454240a589be2e22050c4df08262b4201ac0130e5d00160028a7a80532744429858a80472d5c503401b88261f92002ca810046006c00288c3129200a43ba848f06fa29dc0a9803511de24ca014c609000a008c0148a7f1292014c0258a4f14aa16f459e801b02a629dc0ce8a35118602840028023005229fc4a480530b7a2cf400d815314ee06743f287e7083a004c18588750a66036403340a183b202142ad85330d960634207849b094e17ca033ca350ece1b3c2f989e506d61efc5be404b918601345b48551167900a60118005129229fc0298a848047006c53f861914ee0a5430e86210c36182400288c30c5e054c5388a8502ee131c0c285410a8e104c26f8277080e1f5c30980a11286046c01183210e3604d4243401b95021824002804b00363adc51c87670bd634d46de8d0718360ddc30083d906b22314461894914fe06740298a851d2a142c2158e85150638340528a850d9e29fc0ce876701be00a42a88471167a14bc46985af00ce04ba052ce45009a37442de8a4f14aa004c59e87e5025e10744c084d319e21fac08180cb00d633ec1508ac112761b1c46986271b8a025c35b878f09f2376421a875709a9019e3c7810880a7131c0ce8413163a2db43f285bd16a100b6542835102660b9c1cf81f88037182400288c51d6e186c51c87670bd6012c69a8dbd1a0e306c1bb860107b20d64461894914fe067400d850b08561b3c20c804d1d0a2a0c7068e450b7a293c52a891d0fd60d9c3f282a11366040c2098cf10d8e234c2f78e9500d633ec35b87bd050a3744560893b0dde371404b84f91bb22af470a88e909aa03dc33789c08037182400284c714fe067475b861b0076012c69a8dbd1a0e306c1bb860107b20d6451c876711862a1474b84770826137c58e8b6d0ad239142de84d10a82151c4cf85dd080e1d742888a13141e2a0c7068dd11d0a25744ab80a5098e104c23584df14fe0a6c02f80671046047c031827701522b5c09c89470006006c02981df027600b427984670f8a010440c8285065a2a3c15282af055211cc1e781d10d05029608185ef0a062b0431384f9012224ec6e280971bb2108c70a82e7157a0f4c00340919836040c0c7404d8afa29c2025c005150229dc30c88c505c22a8c14083f906162cbc542403b92be13c43b387e508261f445424005800a2a0201aca7f0aa206ea012cc1b070500160128609000a00ec0a9804d014e101c53f8295012200d44a4804b023a0b2c05a80ed098e06740538407052a252406b80db130202fc10c816102d2089442e82a9014a165c2be81d71352157c55640a58c16142c21286cf146e1d9c4a489ff019217f42e9837d082a01cc32a87ad0e6e0bfa025c04b09fe02940448590814b182401a850b1d0a0014048803b02a601340128eb71a6a36f460d837714fe047416580b5020617bc1dd8359196e03b474a89490ab202947068407052a39140c2883b0202203c0308cf100d633ec560862709f210b404b80f30b2e21ec2be823303ae0454652813702cd03ce7228609023a142c74280ed1d2a10b44a48559014a38346de80f3072e2e8c2208881056103ce3048a37129215640528e0d023a39146de8c1b0b6623340bc40bf81ae036c1c640b585460dd406d80f31301009653f8609000a00ec0a9804d014e101c14a80911c8a00d469a8dbd18360ddc30d86210c3a18bc05f8553030a012c08084ff0a82151c65b810304ee33c428e85ef054e01ac67d8ac10c4e00940be88b7101202d4201852b10b905f670684f91d6e05e60768e95080e1d9c2858a3708b203244ee8e85022a27fc277842d012a329404b816783e616fc176415394fe16f43f28013083a295a0a5c5970cd6075a068ca17056a2b3a052c8b7143222cc3a08ace809b18643f3803b012200d4002894914fe18243b38a3708562a0c70680ed05963a540268a370ece034402089e50cee1994174888103ad013602685bd0026295a026c50b1d0a18643f381671ba239144a48d351b7a306c1bb8559030e3adc652822d0bde0eec1ac86ef09f210b449f8a47158233c4035403b8c1202945278a5514fe16f43f28a770c321f9c01a8949033a185c2098e951d6e2cf40488dd111a230bc7228e211a6a36f460d83770ece142c51b83d108563a145418e0d0a12052c3048a7f006a))) (q (ReplayFast.packedGroup 6 0x260456082a90f4e189c27c86ff006a388454185091c1a36f46838c1b06ee29ec30083d9016a139c08185ef04720b1404f801f14b234d4560862709f21bfc01486db059616f4009898109d2018c51b80d1167a0dac002876907a21f945aa8b2d14aa293c65b8af100ca30c475b8e95033a142c74289491c8a016c48a803701321b3c51b8a7b000a1da440381bd16ce27ac21d85af0f1e03d204ccca50b7e181c49d8dc5012e02bc0b883fb050e26ec2c8833d15be20e42fb4035806a07c401c8cf1075233ec1da810d127609f404b8b67015e05442b2401f816a138c273809f00c601946188eb701a23a5453d850b0db618046838029150614247108e451c1a001460d801f167a15041308d350479007e05a84e7013e018c0328c311d6e28dc53d850b1c8a02b42018ca51196233400f8623013102d604f806300ca30c475b80d11d2a29ec36d819d098e142c7428d0718360ddc30083d9150614247108e451c1a00143b48dbd016a0dd46788103019608e467d82c50442189c27c86ff021e16f452c8a4f14aa1e2469a83d11276371404b80af02e20fec14389bb02020cf2087ca7b013e1b6c00280b519e2018c032837518623adc0688e950a1618046838029150614247108e451c1a306c08785410a8e098469a817e821f027c031806514f61b6c05a837518623adc0ce84c70a1639140028769167a12d40568085194a0e2c00f410195be2a9a05aca7b0db62a0c16580b50b7a004c2b740b5813e018c0328c311d6e034474a8a7b0a161b6c3008d070052101c54185091c4225247228e0d000a1da460d80b5010a0c3c3098557006a086412e85410a8e098467880c91a6a07540bf40b5813e018c0328c311d6e29ec36d819d098e142c014840715060b2c72280050a361f5c1308421036a02b4652801e80cb29ec05a806481a329ec04f86db033a131c031850b0052101c4a48a83000a137c20988950ad61f9450f85bd049e0974130830f0aae01940808a7b0a16101c4a480050ed2086403780c9084a165c310857d08de075c4d48573027a0342080c1170e5d034602a810e80c72a14209847709be3a5c53d809f0db6341c60d83770c020f64014840715060b2c4a48e451c1a00146de84c7033a15ac0688c31020216f4127825d04c2155c69a83591d6e287c1878cf10196140c560862709f20474295811b1d0a10b404b893b19f6024402f81a306ea018c2368770823b2a1417380a50072217208bc039145a1512088c51115ad040653d86db00362a12068ca7b0db6067454284df0826131c2b584071292001430c82e90fca287c33585bd0a82151c122830f0202245c0eb8b250d5222542d18597038227fc01c854511ca2692014c09f15060b2c53b811100d2001453d86db040207fc3098835022e3a5405a8d351b7a306c1bb8cf106720d640658dd10c321f9c4688c2f0a1238844a48e451c1a1da40d985e11582189c27c86ff1d6e00a42de825d048a156402881870476164465282f10926371404b8dd9015e10b40b88e85050e034455e83410e72039a014c09f14ee04440348a83059629ec36d800504023adc71085091c1a02d469a8dbd18360ddc678833906b2032c0d985e11582189c27c86ff03fe184c08b8e951ba218643f388d1185e391414c8cb70a4e124c6e280971bb202bc0b88287157a0c8c11f859106820fec0c380291d09045e26f8a7b0db606c450f411194ee29ec00281170b7a175c130811d0826137c08b800514ee29ec2de85d704c234d412c809f129218642ac8a83098e15ac174892f164a155c09984df0826131c2b58a7b129200143b48a170a16056c28f8a1f02222362099ce850266209430c8a7b100e2444316866307fe0d5436489f10f6104ce65280651ba230bc7228a7b1d6e053a08ec0651509046e0ad8588822f29dc04f8a7b016a045c53d86db08261f9208bca8500c9044601c80a4821300143b48a7b0db6285c4a488c509a228e41ce85eb084225e44bb871d158a156c0cf40f38c3203ca052c30f0149040630c8a8505ce101c53d8a17129200143b48085061e0ba4335867703ae0df42cb871d073a14ac42e8039014b029430940b58c3229ec52c835c815f38842848812813f29ec04f80af0db600143b48b4f04c21f92057ca7f000a02bc1008adb0aa2067411a80e50202027c4618a8314fe001405781ff040202d45428a350aa21f94280892b033a29ec1858533167a1f9c05f40d982021cba05fca85104a019a05ac55109be0b8c2b740af94fe027c51c85511186252418580050ed2067458e84c70fca146c5428563165a13a420c81f511e62a143678a3914f600143b483e5128e1e3c3c5827e813f29ec002809f0c4629643fc86db04c21ecc37986f507fe02fa04fca8305960d34185800514fe154406c883515b607fc10081a101ca09b457d80af07ae29fc2a882cb0ade1364271832f069a09dc5478519013e02d2079c00515b6040453d80a700b6049c434869303ad036654182cb14fe036454286cf146e15441fc834d12920c2c53d80050ed206740a483dd00262cf4032851b0a6621d40978a7709c607d43d382a9021a16141d482a116ce02a401c88d7101e251c01a81110f1e1e8c434866c81b329fc58e40b5861629fc0ce855102920d341ee82cb046a21d40288afb0a26083c1eb82770325029603881e48047) (q (ReplayFast.packedGroup 6 0x4240818cf1054e1bbc58b85cf00d62b046528a75052202440578aa906c6030c7538ea9093229f425089c3154210c461880bb0c32053a075cd070fea28bc53a8291015e0d8c06e8e950122030c5548ea71d520b2425089c3157d0396541813501ca1dec01d8a3715ea29ea072ca7f14f604d4541803b146e2a043b3842a81c729ec01d8135146e1d9c4cf40e189b20cdc07040d9807e00145408033001204ec44340d188421f5a061ca5f07e203ca048c5091c420a5c057836305aa1d5c099403f94ee29ec01f809114f600fc002803b026a131453b8b830ece186436d8a8105fa13bc3678825009616f456a80c90b2a1ba42c180eb01e207b4598874713b2108409783d1142621bc08d4091826a00ec540800503ee2e0c3b384ef0c5a0322025c03b150202ec02582cb104a13bc5c18767146e186436d800505fa024448b87e70c5a2cdc2ad83ff072e213417486630185024617d80e501c61bf2025ca83116e024201fca7b007604d42858e850ece180451b86db18360ddc6178a7711a2012c2f78cf100d611145408dd11c42329421582f1007e2a0c70682f30a120aac0bd8b17027200440f18d35023a0a44057833f027e15447228363026a1b6c0028a810076142c0ce8e850c3202ec2e18e9514be109c06881cb07561f9c06c413f94f61b6c5408139000a06745b840d98a0e036209cc13514f61b6c3b3803b150228dc2158e0d1c422a0c2848c1b06ee30bc53b88d1009617bc678806b088a1804652803f05e60aac0bd8b170a163a145c186191ba2001405d81530b7a154472285cf01ba3a544a487e70ab2141c09f870d1a6a034451781cb052204e20a9ca77007629ec09a80bb196e1b6c3b38a81146e10ac7068e211506142460d8377185e234402585ef19e201ac2228601194a00fc17982ab02f62c5c28582cb033a3a1430c800505fa3744390825117163a541b5874f034a0a44057833f0026278c722836314be109c06881cb075603640a7c7e70a0d04de2e7870d015e03441b18137039504ce71384f7026616f407a40f986be03ce06c80f30949031616980c50a762ddc231409d813a03e209fc7f90c46268209ec08b024504ee20f841d027502561658005006620d4203829505fa04d401d89950f06139c02f813d083e182c51b89810806025408a816c827b0d3c1a9830103e103d6565871101a203d411440d392c611b409f820f0766034a06bc19d0066221c11a841d01ae0c7209dc83514ad04e61d580af027104ce565871101a20c3407ac3ab01b203d4099883c826f04dc1d5413986c604de52f80d8826b2a040028a7b05fa106c00285870db504ce26d8e84821304242fd4101820217ea08ec2890eed046e4a481d6822f2a6c29f8210821f3744421409f8a12027a048ca830bbe286430c8945035e0242061c04104221b0c3dd4091900e02442cd40bb8176030a05bc0b3016d04261bb842f02050406055850505b103d67588b0681e73abc1d640d99d5e2c1a068ceb7077102fe55583e8816b13e41f440ad8c8e1bfa04fc6470e0500863f28a80803300640104007800e29ea04cc77506f900966788c1b194a08b467d802514f502463b387bf05810196167833280c728643b384ba80a728e43b380228097068c081403b80761b6c53d403b950a001406e8a80806f101c02f82fd066100a640385a112921102002c0051501001e2ec8230800b001436d8a7a800b00a40028261000e29ec52183030fc900d62868a76805329fc52180288063027416e4029805229fc0038a7b000a1da425f8a19084213043f2402994fe290c0148a8514fe001c53d80050ed228dc215402994fe00140148add041608240ce8536805329fc0038a7b000a1da40148a37085500a6002876914f6001c26f8a7f033a22dc50c82e7006215544db83570a56287c01480a48063006c53f4029808a2b9200fc5550035001e00386db14f5001e5218a7b0db6001400381ff04022b6c04f801f150600a42de825d042e0362014c007000a007c0ff82010c2600a45428b3d033a14cc541803114f618643f380be806300d453b4029898e104c4474007813e007c4618a7b118a001c53f862314b21fe446a86f102b2256a003ca7b013e007c01d8a77000a1da400388c5009616f400987e5083a260400d8b3d1ba204bc2888a591a6a3adc2858a390bd606744a48e451836101c0148a830a12341c1bb860107b236f41ac8e951d0a30c4706804500620dd46788103019608e467d8ac11276189c6e2809709f237642238963076a1f841c082c9086e099a014c2350ade184c02d886909d208bc0fa836b11e6084422b894709fa1e2c3c7866c800f383404f801f033a131c53d803b1a0e306c1bb860107b2230c4a480050ed236f454284df082615ac4d78d3502123adc029801b06b2186c2de84c1049e15042a3875d1426283c6e8895d19e2032c2818ac10c4e291c27c801f013e37447428a85082611dc26f8e971c8a38345418a7b1b7a1424173802d07a60244003893b0819007e5418a7b0052007c36d8035880e0b2c4a4800515b607fc10088351302184c07980d8803f29ec04f80630a163a143678a370db6341c60d83770c020f64014840715060b2c2848e211c8a383400287691b7a06740688e951d6e02d427484e709c6136408185ef04720b1400f85bd14b22cf40098d3503ea) (ReplayFast.packedGroup 6 0x10c7068e97012603b401480e7002a2a142708aef0826287416e803f10ce078427d81751251005665280111a6a1274742847719e200ea002ca8508260014016849d00221d9c00a8830805f155437088c309c2031c50e8085005e00cc094875d1732257c08f402f818e04ac03a8319042e047a016c0051472230c3b380110356013c0e985550a5a031c14d8a8100be2a142708043080e0b9c0258b0b005a0c9c25485f3104a0204536802e809f09e43b3800514722a140fe8a811186017c27080c7053606ac021840705ce012c083804f0aaa0914296854916160c9c37b84a9033602041a18484809f2a1427082e707a6017c0258407008615a417b884905ca220c0868411024e0d0c1cf82dc800b2a0454281ab0b8600440d5827b03a62a1400284af09d90016063829b15022a1402184e10912001450e803f010a0d2c13740059502031c14d8043150a138424480e708ee12741158dbd002206ac13d81d30aaa06140768601029a391468387670a12388474b80251c1a34d47428cf1078a0d6450e8085007e0d2c6e88b73162e173c0618363015e24fc5238ac1170a032c2828c3105d21a5c30c8005062e258433b89cd0a560f1a025ca8509c205bc03e847c807f01d416f403b9b7a18047228d070a12388412b83d906b2032c2818ac10c4e00ec58b8136807724fc6e88a46806700542608895022100a613d80c7035601fc1f6805911f20b1c2bf804900de132c10381f106c9009624e8a19002220c4063829b116a1d9c26088b70aaa2b3c43e852b105a10845408005950a2224173840700e2217401c86f6800700ec001854b0aaa009453d855116d2154c461804d0c1e23bc04c4003800a2a0400181ab16e1000e5408b3d000629ec027800515020bf401d850b098a00a4169802501ba04bc3b383d116d229540338c3114ee1b3c6e8833b1836040c1bb8cf1019628d44fa8d35054e1bbc0358ac10a223a547428cb70c0200fc706819d07d6218c5bf801302922e2c0258033083a138c0fa836b1a0e17ac183837b13020aa43a787f50a0e045c5b38e450f4e0194517846315860a4453a81b90fc2022c652877f1551000e53d804f000a2a0401d850b0052009406e812f0ece0f445b48a5500ce30c453b8dd10676306c081837719e2032c51a89f51a6a0a9c377806b1582144474a8e85196e180401f8e0d00060a0c41c85c105121ddc1488a75012a2aa4044892b1c8a022c7538ea91566128c540803f0052001400980330e5e07c409e4089804a00ec3678a81000a013c53d850b01ba374467882fd098a00a4097876707a22da452a80671862306c65b82830b82040c41c8289146a27d469a87770c0229dc04a8aa906ee032c0358ac114ea00fc706829106760a9c3778a131d2a3a144a4859d0112075c07b80ff02621a7c350808b05de39144eb83db01be100439b873b131613f43c2835b00b6182a04ac2831a6a306c16487e10096341a033ca130ece009401d8619104a13243c5878f0cb21a3443789d700cd022e04f85cf0eae172c061404f800a106c5408886807f29ec012803b007e152c2a88555116e2cfc51a8a19128a154c4be89b7125e1dd42ad403f94f600fc0128a19007628d40028389033a1c84315403f800a0e240ce82b9000900a653d802500762a0c2ef8029143222c401f85bd08c2154c4a288ad11ce233a01fca81007d012e06b8004807f2a0c00282fd14661172014c54b033a2bac5404025805229ec01d8135150200fc20380e5000a0bf436d850b146e00940fb876709ce131406889db079a0aa402f86cf09da1a14537840301c60b4c1268033018a007410d83b5009e27a41bf81230c32187c4e1894b011615ec10881d70b1e27fa014ca7b000a2a0417e803f01ca1b6c01284e703ee093404a4025804a1b6c53d402594f600fc0028a8101ca009409a8033099a1dec01d8a370c4629643fc826b0f661bcc37a82d307fe032446e852d042a10841c3872e804b29ec012860d150200fc072800505fa29fc01d81350a163a143b38601146e09cc7228d35183632dc08481030a120cec6e88e21033a10ac6788e0d01ba01ac1538e9515821bbc58b85cf00962a0401f840701ca001453f803b026a09cc2848e210ece28dc2158e0d1ba20cec69a8c1b196e04240818cf1054e1bbc58b806b15820094277860d052a03642de85470a8203ac08e80290ab60324310857d0c5a08cc08a8c3100c2170406980e10135012e68387f5145e29d414880eb012202bc2de8aa906c60fac5bf814900960b2406184e318622abc7538a7d0b8103ae540803f01ca001401d81350a163a141398e450b9e037474a84ef100e1d9c6e88291015e0d8c061894900523a9c75480c9138a270c31086e90b1a1742012ca81007e03940028a7f007604d42858e850ece180451b82731c8a34d460d8cb70212040c284833b1ba23884652842b0b7e33c4706806b054e2b043778b170b9e03ac540803f01ca001453f803b026a09cc69a8c1b196e040c6788ca50b7e03b406c85bd01e204740128cc9199630c43a98759017618645c1874f129203cc4be839702962dba079c76700761b3c51b818d025e0f440c581b713b2284c177886f149503c653f8a81007e0394002803b026a142c07680d90a82151c74a8e8504e639142848e210ece28dc2158e0d1ba20cec69a8c1b196e)))) (q (q (ReplayFast.packedGroup 6 0x138424481ab010a0c3c309819b02ea112c229844f08aa2224595878909d614ac27d800f048a008c48089ff03c218b457740438a3612dc2aa844b033611fc103852b04260ffc0114011801a2a144e38e85005e18040028c2f0a0a341c1ec80111a6a003454280dd1b7a0d6420984770a12391474b8a77093a0214187861302ea33c444480cb0a062b043138043001a2a1400f4043801e38340218113194a18b44a4861913fe10a2021c7f5145e01041cc81fd001a2a14270819b082605d44448523028e120c17383d3000a29dc0d588c310fe0c5402580568083388458b8097026d00be0068a85138e085400a800d150a0374017871d1306261c2d8402f810a0d4c3008005185e141468383d9002234d40068a8501ba36f41ac841309c2122423b85091c8a3a5c53b849d1d0a00bc710893900822a1400f4041801e383467880cb0a062b043138b170b9e030c1b180af127e3744523402f800a0ca453b4015801a2a1420982e7093a1d9c27081ab005e010400a8e85142e0e7429580a508fe112c25b4015801a0b2c017804100862a14209849d0ece13840d58a391526130c1ce85550a221f6c25c856f014a066c1c880148087001461780111a6a2a1424e8e4514ee010c542801e8087271c3b383e11c1a388430085051a0e0f6454280dd1b7a0d6423b85091d2e184c05282190f5633c41ff80cb0a062b043138b170b9e030c1b180af012e28bc3fa81130c5a3292020c00d150a271c0178039008a02340068a850826138424482e7093a1d9c0028a77035602140208e85142e0e742958a3908fe0e9446c844b08a6113c1da8b2b11c611e42aa89310306133c43b4041801a2a1406e8dbd0c02001461785051a0e0f640088d3506b200bc67880cb0a062b0431380450826138424484770a1212743b38e451d2e0104710893900860034542801e80870f847068b170b9e030c1b180af127e37445234041800a0ca453b402f85960034542841303fa0b9c24e876709c2004402085550a8e0f840178e85142e162428f8325111211fc39f848308a6113c2bc8b9104f20a2c0c2402f801a2a14026804f001a2a144e3849d0ece01042aa83e1005e003454284e1082612241a989390085013e30989c6809b00345428413035605d4147404b851612443ff40439c1a38843008005185e141468383d9002234d40068a8501ba36f41ac84770a12391474b849d19e2032c2818ac10c4e2c5c2e780c306c602bc49f8dd1148d01060068a8509c20b9c20983d3059607f40d5849d00221c7c25c82f705160a743ff8883021a0fd40208767011a0d4c439848d14320e72020c56f033611240d3402f801a2a1420981fd05ce12743b384e1000a29dc0d58011147217cc54984c3073a1554288871f09720bdc54c828b053a1b44086888908f600561cc843c801b0034540400f916e2ae2006c00d010e0b2c00a800f03fe05cc1c64019804a1dd42404015801a06ac04382cb0c261cbc2bc805d0c7500360028a7715460054540849d098a0fb40d584e705fa1c5c00680d10c1612b4097401599e21274002802f0aaa00646e88a811a0e30bc282860107b2004469a8dbd06b21d9c0128e0d0aa239142848e210a163a1453b861f0356032c2818ac10c4e2c5c2e787f5145e025c4218015015e08ac1b181c30a4200a200cc767185e29dc0898019194900fe3b38018802b1d9c0128e0d0a1238842858e85146e187c04b8843015e0d8c01484f71c4e1d5c19180bd07961adc00a8a0f0c0a079c74a4037904a234a017c1ab005e2dc4540402f805e1a54540402f9a0e001461785050c020f640088d351b7a0d642848e21093a142c0fe8e85146e1d9c53b81ab1c8a065474a8a811ba210ac16587e5167a0a640098e0d025e0f44187857903e2144450983cb10ca20cc3778cf1053a2c5c06585cf0a062b04523893f015e0d8c24b80c2803313bc00c402981ea0fbc74a847701f1009645b8af6802b142c2c88e8501850016063829b093a00440028831116a155400a8b69005207fc1008025150100a60178014804b184c3c140159502031c008829b116a139c02f81250086101c00a80a7106a0464132816c802b101c063829b008600a409284e70022024c13d8ca5000a009470681ab1a6a12742858e8515de070c16584c7002a078410780e705b633c401b803b1d2a15143b8403391862314026402f950212740028025005e2da42108a351186142c3b3852d1546031c14d86390356139c02f804306a20dd4165839b0762083c03e84c716260574212402f954606ac008855503a62a04063829b06a208741c9839b01dd00a6008802905362a041658087018e22d40ff8b12805b155451b876708b221f431485ed0f1e2792014ca810596001424e802d083e10843b38a3709de00bc27381ab0aaa2d5452a851b0ade02140148374805f00642018375005d00b614d80c7000a2a0424e8767080e13bc016801906a202a43b381d501320322017c6a507fd00663168018805b06ac5408005018e00442aa8b5514aa074c17c802901fa0872014c22b0ece13bc316853108be02ec4128397041a199433888d3109a010414288470b3e171200cc531019100565598885017618e2002c49d00222a1454088310ece0014209802e800b00145408025035609ec0638011053622d454284e100be00643b388310aaa) (q (ReplayFast.packedGroup 6 0x22540ce84df143e0b9c23b81fd1d0a36f40028cb70c02341c0058359000230c408080ab04722b043138039018e00dc74b87671c8a08dc02a82a10076013c6e88842800300e42038029150a0b9c01b8e970ece067413d86011a0e007c6de8005196e131c2098b6d000e133c678825f0a0600043fa8a2f1582003c7068a8509be287c2638cb70c02341c00583590c4e08dc6e8803e800f0674263841316da003c70684df143e11dc4128dbd0c02341c005835905ce14247108e451d0a225401d800719e2097a003c5031582189c58b802306c602bc49f8dd1148d00063b38cb712922e0c17480010d5219ec003809d0b722e4c12b8ca50d661fec2cc4039807200a4542819d098e104c5b683a2807336f40028cb70c02341c0058c2f020202ac11c82c51a6a2b043138a77003e00a4542819d098e104c5b6800f1c1a137c50f803704f6010401c8cf10fea28bc6e8803e808314246de8005196e1804683800b185e04040558239058a34d4560862714ee007c0148a85033a131c2098b6d001e383423b80371d2e39147428041145e33c43fa403f8a12388458b8825150a0b9c26f8e971c8a210c0228091064600ec00e8b7a80771d9c6f28ae30632098c2d681808073374452340379502152c0ce8aea80532a046de8005196e1804683800b003e00a42558ca504ae1b3c51b87671036054403385bb0f8a22742dc8b930bf608e4162805f0a1622142da80c7098e07f40128e0d1d0a067413d8e450596049401b8407024a0b2c3b38a370b761f1444e85b50956188c06384c7033a09ec29885e900ca264c13082550a920e3408c8b1300ee01b45cf855c806f30c4539898f05e6189c01b854704c209542a4838d09fe0484589860b00da15740968495084900de284801b1d2a33c43b1804080532a046de8005196e1804683800b1a6a0d6403380c70ece007c02f80251c1a142c7428a370d9e06742848e45080e00e42a3802900ce017c28581fd0ece007c0128e0d1d0a00fc30f80370176117c2f48ca50d6e1f1405480530076131c0ce841316da0ba201dce9519e200ea014cc310156040411c8ac10c4e01ac01481510f820a844a380a90cea33c408c87f5156628bc0208e9509be287c209831b112a0b7a014c767000a1b3c51b8067018e101c0358509003e017c0128e0d1c4236f465b86011a0e002c1ac8c31020202ac11c8ac10c4e2c5c28585f51ba23a1472285cf0a123884523893f015e0d8c01484f71c4e1d5c4218a2f19e21fd201cc067024a017c2858dbd000a32dc3008d07001634d41ac80c703fa1d9c00f80251c1a3a1451b86cf033a09ec2848e45003600e405d861f0d6e017c00f803f194a2a043b380251c1a142c7428a37033a1f8c00d8b3d1d2a27744ed8cf10076221421b808f0b5500e65b38543102227ac11a8e951862054414f87c519e200e4055810100a61fd411c805880d7227425981fa80b30bcc517805880cf017c28584c703fa1d9c00f80251c1a3a140ce8005196e1804683800b0a1238846de8e4514ee30bc30f80370176117c54085310156040435b87c501520b2c11c82c500ce33c43fa406780ce0bcc69a825b0c4e188c58b8dd1148e24fc057836300ca151c13086d300a6008c74a84df143e104c1878613071a05841594067996e1804683800b020202ac11c82c50d6e0094706850b1d0a14247108e451582189c58b85cf145e025c0578363005213dc71387571ba2210a029cea71d521264442849f011e0ed402980c102862a3a032ca370ece2cf40268b270f162e7202fc54b033a2bac54040559b7a3a5c5428a770a12007c7228e8508ee104c0208a811c1a101c26f82e7133e07ec1e9852b00ba120c24380550785011654284130ece133c3598e970a123884722862d041a2a046e885a905ce210c7068045015a0242029c08f0792014a02eca8509be0caa02cc6270081007e540801f00b22a1420985bd0fc901662de850b1502106c3f2405780862a02029c145018100be01780aa803f155400f8a19009a2a02027ce21052e02fc0118363015e0f7c7058aa4809b290c00687e48097122c3338156808b2a1426f8825008a1adc57187f10a5620a2022ca850302199c295848b08fd007e540801f0aaa0024021c27b033a1f940098513083a15e2017c1d91861007e5408a43150206746de8005196e1804683800b14b234d41ac855516aa293c52a801f005e30c408080ab04722b043138a77018e2a143678a371d2a2a0c3b38e0d1d0a391413d8b6713d633c442781510f8a1fd435b889d145e221404b8237021e022a017ce95150a1d9c7068a831d0a001430f8aa308be02ec01b86b701521f1426387e5167a00342888cf100862a143b38037050a1f0c2988825146e13bc59b802f0ac2156c42686f90e02275c39580fb0e99010e652803b1d4e221421b8439011e0ed40608b6b117d00be277855b0ece209459b80370e8a0f02011c5cf0185005601287730031001600286951501003621084130a29001624e8767000a2a0c50c88b7001a1554416887d004a10842958a85150222240ba8995010a184c0078374801b0014541849d14320654542812f08421f945404005800a05345404005801a00140348a80800b001454040119186014a002c00d150a0b9c24e876709c2001453b81ab08260b2c00a802f002225e40218a850826) (ReplayFast.packedGroup 5 0x45418017116e007c50c880308421d9c4cf852b004a2a1400484df1b7a34d40028cb70c02341c00583591c1639140ce84c7143e2db44b5800f004230c4055810104722b043138007145e33c43fa4007833a09ec5428e971c4236f404b80b51502001c00d82e700ba0d8c2a385411052204c02583be80432a0c4a08311099e25e407484e4802f005c5428001150622dc2a58941003e067411386330dae082410585371501005e00f80011506092c2a58b3d1501002600f800115062bb40314001803e000446180170ede00840138a3516462b3c4be897b0c6a2a0400484510b76206c3c3878b0fe5009e54280210002005c3b7801f169e06742638b6d07c500865408a42802f005c000801f00662a045214017802e01a454040178002007c10b80050002230c54284c7003e1d9c209819d16da00bc23b8a390a5a34d46de8a77018e005c00880211502374401387bf0eb62c244a34027996e17ec11c8ac1148e018c70680111d0a1804683800b06b2189c2f58e971c8a1adc49f808b108628bc67887f4804304ac094856c802f152c01040018002005c0048a80802f2a0400b800114ee029c14a80c7006a13fc165883501fa061200bca810052005c0008087003e0b2c0d88027016602e410c84ef12fa1b2c40486130e5e15e401e80510bc609ec2638043038e06fc4368547016e01840fe89a903c2131c2d288250a222c843cd8901041e0f9c21f856700e614640ee4027805a007c01480170076000401c827b010e0b2c0d889a907fe084c397860b106a0e340b0815f004e078401b403b880628da01cc01f0c5a0ffc018c6190bfe00c4307402d805a18b413d8001010e0b2c0d882130e5e05840138421106a057c0f0828f002e25ec43b801f016200dc4d485fe806f00041128223074900b600b802900020ffc021802c8063252404c85d3100e16840a0402983520002011c6bd13a213bc3168971142e0ffc5678a0b0eea1d043aa885311e1005e54080690003000454040079d0a11dc011400180522a14000819d098e104c5b683a28003001469a8001186202ac3008d07000e28bc67887f4800f09ec0148a850072006c2a3801f0ece001c00b85091b7a001465b86011a0e002c69a8359000230c408080ab04722b043138e21006e0674263841316da25242ab8031116e231c42540319c1a2c5c11b81fd150a0b9c26f8e971c8a00ec0488dd11085005e2038a85002e28ec27d803080772a1420983d306920c8c073834505ca219c03d8079051a0aea018ca850826101c17384df105200c442e4007800a34d40008c31015618046838007145e33c43fa400780522a1400d85470826))) (q (ReplayFast.packedGroup 4 0x6650b800105fa0fb43b3850b0b12004c1928a850a560234173810b0d5e00ac5134017800201fc30c89490ab2085c17e854f142e084c37180510e8201840f0839d064a14ac412850b12ea113200aca8100020374540800d0002001417e819d099a09ec004800b0a8e150400885bd1666008c542401180920fb40078199003a023c1238143021500360008a8105fa002c2a08547166616f40ce84cd009209ec00283ed14ee132c006800f0a9e142c008858900262a1429580a30dd9004e285860b01b5003e169819906f2058c0e481ef01060afc19a400b833a00042668049000a0fb454082fd0ad22dfc026801303321074166831f077a244a004c8b7143200040048a8101ba290c542804d0b7a0052004ca7700122a02002c00f000a209454185a90ece22dc50c8001098a2a0417e80dd150a28dc36780bb10fa2cb43c2800b0209003e5408a771506002650c800101ba2a1400485bd0099002606380010ece092c01284210011003602d86e28017241403940098a960e52003c16513e500060038001150622dc50c801f15020024587800d150a137c00580850fae131a005c007074500265408a42800f00045418009116e001c4a0801f150201a401287690ee61dd400c855b14ee03543ca8295117603f40c24009800e152c02b40079502) (q (ReplayFast.packedGroup 3 0x1d9c51b8b3d116e28645218a04800b0004540830b0aa22a140504001801200143b78a5900022a0417e800b000200240028a5909561334003819d04f601fc0248a8105fa1dbc1f686230ff21ecc37a83ff0b4e06645678379011e1532005ca83004a092c2108586800f0024002800109de001c3c0400980022a1406e8a80800b001400585bd1666151c2a08a810012000426680cd019e031c53b800f05fa004a004c00115020014005800d002a09ec02484cd033a01fc0e082fd0012151c2a080110a9e2ccc2de8217002e0062007c00105fa0674266804904f60fb400782d3008e007404781e10e5e0e1410c8031032d) (ReplayFast.packedGroup 0 0x29ec36d800100061b6a000ca810002053454180050aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008006000008080002000000000000820008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008006000008080002000000000000820008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008006000008080002000000000000820008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 101, 107, 157, 175, 183, 205, 206, 219, 234, 243] 0x8040008006000008080002000000000000820008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
