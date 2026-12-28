import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b21842c857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f861) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f80e)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe61ac31823) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b897)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe2dbe37a)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xc217c2b81f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb4d62234)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12b8a6)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232462889)) (.fork (leaf 0x1b61ec2d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1922a444809) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1d432855) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe619c32863) (leaf 0x134838))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4b817) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0xf61d439853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdc5b1360)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21a433865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x20238460881)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21642a819) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x15222414809)) (.fork (leaf 0x14624c41803) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0xea1b434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac568ab)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe5dc4250)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2644b893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xde19c2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd8daa248)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ce1bc33827) (leaf 0x126645274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb8d6a236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1021e43a839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0xc21742681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x15e27c4888f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd0d9a244)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf21dc33837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a8a4)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b857)) (.fork (leaf 0xe619431823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb824c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21a433829) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x5b036)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b21e42c857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c861) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c718a7)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758723e)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c578a7)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe45c124e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba35469855)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa25449815) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124818)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1dc33863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10210418821) (leaf 0xb6d66234)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x112a23)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d636c6584b)) (.fork (leaf 0xba16c2a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfa1b43584d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ca1d432825) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac728e3)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe61ac32863) (leaf 0x110619430))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61d439853) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12689c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbfd782ee)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x87)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x15224444809) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61ec3584b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ea1d439865) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe6dc638a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021842e851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba15426845)) (.fork (leaf 0x16e27c4b893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1121ed)) (.fork (leaf 0x1021c437831) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdb5af24a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128649276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbbd702de)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf5de4258)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224447889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd2d9e33a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xee5d5254)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3646b857)) (.fork (leaf 0xe619c31843) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e440879)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61cc31853) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12781e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da39471865)) (.fork (leaf 0xf21a432849) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b21642b849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x11620c05803)) (.fork (leaf 0x2022043e879) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da39462865)) (.fork (leaf 0x1d61b435863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc658523e)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda19431825) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2d4568a5)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe35bf37c)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1bc33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb5d64234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xee19c2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1541a815)) (.fork (leaf 0x13623445883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3284d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1b432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xea1942a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xce19431823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1e61d439863) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb2362)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xd219c32849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11d88a)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x85)) (.fork (leaf 0xfe1ec3983b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18628c41803) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d61ec35863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1b434865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe65c5388)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x1be17c2781f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd9dac248)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b846))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb9d6c236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021e42c839) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf4de2258)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xba1542681d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d638c658ab)) (.fork (leaf 0x1da1b43284d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xed5d3254)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c63857)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee1cc33863)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1e61ec39853) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21a432829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf03de)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21642a819) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12222408809)) (.fork (leaf 0x14622c41803) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca19431845) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622bc568ab)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21d439865) (leaf 0x14585a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x128820)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde1ac2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd7da8248)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1bc33847) (leaf 0x125643484))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb7d68236)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1021e43a869) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x13e2444788b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3ac6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba13425845) (leaf 0x122814)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac738e3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf21dc39837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeb5cf252)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd619431823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61ec3b873) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b724c)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x4f01e)) (.fork (leaf 0xf61cc3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232463889)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1ca1a432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdbdb035e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023fc60881)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ba1742681d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1a626c49883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda17426845) (leaf 0x123896)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1bc34867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11a804)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeedd63aa)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1c61cc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc4087f)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61cc29833) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe25bd24e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d21a432849) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4581300)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2402803004003004)) (.fork (leaf 0x2022043f87d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12f82e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21642b849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043f841) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3182b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f88e)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1b432863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be36c4f89b)) (leaf 0x17e27c4d897))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe35bf24e)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xc217c2781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2644a893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xe21bc2782f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce1a433827) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b234464889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda19422825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1d432835) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xce19431843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c2b847)) (.fork (leaf 0x13225c4a889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61ec3a873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdcdb224a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433865) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x19222424809)) (.fork (leaf 0x18624c41803) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a859)) (.fork (leaf 0xda1a432825) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac578ab)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1d439855) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5250)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e27c4c897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1de1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd95ab248)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023846e8d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb956b236)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021e434839) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf45e1258)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x15e27c4788b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xda1942682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd159b244)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xecdd2254)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xea1cc32863)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61cc29833) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21a432849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b819) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x18620c21803)) (.fork (leaf 0x12622c41803) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c71867)) (.fork (leaf 0x1d61b43582b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c1380)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124898)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x125643274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xba16c2681d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x13e25c0f817)) (.fork (leaf 0x15a2444688b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcf597242)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ca19422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xd619431843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b22844c889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1e61d439833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a433849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc05792f0)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x4e01c)) (.fork (leaf 0xf61cc3585b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b617c2d84b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19224444809) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xd219422825) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xea1cc2a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c7250)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021842c851) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xda19426845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021c428831) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdbdb024a)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023fc70881)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12d82a)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1742681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x16625449883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21bc35867) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x123816)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1a433863) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee5d53a8)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe619c31823) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f44087d)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e61cc31833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12789e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea39471865)) (.fork (leaf 0x1d21e434865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x610a212422843084)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045e8b1)) (.fork (leaf 0xf21642b819) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c871) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61ec3686b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc6d8623e)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea19431845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17e2dc578a7)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe3dc037e)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde19c31827) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb6565234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c6588b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19626c45883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b47586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ca1d432845) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ea1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1c619c32863) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1422644a889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xea1cc29833) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xd219c32829) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbf57723a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x13224444809) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235464859)) (.fork (leaf 0xea1a432845) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xea1cc32835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021842e859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021c437869) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12581a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba56d236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x12223c46889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeddd4254)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0xd619c31823) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61ec39833) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d21c434865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x79072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x130830))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1322240c809)) (.fork (leaf 0x18622c41803) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21d439835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xbe15c2781f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e2644b893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd85a9248)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1021e43a859) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2444788b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3ac718cb)) (.fork (leaf 0xe21b43282d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x122894)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf21dc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a824)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be3646b897)) (.fork (leaf 0xe619431843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xf61cc31853) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdf5b736c)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21a433849) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc157b2f4)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x5602c)) (.fork (leaf 0xf61cc2d83b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232462889)) (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x19226444809) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21b435865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ca1a432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd619c32863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbd5732e4)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c470881)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf75e725a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1a62cc49883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1a433827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4561234)) (leaf 0x3483905a0ac15029442024))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1dc33857) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12b826)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63857)) (.fork (leaf 0xe61ac31843) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe2dbe24e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d21a432829) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x640a813024043084)) (.fork (leaf 0x2022043f879) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x236046864d13e9155e25784b701a61394175455593e226f43ce454b86061dbc35986aa8a8f05042694541851e079c140452386061acc37586aa8a37076c14145198506294413f451787f20fd417545158fc21f8c501451393d6022414780ca8a2323b447782e08a0f17b40fc817904f51416230858a89ff11cc27ec5bb0afd13e646288c9140512f644384bc89e7230445f8a02898f0ecc1da82d8898b0afc43184bd91160bf225dc9270e6d128e4f885bb013208ca250c6cd11de1aaa245c73d15121cda244c64d13d6033c243c0ed01de0baa242c9f10b7a02741194483905a20c417044778afe11d61d883af05b108f64f8823d147a08e215fc9f510be0afc431446793d610d403f80c688b71b2c2dd89f088b30e941d182d888af0dc41bb82ea88ab39847384385870a330a224c3851981111e1c28cbe88730e1465e442f870a32ea191c32317b110b61918bd688530c8c5ea442786462f4a211c32317a10cae1958bca88430cac5e4441f86562f1a20ec32b178910561958bc286670ccc5d643e386662eaa1f0c33317510f661998ba687af0ccc5d2438187022d4a1e0c38116a10efe1c08b4e877b0e045a64335866a2cd21a7c34f16490eee1a78b2286f70dec58b432f86f62c52194cb0706520cbc57c43b986522bd21dbc9e50d7d0eb64f6809f0757113c07043a78d921cea1d0c9f30a8a0be41b1439f800e1f843de880a80a7014c02787fb0d1d0e7605782d8872b0c0432388370c810e4e07189ec870b32dc0008cb8870727b44f9804906d6017c071437d93da038402080e4867723c447982e0866f0d0402d83488147198405189f086672e841818ba286572efc5e081438da6050c4f84327975e28d45d8416b97b62f740b586e713dd0c8e5e68307179d002e5ab800b06fe0e045c48323168a2d4c5b1800b17162da45b9432396f62de459d8a2b1679002e1c1838507022d541bf8b4706fa2ce41a78b2b06760c9c1958333066e0c8c0058e6f1cda2aea005c00b15910c8e1918ad6866f0cdc570433386662bba195c32b15fd0c9e1938b0e86770cec58e438596ae2d9a1c1cb6916ed0ca61948ae305fe2b92194c32915cd0e065a4830516950dfe19a837d166d0cd61bf8381066a0cbc1948b0916162c0c57b8af915e62b9c1068ae487030dec58c437f869e2c9a1bec37d06f60cec58d437d869e2ca21bdcb1100062c4a1a7cb1f06022c8219dc327066a2c32193c32b064e2bf2195c33306562bb2199c33706662b7a19bc337067639b47358ab88677002c563433786462b5219ac327065e2bea193c32b064e2baa195c33306562b72199c333066a39ac7348ab6866b002c562433386462b4a197c32706522ba2193c32b064e2b6a195c32b065e39a47338ab4865f002c561432b86462b42194c32715b20ca41958e651cc62ac2195c00b157d0ca61918acc864f0c9c1948e671cca2aca194c00b15810c9e567832393ce2b2a005c9e3157900260048a7d00150c3e0048a7b00150c360048a7900150c2e0048a7700150c260048a6d0015001e0048a57001500160028a13000d0c1e0028a11000d0c160028a0f000d000e0028a0d000d00060008a0b00050c0e0008a0900050c060008a0700050bfe0008a0500050bf64f489e513fd0bae4f389e313f90b864f289e913f50b664f189e713f10b4e00589df00110b464e9800a859f273400542cd92d6002a164c96900150b1e46a800a858b234c00542c391a2002a160c823000d0afe4108006856f207c00342ab903a001a151c80900150a7e403800a85371b6400342758dae001a139c6d5000d09be354800284d719ac00342698cd2001a133c667000d094e3328006846b198c003422f8c7e000a116c63b000508a631c8006842b189c00142118c4a000a106c623000508060038621000907fe003861f000907f6003861b000907260038617000906e60018615000106de0018613000106ce0018611000106c6001860f000106be001860d000106b6001860b000106ae00486090015069600486070015068e00486050015068600486030015067e00486010015063e00485ff0015062e00485fd001505f62fc800882ef17d400441718baa00220abc5d3001105562e8800882a71164004415188ae00220a7c30f00090536186800482970c2c0024149861200120a3c307000905161828004822b0c04002411385fa0012088c2d30001043e1648008821b0b1c004410b858a0022084c2c300110376160800881b7055c00240d782aa001206ac1530009034e0a88004818b053c00240bb829a001205bc14b000902d60a480048167051c00240b1828a0012057c113000102b608680008157042c00040a982120002053c0b70009029605a8004810f02cc002407b8162001203cc0af000901ce056800480e302ac002406f81520012035c0a7000901a6052800480cf01cc000406580e20002031c06f00010186035800480bf01a4002405d80ce001202dc065000901660308004808f017c002404380ba0012020c05b000900ae02c8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf1e1e389f4879b0f344fa43098612117236ec3070db921161808074819f033c4f540c7818e27aa064c0c913d5033606689ea907b0bfc0164311800a0c420acc30702b11576185855c8337066c4f7483b832a27ba036c00300d906460c889ee833306644f746ab86061aaa11bc23713e108e611c89f08597001c165423b847627c21b2c36513e51c7e38f89ee8e331c644f747218e4227ba419c30f13a90db61b689f286c70d8c4f9469580122762070c0e113d91a4e34a89ec8d230c04320468f8d1e27b22fdc69113d913be34989ec89d700242fd43e189d613bc50043bf8486097c2fa437b87c20efc5cb8b99171e2e345b489eb01ea2de45bf8b6d16ae0dea1dfc3bf16d22db45ab837a9047076c15782848327064c4f748218b8a050419a481f981e1d24608481d88da0b62072c0e513d90e9e3a083a69013122c139874505f9201e44888991405200e02f82ea8e4f1c9c58245998b3238d23ffc5991c650efe1df8b848e1b1c3459846d98db22cfa3fcc95b12891fce01d806106851fa618a89f28fc327c404f82bd0dcd1f7e70785531c211f6e10d8a37043d1f3e2a7853f14010de669483791a551f1e63087b318c51ef66bc888d1af51ed663087b518c51ea61a0814506851e9e3ab81d705fa1e7600282ea8f3732741598c9a8f3331bc6388c6118c631545298c4c8f2f224c50147938f3a27c23c7c0c713d51e1e17c84dc8f0b0d2450b83448f0327c411d86e709b601bc163477f827e1fbc4f8476d9336267c4fa82e7095d1d4627988b88e6b0b9c2d284ae8e6322244428a028de30b8c27284b28c9b1934375c9eb019e285c065455593e2197c2aa41618a9a058428e42bb8dd61bc417042b385660aec4f8880313d91cbe149827c8e5b0a4c13e872b83f607e416c47298da21cca380c12d0431103e207888d13e918a631a836986d227ca1bfc6ff0e020b8219ac5510d2d0cce17f862886571bec37a82e0864f20dc41982e081d327b41c98a2901d10c8e45b8aa11165002e193872906460cac1a78bbd0666002c5ab833516be2da45b8400b96d20dfc5b98b8700162e7a394c16b17cd0c9e5fd8bf90e522fa41938bea8e530d3c5dc8421085a0f8e0b58be4869f0f8c39483bf170e0d3c1bf8b748e532e741df8b8316f22dec5cd8b8f145e2e321dfc34f16d22dc21bdc32916b50d3e194833516c10ca61df87290e560d3c1bd872706511cae3868b328e531b645a047278e4e27b4581863516011c9e580805716051c96654800719551c8e671800519c91c76678882919e51c6e6d484511b551c4e70285351c0d166671885991c5d0f06728830f1ca50e0672c80091cb50dfe19a8b6507021b641bf8b44866b0f04389870d06691c4e36c8b428e1b2cb44f5808b165d0bee66b82fb19a91bb604189ea8dcf08cc4f846db98c2099463146d99676028459e45b193e21b443f785b08103020403a432585e60c9416a46d78d921ce236ac953127d13de6f584f71bd91b4e0a180a10f3208ca135c9f50d7e2a8c432425393da094c13586908d7f21744fa439183b22802139c73304e61cda1c5c39107160baa35ec7fb0d961cca35ac9f1047608cc04b82eb049e092c50046a99af235ec1fd889b13e91a9e0eb81908d4b24fc54989468d4327b433b87f50d1d1a664f9845705d601242d1411587ca04541f5445b8286116c366869785f2134a335c8df11c20b8219bc9f3089e013c1b1414d86920cdc25b84af029a034c17545298a4214a450046698fae1f6c4f589ef0ccf00f40644665807a27ba168c13f0465077e0ef8074858f139427382ea85470b1c15182d11405198e4f9845106d91986002817102ae0c42324c9f510c62a7c432463f88ae0d0a31ec05106d118ee13e828514aa1f4231cc85f13e918de2ca84690b1518be121823a8c5b08cc11c80b50c57091417546278112031a312c897113a0bf2311c45706d518863a88a0284330864510821c8c3f139c09384b28c3b139c09384b48c37057428c46198e16065c52081908acf159c2b0827a8c2f0be44f9461593d6000c01b82fd019e032451182be8c270bc427284dd1476135a2dfc3970b7d015e02b89f28c2302cc17545a7908e169a017c02f13d5183e39d8a7f0e71183647588e905c10d9e1b389f28c173054615460998c2092463140e781ce27b2303c86713e9174e4f887fb0cb21dec2e9460589f62802301ce190616386a300ca4f04f9173615685cc87f735e41fd8d7a8bff03a44f645fd8ff61ffc1c940e3872e160a051c9ed144e038a050c0a1014627b22fccd4d1ac117de6da83091b6d17c671d85f08beb1e9c4f845d78bae39122f8c5d71c850f261e489f488a311444f945eb8dbe1b342a545e9936626a450143cb88c20f2a2f3c9b30ff227622f1c6ef1289174e2e989f08b7f16542c143cb8b7616fa1e4c3c914ba0f2a2efc6e10fce17763a1873a8bb31d0c3a38a028a3f0c2c28f453b9bd613a46f6451f8a3e138429d855c8baf38fc1868e408bab1dfc3be82e08ba726ec368879c8ba31dec3bc82e08b9f1bbc4a245cd83e609ea2e5c6e5129117264f887a7153a1e7a2e0c733151a1cd22dfc1e10b7d131626289f48b7f165c2c345b389b2298c26d45b193e21ddc4dd879c8b4f211417045a393e60dac530836686d70dac4f945a1861a175a2adc2b50505156618c831305b1) (ReplayFast.packedGroup 6 0x275e3d782fc8dc71b7c37182e093ab30fc62a48698c9621a24e9c27b14820a024e8c9f10d8e1eb43d249cf8cb61a424e6c6e50dfa1cbc4f749cb85160a9414049c9846e28e411c49bf85c2261c19949b58fae267e37087d0933b27ac01b8103019126564f7883b1466066a4c8c9f505ca0fd41e64989820e041450049878dee1bcc170416582ca0b622f4c48b0e8e1d0c2f4446388ca118c16c4985823e04f422e4983823e056c22e49818686296c1a3492193e2091404b8236923f1f5c37787d0903b247c49082fc88d711ac40e462793d60a74313497985ee21324b8c9eb053a01f406342df85be21324b7c2dd05b2048423881f512db04ec22e496b88f611e416c496993de14cc0958191147e064a4b2c1bf03860baa4adc0890789255617385330681250e04e81df80fa077a49dc9ef053a047c0c948e58cde1a42471c8e311ca0b8249cc827116510de461843713e916be27185af09b924de2e2813f09a524ce17582c702661362498cdcf1bc1111e6e28da1088d22a66be8d8e914f0bec6b748a59aaa35ba451cd551ad122866978d449133340c68c47259a06347a38ec7250e3922466338c7a9103319c640487f8c06314243dcc3b18a11e9e61d8c568847108c615416b82d6301a3cdcbef180d1c8e0b58c00885f2fbc600441f877a22a46bf43bd85f6229c6b542fb85f622946ab42fb85f6228c6a342fb85f61e6c69842fb85f61c8c68d42fb85f60ef420f842f19990bee17d8d04877b1e9c1de88a119251e9e389889918f91c4e360889118d11b06301888118a5180e301887f1879180e211887b1859108e20a8423182d10560b58415180505ae1eb816b17e100b6007800d05fe013c2ac802c80eb0c0403f81f100e911563a781cf0f4d0ee64e486c086530ca45bf83b90e262e521ebc32907ae11545c045998c061662393c7270b3122be39388ae9257379c6fb49279bd237d2491cde71be9246e6e58dda9233372c6ec49179b321b62487cd751b1524266bb8d8891ff35d46c448f59a9a358a477cd251a7523b66938d3c91b710e46874385990e0e1246acc890709234e62f8c7291a3317463948cf98be31d2005c00b184522f60058c20865322f41948b5c917b2d645b743819c920e02216ce47070110867248e4c87c7391c726434f869e302a1ddc34f1811002e1a7800b18190dee1dd8bf2869f22f41f1842d08420dec1a78bba917b0eec5fb48b187762fd21c0ce4b0701175e71e85d68b3338b42cc48af9c5616623ffce290ffd22b671387fe8c07380c30147279c02180a38dcdfd0e4d1c366fd870c8db3369c36c44499b4a11222fbcda30bee1c6c6d745f78bee36ea454cd67114f354c452cd43114734b43cdcd170e470bec680443999a610e2214ccd10851109e66784268e3b332c20f42fb885e1c743918cc905f63362391c72319cd1c7638e8cf4870b32641c2441d992e10721eccc9507b11c9664883bc885f22842178725191e1e6c64f47258e4a32b2450cc7911333194448cc4f110330e443fcc2910f7304c211cbff082b05ac5f643d797260ee20b5c71302d6108c20a8bb317220f5a0b5c16b17bd1c4e5be845596b22daa197caf3065d0f06578832e870311541c083c11cad0e061c08e5e88ab115438983c11ca91c4e1c08e5c8c07180c70b87131c19180e3018e208e4f1c9c70a87131c151c9e3018e1e8e1b1c3470987131c111c363018e1c8db31b6438d8db28db317dc6df444988921c6c6d844498bee36f2223c4470e3636b2223c5f71b7110e621c844705f63382223c72319dd10e638e8cfc885310a421c82fb19bd10e63918cec88531c7467d4427884e10a417d8cdc88531c8c67544278e3a33e220fc41f084e0bec66d44278e4633a220fc71d19ed0e161c2841f0f36329a20fc72519691076224841d0f36329220ec72519650f6622383d90f36328a1ecc72519610ef621c83bd0f3632821dec725195d0eee1dd842906f62edc20f43bb82d62f8a1dcc3b9084e10741ec8bb4877305ac5f0432f877a1b6438683bb065e0ee4393487391ca1adc3b786aa90c7367c6ce88631b3a10dc6cf4863918627d20bfc17f0302035431f46219112221431084bc8c5b18b44f844778b7211da3cbc5bd08ed1aa66bc8d7b0d521e5a322c1690e5d10f621a89f5087a20ac43146418602191432046d78e821b5a433c30100fa01d23c3c5b90f0d21964a2855313e50c960008324822f0c0c2328121022d1db6180809900e916fe4cc876c8b130e5c2ca85bf14a21622353c9ef00761a9a30bc96112ca185c26e462f8602027403a41df8602077a2f3c9f1026a18ba16ac00105ba118c16a44d1860605bc09e8116801300242f344cf929a256c4a1423393e2133c26882328a370a3c28d44a186061282430c74f039e2e3c5c6869f0f4e03f44f5485f87d6298c1f640818602026c1cc81e50101217633c87690729029603580a507d1216e1f78a2907d1216645a8a831175065e13e8a43050106564f781951462065a42bc58914a2160a051c0a301cd17ae47785ea81730c1405c47a58f4a27c23d0c7a113e11e8e3d189f08f3f1e7c4f8480b800e202a1e2c3c513e92036000880c90ab0c2c4b645f3861a272a187c30f0be5032e06589ea8cdb0c14336485390ca27d2428c86113e9213600082d49093218c4fa445d8606045a1e1c3c313e9))) (q (ReplayFast.packedGroup 6 0x1e82590c4e70272136a58fc83f05c220944594b1d93da0abc0724b1b82c6059c16c40cb819627aa58cc961065624f207dc9d901f60404163414b82960baa58bc2c7162b085c03c821c962727c462587c718aa31aa1ebc9eb16d20f5a0e1c03703860672315c2430c552c462cd858a961f1d04363873a961b25744b1873090870a3c4f5483f907e210c1704b0b9086197434843a387460b6c1898090961305ec006832100662c02583c03306810f8607880f307c2121a582c0c101861ea4243479998e21e646258c5496070e5c2de863694bf27cc1b48a5f06cd2c0641e82d895ff28944ff82fc85a327c42e282d095fb047c0ce46059bd637b427b86048f7f31843df8c6295f727bc149883a95f310242d0463f8a4a18fa0eac1d103aa2802422c09b10892bde2188a008fe71ea43f982ea95eb2acc6ea485b85f2216a579c13f09b52bc633d867905c12bbe4de898a94470fac52f83e8878f27d41e68a23078d0b9617282ea95db10dc45a40a38092028a575c4570689022e04589ea95d3198c45c4ae78ed6266c4c54ae5800610141754ae3807a064a31fc3170c7d05460a88a0095c304f42694adf807228822d8c0a1013e16c256ec123042d2b6e22e84bf09692b66173814c944f27c411d8a27046d2b5e14e821695ab048c2574ad3809227b240dc81910361372568c03905d52b3e2d3898a87270e4c0674a0585661e9246cc8d91372262a1c9c677140a27aa035c39300d60382566cacb06fa045417549cf8ce2273a565c9ed01da02540724ac9818e01cc06441d7981e30440e781d705d52b1e227809f07c902ee0c980bb1075031610b80c504352b160a186d109ad2b0e07880f31401046e08d8ac18266117255fc14f05d52af63fa89b49507139417184ac94cf27bc0958a57806a245e0b381928413082410284ae87af0ca41eb8a3116f11f7e4fa80891506169453383c48e47166c1e24413886e114420988ba88470c1c17e432f94aa2ff44f5832f16d21c8c3058a4108451c9e3ef872690c7218c48b444794ae218c223470d8fbe1c322fbc8630bed22c652a88b08e3b27e438e442793f2109a389ca55149e1c4c640442993f210a246dc9f911b50eee52a83ba86f729541bd416b949e29540b5434f94aa0d3a17dca4f13f2295417d8d6890ff2954527887e8d83295452786c0877b293c4fc8a5507792aee5278a550e452ae65278a550e2631ea55bca55149e108a20aca55149e10521ebca55149e0f5a194ca55149e0ca2301ca55149e180c62b48a794aa27e452788a6915f1f7c45745998fbe166238dc7df0e35246e52b891a9233295c48c444990c6112236cc8631b361b6255aca571b8d2ace52b8dc8956327ac0778037019d2abe09f845c95570abc28d450b8a1614d44a04aa78ce2211c45942f785ee0f920b9c16f02e60b62551c2eb058e0b8c2584a9f828208ea54dc17902f60b6254cc60918dd1f064a5894f14051efe3e087bf05f92a5622888cb13e60be41f24a9393da113c07283930136013c16c430994da0c245004a158fea1be43e840cb819a28540654a8d87fe051c175496993de00f414e8968951700cc4c04a8985661fec11c4a8598c2098c63143ff87fe101c500431f86ee00e41a3431b86360c7c16c4a8393ea02242d283c2832f0a3c0cb4a7d82c61cba53dc7f50e7929e6408890694ef0abc1404a75949e295420a881f0c1529c61a18a6d86e60dd45004a6988ae0bbc1b64a638112022c31c4a2193d6032451080cc94bb020c122821e949b04ac526462793d600f421a8626949b00f4299819c8f3f165c0f382188f271e7c54a879287831fc43ba83c0917b11441b1400b94aa22f452e8bfd14b229340054a5d8776002a52cc1c717d1295e6e0847d1b8529565d7812d17611f7e3ef89f2949f0cbc4f54a4d86f60d3a525c6710cb21a42522c1691487151428e4a41903e2faa51fc9ef0062149c09581929323059c349402f808a00bc41e43c9879226441754a3b9376239c4c54a3985c20cac1994a3588a2232c1f743338cea18cc19943f585e20fd442d4a31971e03d45c64a2f8ce219d417046cf85c2183436785228d5f23744c54693806220f2108c211041a1a3a114c69304521a3a160c9bd0b8e0fba15bc2c1056e214234ec2e106561b0c357409185ea213203bc09100ed1a6e2c6858a84a71a7434d8a02846b08d41294a2d8e821b1c39e4a2b8b76162a047c08f00ed203e3a082fc84cf203c406423584ce08d42fd4a29826e139c2d94a2598c21edc63143c18cb21e4a194cb6906510cbe1e0803f065d287e6838d1c8eb7303c3ad8c1080b3032c02c80c6879327d404283f90791071e60781c71821286e6bc840b1af5284e01b89948d5f0cec35744db89ae298426d4a119ba2377a507c083058d283660787571821282e61b8c3e941304ac10b4a078b2e162a502c0ef13d927fe63087b918c518966bc86251af509a630382690c7127f615382b913b107c60f781f105b107960f181e505b127ee607874f182127e666282e9198d276627189d893ef0a5c1458a0093d3121c06449e7807e0322356c6ad0d5527863d589e084a7094c424408d811a031a4f2c48701d503f65c78b8d01fa040c17549e38d560b82357c2e10d5e1aaa4f0c7b11405277e6b88d8480ef01dc42249dd929a254c50149db92c61a524ecc4e11401) (q (ReplayFast.packedGroup 6 0xf62600c1430e652ffe4f7803d17ed2fee532833e97f3114446583e685af0bac22b82d7068d2fde4f7812117eb14cc0c94bf3829e036c1754bf18fe21d7c48f4bef86262602099c44d09d50466099811908b92fb6299833e97cf38dc2e38e388f33316c3cc491d8286171c48e84da84c7261c3fa87d084ab1ecc12a89f084bf098c12f82ea97cb079c4694be3824225b254ccc2503d2309a117c9f1189a316454c422d845e08b442845858b0a15fa5f0c05d05d514f62a4853d17092f7e57a8de2960f165c2c184b5024611d20b6c435160d05960b681648c7f224438e439985d600e431f4075813a0e6403a432588d20ebc16e832497bb0b6423a862e879f145c1cb83ce84a331841288c6294bb0a7452e4a37886a28da4edc8cd13b52f6e5ab89ed16f628c420a483f85c220fc40647e18b7a1f825eccb4d12790f5e5ab83d697af310462a8b9a97ab0c9c42c4b87813e2e1a5e9cab51a412f3e04e83e48b0b29cc2c24aa18ece1da4170487788d2234a12cc45704b229b235fc9f50d7e2a84428486d811602244284229897a21b443b822896b717bc5ad4ae192d60be457046ff8dfe1aaa015c04700560d1251bc9f505ce1f7a48bc2e30de228dc25b403193de00c448b4423880a225c21142e585ca145c5e782ea97a30be42e28ac690bf0fe404a885e979f0b1c188438b9a520e2c6954bcd87b231ac63f4bcb8afa15d413e4bc9872e2f125e3c9eb1442033c21b8a62978b145c1fa83eb012a0baa5e1c121095d2f061e2807b07992efe09f811687b32acc1ec471d95661c7220ecab30839235655988d4870b2acc1c24bbd93ea266c31c42d185a207bc4f8442388460baa5ddc6f90fea1cda5dcc9ed01ea03925dbc43513e92ed617c8787016e134a5d9c1e7051e09f22c9c593061d2ec623a8582975f27c43fd86d10ca61e4a5d6c9ed013e2c72577c84115dd2eae1f7807107c91ade47086b6975307b41d8809b10cd2e9e09484e709692e963de8d64941731bc3cc87c714152e8e4f6805501d12e8650d862500060b1a5cfc5970b720ea40f3858a91f314d447c847d095d2e7621b842b086a22d441a89f48d931b243a5873a8ebb303c3ae8c109737182463544c1898237723eec7d50fba280a5ccc7430e8e13e25cbc00505f92e563b58abc80e701cc5984b9393e20abc11c80b50dcd2e4605b84dc9717034c25b4b898c662d625c3c2af0dcd18b6049862c970b091c1208a009707024c2ff4b6b904e2daa5c0c77107292dfe4f882430272289a432c54510c928764f9836d143a0da25bec2af0a811dbe3b7877105c12dde3e78ae88dbb1ae43d687410db92dd64f9855100aa0d8a5b9c9eb051e2dc64f580ed16612dbe21d8af696db1b2c3554a3b8eca28ea5b5c67516a914062a985011289151e2a8854696cf09140418b42956732341508c8a869f2acc1a78a4918090d3e1a78c1c9493303c6088a4917f90e6e6a08d3f073620e44fa4b6591c6278a34fc69f0d460bf2339c0430056066a2a3c5bb0a8d19be337867305c1210e0e281c1140101a6039884300d202e2548c947152224f2537ca6f09a92d8e3958b3b08b918065f5879b13de306460d81c717fa10ba13fc60104fd2d864fa88c31091270e4e1869496bf26ec3b289990d5d18d6147827c80af18d402b89ec96bb022410b4b5b851e09f25acc7fb0e512d5642088cb116529c6630825f18c5294e41288270ba1234e2cb8580919f234c4678c6118c631646268a531895246e413893e90c707cc53b44d182461342294c52914e11b66431891a884f1b6448d43d987b2109a1ddc3bb18392ace1a78c1e92372acc48d45f79566375a21cc5f71afa364a214c42913f210e46884b538852343255ac4291a1517de2fb8ab48aa7154c4f942a1854227aa5a4c66b16912d1e00a8b46964f06dc5934b51836206b44138b18962f12442498b16939f20ac32389ce967f20d4573482d836e20b24adc82f167d16964fa85a512b5293614e8a4c939b25844f982f90aa6134a4c2c6f9139923963b4864711c91b3e0ad898482bf06e4367404d809a057a1d1c47907450f061e089f08dd31d9c35986e90d551e6e458879a96572d2c5954b398ec62ce25a2cb4513e12d3e15982af0f271e4c4f84b4d904e20941704b4b8a6214b45004449825627ba148cd95089109ce4b0827280a3014441e428785220a1c5004b4985c20cac36587610d6d2d1e4b5809085bf0b7c16c46c3905e1b0a35bc6b70d5520b60d8882d10322c9a5a2c2af047920ce4d288328d870cec59f46ad8d861ab2515c1f314552d0e0f38b40967f266c59f4b41851e086a59fc76515dd2cf636782e0967711bc23882d89673191c5854b37851a086a367c1b3035e1d843674b358cd61a9248cc8631231057e0af86929667105455b860b038e2ff22ffc9ed01ca28742ff406980d201bc10d4b3193d6020c3754b2f9b022cb655a8d910bed27264e489f0908701ec053821a80e701cc043821a8c5b008400c89f1055e18b2407c8870eeb1d1440746ed8fe21f422b9c5610ae61bb43ba828f13d51bb637680871086086a595c829069229b44f947758dda1baa3b9c7750ee60b82594c021003e03f44f549a3934620ca593c66b10222032454c8a9088d2c9641c839713e916062c08a6b0b0d2c8e33d86790c192a1e4f7819b143206623d0c7a3150e) (ReplayFast.packedGroup 6 0x34d46114cd593d600f414980c8884b17bc2124cd382ce1e5a5ffc9ef0526058c5ff4cd18cf22d32612c6f9184932e665c8c6a999f14cc3284ccd8de20baa627c2f9189d28ce4fc8a32999711e458d872e8ee7182c3b98c10860f2e3c5c6830701f9332622b87849207113c4814cc790b210dc2998650998b209c4128b48998700f421d85370ca133063238638946712dc51984b0997f07541754cbd8b52165431c4cbb856a0a12648cc9113d932e63e38c4c8ee72fac3b989ee896712cc38e4cb7800a1a7a623cc4713d907d658d827c82b7056c0fa4cb182c6059c6588b1a996b00d41a24b9b973627c23c4c7890f162122539c5f71bc510962228315084912ce3868890895b12cc53984ac996733fc4f98d1506f22282658c475109932be4f7829312f12e7e2f78b9e820f2e3c0838b8c99432aa44a085351941320e589860918d515de2bb8563042d2d5e5ab89ec97eb11845f24bab9af235ec52bc40108122802059c0b309b525e64f7803d17e9218607f80fa8ee7182c20f8861181d032e4f584e707c2032a35ec2a7050512e64f7853314ad0efe641841c815f02bc2a889f2830b11840c240af9962154c4f78cb3194232bc37c8aa9105227cc65a80ae830b0b1c25c40af815e27cc17c882913de32842dc816702c611d464a8979179e06144f840af93de27cc17c8ca10b7202bc23c818513e22f3c58d4185904e209441486f913de1fbc3b989f30aa60a340f38167163611d41808903030a2d2417089ed0d961af402b89f307ca2eac1b580a100c6115c1df821e996b0d543c289ea9963154c4f78cb3194232bc37c8aa9105232c461789ea996327cc65889ea985f00f46174cb38a6627ba1bfc37f0cd6251217bc5b905b211d417b414b80c2052a60ccc19183d19463288340995f27cc2a889ef13d6154c2dc81e7195e1bf40b3816308ea328c00a830100fa01dc5ee884513e227b43fd853319422aa437e803d0aa620a44128827169a1e1465586cb06aa115c39d8185039d32be0f389f313d62d6c6578cb095532504554893c839f073c30c4cb183ce27bc01e828d127602ec41e8475194601f403b84570f0a20a4422833f195227b2657c53313dd32b61808971086e21644138825195719ac1958944995310dc42c4ca782c62efa652c1e50d35328e2ac8c949943118460a49038762240a64fc09508160f9a64ec11f155d038e2cd80e2993711546084bcf87622f3a64cc5330971325e5a487638c8e1d8a64ac475168e0b62649cd3318452bee01e8afa99230af41d64307860e1a7a328c34d067d1906328864095db30bc5768340991f0e1c5c24c8d885e182a645c1eb03da0b62644c06f014e288a41ec31910792bde5368af6990f02744334af795ee28623b1c763149532062188a1898ff35e46bd8ae5081210040ea4c7d86e20c42481c09b07c923e63058c4090f723e44a047ff920a240c31c470d8c1621ea211cd791af6286c21145f18e1a1ffc2f847c18f82251263dcd091a39108e44e84229803300411b4c799a3a35b463acd331846356257fc9f305da0dc41b54a5594aa001457f4c09824a115a589cc411625299e4f7828d14cd295e52b89ee9627312c5898c55181131ce6b68b2e98d3265c4c54c6798fe0f62632c2eb08ae0c4262fc60b1882315255fc3ef17562afa62ec2f307c90d463158220830b061409283510689315e01d83770689314e04f8b9298a314d44a246b593e216f435a484d85e62132627cbab08ad28661a48a19068d31262cb812b0a662cec2574a0f8a663052065ca2113d600dc50780ca97c715144f941f583ea2f8a51dc99b147510961d4842b0849311e04f80e0987b015c0744c3b849a08e261cc475140d2b5614788228dd31b3437449a58b2e2b524d0c9a51342280a61ac2e111cb196c4724c3391ce26e45734c318b1e161a450c899114130be21583409027204c483425598c209546314c2d8d9a148a3fbc7f70d290e6e1cd83bd1aca1ef44544c2b824611725c3cb8713e120562ea8a1484cf20541334c29857e0bf2613c7790d571b2c3554809874e0bf43188808984b1fbc3e84be78fd61ff44ee4b57958603a2599c6f50d961ada572ca1b05d62ace6bc84051af52a666bc8d7b14362b943124757902218e23a7c74f0eae0bf252acc6104be318a34dc11f08b91336266884c86a3115c1a88baa8b5b16b434d483d806a20f41ac8344949f22a41cd83fb1a9d22b645685f093f316342c88a00888f16a44d384ae883f2a645ab8b3287370e6c5ab8a991566111c4fc8a4f14aa107c6c7432f96ae2a641974a7595322d5c53a48a187362282389cb5715321c4a47ac39b11e917e61cd85f882d72d5c0b542fb87362d5c54c8ab305f521fe5ab8a9910fd1b065ab8a990d810ef61cd8a9916ae2acc1de4abb96ae2aea55ccb5715322ae255bcb5715322ada20acb5708290ca65ab83288c172a64305460395322d5c301400b9532002c6198c48914f0e6c54c8b571566229a2ebcbe70bad17c65f385f098470e6c6a44c21953230c260fca99185d30761cd8d4a897304ac2cb84b893af1eb44eb402d806a00b260bc12108b930560958597095d04c6098845c982718246254c0d93de049454380d50439302e3188757177530266368c3710f52b8e29a895115c627ba603c25b14012fe60538bf89807231c3ee48819102)))) (q (q (ReplayFast.packedGroup 6 0x2445eb406793e20e342dd82a713da2dac0f38293007a14cc1a087851186336c13e89cb15ee163c5158b5b075e1dbc35b8b1b0286019c11b42a796fa2ecc4f886fd10d62aa20fac1e713de27ac01e8053054e10ac46d897102c6059c6658b1b0636131c26681f4854f27cc4f7805303ce27ac149803d015e154c661854f0a7e11842d582a713da232c6108829104e2bdc4c48b63139627c24c4c1e702a227ba41ecb8f13122e323d3c5330ca1013602682d8854f0a4c13e86fd13a62aa4153882915ed16ae2d58c308a1b022c5b04091875e0242200c40b080232fa029c50d00a5053e0a782ed07cd1c4e5318216872b01240364277986e30fc3d38c8283a735cc6c24177981e074c6084087986e1b0431f8c131571014e02986f90bde27cc4f789eb007a014c057839513de021c4f789eb198614fc389827700a6154c057817706fd0e564f6869b086e14cc328437f9552209c4128aa1105227c42dd89eb007a0a740f08b71071a2dfc22b8a2714320d140a188c30a6a1adc1bf8af10c8e0e5445c886f0c911c4e13b89ef00a61a3c057469b919619dc45c468f8aa6021c6508827104a1d845a48af1167109de02986f904ed0e3612c8c81170909de029827713de154c4f989eb053a3284414815084b32e141c6871284af096412b8a6c869b318463186db180d05462998c571465021e2308a0e80a7014c4f9406b9936303a029c53f0bde02bc0bb89ef08c201ac507828d010e01ac4f78461141e17bc05781511196197c4f5803d184220a4413882500a617bc41489eb007a0a345288553195a14e462b8a3280a70d342a98991107a014c29a867119550d365ff8ca282a327b434d834c810f27c404388cb13d600f46108829104e05444f88a0f14a200b41578aab0dfa058c4f28ca282a305444f5803d051a176c528897100fa10c45c287da82a32c9c4128827007a154c6518011107a059c29a851919560acc0d9868e810f27c44f7828d141e176c528855313da0abc28c86fd02c632840a88827104a021c6584b2782c62c9a575cb1b0a3128ce0958597162a0612435c99714a6307a1a6c06b13de00b41468a5108c2283c29f8a610bb605dc4f5803d10d627bc4f5803d051a176c528855302ee20a41a68559155201f437e8533019e02ec2438ac30cc2163c59b486b90d6209c4128ca3060201f4195866b019e1404561858f17b921ae4f5802d051a283c29f85db14a2154c0bb8aa90dfa14641538af71946163c2998bdc8d3727bc528846102c61a6c25f8c9880d7294423085db0aa627bc60e89eb13da00f4149802d18ca27bc4f58293007a01ac0b18bf680d730744f689eb015e11844f7803d052600b42f78aeb00d620a42ac830110d6283a035c9ed13de00b4149803d15d6176c0358a33198a0c046514a338aa62aa437e89a713de00f465183010a660cac3c28651017620441b888c3146531964f882af0a321bf40b1815100d62aa441389e5194505460a889ec983f26f4357486b8aa6269c554832b0a6620444488651118622ec435860695d70e8c23382d89467122431c4153981e1d3c608415186be02642ac408793e227b429f8a610a9e154c251809902a612fc09c823d0bfe00ec043810d08ae0bac6328a190cc205420a9c9f113da0c042518099195604e411e85ff0a72021c575406b8a66187c4f6853f0a9e19441a2815306aa0d6422b806b13fa0a9c5194c1d93d62ffc2f789ef13d600f4642846113de283c4f784610bde02bc60e89f10bde232c4f5803d1842307c00a80111945307e4f58825192e230c50c83591322307a64bc5ef13d6336c37a88e10a0220f460f49e593e20c0425180990cd604e4280878506e20d541ac89e4990b20a442c88c3199d30862a98aa916ce0c8c37d86710cd5307e16c807d166530764f789eb007a1d8c6638cc5141d306e5298aee981318845f9c6310e6d2f764f5807319ce30243c24b678aa62d9a5ebc6fd0dea154c4f58293007a2aac28c82b30d1e2d9e4a388590a72230c328468f919620a44128b4d145e0c0432d8b0100ae1a3a5b1cc9713d6209401e8cc696b707cc1498b6718120872570c013001e2b82584c01700262d8a46dc1e716b5134623281e309a110a6008800f16110e161c2842891ab235446d45d7870a236a210c5d708410f8e2eb83e291eb307447a4b9f983a357a5cacc1d1ab90eee1dd8c20869f0d3c610441d990a10725a3cc1b183d2cce0f88bdc94732d3451c469d8ede1a72593c1dd19391f863f089f0962711845cf49db8cee2e52448c1b1164d20de0088b468ec720dc3b1415b88e2056a3b0c76116651ab640289da8aff1b7c35645018a6a14021dbc12d076d0ed65eb8b128767029c5f941f583ce0a342bf83b5076607d2016c167005920f60b3883c8e3b224438e40a393da03bc0514ce981320b62673c1ed19cb01f410b4cb7971e2e3465b80fc95732ae438e479393e2271c3f7879299731fbc647c75f0fa108ee373806f04751fde4e087f6985f31ac4404bd799722f5a389cc8f0c550f6638983d88fd31fa42998c2e99c71b344394a098b2e28221afc35d06be0382670c60b0f4d192646184350c911cb658d872c99bf0abc0f989d2912321fc304889099bb18cc3994cdb919628bc45c482d904a20b266cc9f1138e197c3fd87938da21e4a300c601183d335e403866c9847) (q (ReplayFast.packedGroup 6 0x31a656c5bb08c22c82534ca6905d532864b083a68cbf2c6c39745cd82e61732108c65f042132760ed8a12993726f4634c82f11ba31a264bc2f9089e0fc25f2c6e50ef5193e23485ed17c90af615e80550379190e321864f0d2130ce17c893694eb29d420f89ee983f0be46424bdb974e296c5ed4c1d8eee309260ac5530a8a2a4255bcb6105d20d02523c9ef006a02ea4ffc60913fe27c24dfc2e10c6626fa31bc5ed0c6d0eee1dd8c0f069e0dec5f58be9148e30424abc53512ad289e0d78c1c8ba306bc2e84277956e09da028c01100a1259e4f88139144e036c26d4299956e0a62472c841183d12460b48c1482af12440ab45c38b8627ca290c3170a4104be007812e8fef259c3fb480d905e30ca3d0c7a113e11d2e1d2874a85ab0c4c16a46f38de6203205cc08501711ee61d881fb00ed110642384408b5727c42d587a484bf1ee412f48319062239259bcb370c01323e00e801903ad3236011801f03ad32162e283e6927700f449d4009919a257c0044c83807e031a1cec2e9015d0d8e1748bbc82231b944a04029822200a41ce404786da011c1b14c81807632022e8c5d10d5532061bb8980947b27cc62782f906d921862a989448b4b25443bd405b80b6066a26cc4dd147a136207dc9f505ce169207cc0fb10c203e416347038d961aac381873a98f30abc0f8827a98d707845c2821c98cb029c038823e849f121c1278ac2955b2ab44a043cd92a200f44f7414b9782052c1e6474b80fe1d2a16ac2f505a9304e00b801108ea16f41f2496d83b605bc091896c97bb306440f860097232ff44f78be9103e32325aecb9109a52bce147859b03ce2d72525c5bb15e51dee46b8c1288831dec52540e593da03cc22080e4949f27cc52783710f092cb65ee82ea903727c431582eb043202c4513480d8efa12822abc2eb05c6155a308c9eb007203bc064429984ee319a10dc29904b6086a1c7cd8316590e2640d880c84b3018430842438486091412c8389071e0baa62dc9f316fe30fe175845708130bbc50e44018812100261ac4ab1b992d7e2d38b5e8f5b27b407687ac829b2f040a64c319332210446c4c2185662fda60ec6cd0ca12b1e2de8ac6983729941b24aad955a24fa16dc2db0ab2213260ac6fd182725844a24bd5969a2f5230dc2930c3501460b98050980f30fc1178c5b14152bae1498aea97ef050c36886e68d63007c00c80950a2e0faa05cc3f9012a03b405c43b5835e1ac213bc3d71162301460c8c410c060ed413b489392a224fa29cc89314ae226c29c4ab9989a2ae25f8c07d15ad2f864f68b7b14622aea0ebc1d7103e27ba53bc99501762f821e3c517078d28fe4f7829d147d268e14781db14ed0f6646089a284ef0f5c4588c05183210bc3058277186e1b041ec8c13110129162958a4495ab2a6c56a4be394e232da0bac31702e9160e2dd858297bb0b1c17784dc97b704a427384b08b4301f4067459f8b3e16825ebca1300d12b5e0958ad69717048c10c454d82460b62256ccb3114502de05b80b1095912be5c584ae81af035c05b81bc82af124c0ab821882eb17b4234854d02ea149428e4bcf8fe2323a5dac67717e1170e1b885c2976717e447f45218a420dd43c2444b88a2112c191425786e20ddc12b425d8fae1aec390425784ba095a216c64b08592ec64f087a48b870bb41b641338b8604ca034c62b00d20baa59cc62b02022e12584c04b06cd04be08e812f16111b3e64482ea890719e459c4261890630d212ec26104ba0baa27ac4f50ab907ae0f586ce970716e45da4b7d93da015415e8a3296cf197c25e8817138e220a0a2c113028a0da2034c08300d12d8e0f085bd0b0516de2db813296b727c42dd81410dcd2a7e4f885bb153d2cde3cd881f18312c9e2de8bb095c316e45704afb93da03b45c14a81826e139c26d4a138486284a527c113028a2872519c9ed089e311a515c8c70ea128661bb8a5e942704a410c4a0f98d6107212fc7b7172e097a362c47d12791ac636286b116c927964f58b6917b5278e69b88f493a318fc3e3808685f70bec52749c588c216e42c14989810e21fc3e3863e833327bc29389ef051a06624c3cafb13dd21ee43d893c833304ac0cc48db998a2aa2435c31919691d5625e87550e6121a646489c50ffa1a52422cd0718f11fa64f78ae518fe00dc0c845f58ca617d2210c9ed16f21dca1c0c42107011eb604a80e680a727bc02984690a4e3052263c9f10fde1d7c26347a793de2b9463f8a1288031014200415183ce05423b6c7f519b91d365a98d208e9707dc3b644c793e21b1c3d684c68d6f11d4422468f911621a2328c98713c516ae54085f48a73001c501405397c6014a216c75f13ae1e421f1c3e3085913362de8bce898f17d454089d0871b1d2c3a68a0286ff015c39c431b8c6619aa153c64b0cae19b20fac02d07461caa0a8c29302ba32ea048c329085d019e69b8b9480a727ac4f7803d00a610ac3d389f280a727cc02985530df22aa4414853f0a9e27bc4f58cc3007a02bc03389f102a202441bf89ec82a3078414e81508123154c37c8aa9104a209c550869b139e10dc65585390ca1019e4f780af00a61be43478553155220a44f5829d03ce0542029c9eb13de1fa44f989ef00a602bc2a989eb03ea0a9c4f688dd132e00f4661854f0a7e11845b38829183620944f88b2700ce) (ReplayFast.packedGroup 6 0xd3c005800d119e311430080511a4118de62589f10016234446787c7186e310a293c8b1069e002c0068be9166e311446788d50f3201445c88c408a231c644f7450f88be169227cc8e716a10ee65a68948839731fc0e581cd17550ede2c782650439091636082448743154c287894082cb149c0b2851c859f0784509429b88e22692122c9d1157105b6173816c842b00540068c8b17e107de4a687f8836f13cc27c88ba8043008433b89ec8047008433b89ec8043008c4f9802113d608545788303175215645ba41b181b60862011c1b1036e06e460080218042008c0ba89f280471fbc4f9844f062e1be44b0872900ae0e82010c9f30cee27c458889eb042a0b3c4f589f11622085433d86790a2217b40fb8b3f048a27c458889eb042a0c5c0118021053509164f881e1089e028c2de84690b2e219c122881a859f27d41cb89f10b7a078431b429b8a4a115c1718784842b239c55782151052258437c894503ee19e4600882511561df451386cd13162b3416789010e0a0b3414d895713de25642ce83b913ea2cfc1db4245889e27c42de824512421eb410c804f015211d20fbc1f713d52c464f680551921051e176814707cd2b3639d873900ae33d2339c9f113da027c1578c53159907de0fb86790cf6300433b89ed137627c40fb8af100022ea433941f7860619dc4f689b9137627c40fb89f305e6113c16c804f188d219e0f08a0683ef027c0fb83b110cd16c64f882af0b6208e2581c02100320a3c315808303b61f6a57dc9ed055e2bea1e3c9f5072e0f1a34bc5b90d2d2b1e3af87d31a0922662f68b028b07165c23081e10b051ace17086b30dc519ce2f68ad48ba3308c68a8898809b151c02640fb93ea10d407d4031841617444f7812d052614cc018455593e21fec36585548a8f0bd42a3411f93de0a340b1811f0ce51ede2cb89c48e3f005416e8c488e331c6438f454b869e0f5c458413788e617b409b42578272139c26b424983e22efc16c413783ce04da105c6cb0a9506fe04e820b047d05663db824913e104de1cb8b1081af154422b8257024a06fc09b80d702b1132e26586e687ff34544f9837911dd07660ec83fe8d1b165c5b1468b8d161a34399406f93e20abc0f98ac7013e16f422782ed172601bc07582ea82ff05fc0c840eb81de01240754d2d83ca219a695c2d900fa165c56b455b82ba156a37dc6fb104e0cca13fc16904fd34a639585ed0c89349e17689f29a4b16a44244d2197fa207c6584d1f8862335268dc28d1045190e423864297f327c404b8bf9047101be4f8809700de08e268cc11305d5345e00b801108f211da284c8290a6a14243524d13957e137266ecb7d065d20fe40c883e865f2dec4f689eb14620cba62ec5330dde27ba2d2c2ef09ca13622c9c60119ba169214ac2950bb614dc2c941eb88f607aa476c8ed1a2a34825e4c5b91791304e16c847518b90bce227809f05e6304a429c3d7085d111e22388529a230ba4429444785d2111a04ac0ed012a03aa628c9610df231425cdcb9b18cd044e089814707dd32c66028c1898a7314c4f84c01969a183455747ed8fda177208ec4650239267e3f7899e86430c840b64a0193ea181c4618cb0907320e41d48858900703243d4880293932724600482f937220bc4c5459f854a0ac450041a5834a2e142cf4d0f8aa6136253bc0c9159229da686c9f51056181a570c55115c116262dc84610b112cd66628b3494870c5c5214211836227b43fd8a3911960842402cc5918dd1b7633588928b37166c0f3839713891b1e3f6880514050fae36386dc80df01bc05383ea9a1727cc1b583650aa633ea682c7e50fa1340e21a89f5086e20d445c4d0193e216f45c345cf92a2173a2f1c9510bc533f62268a0099f720a418b8aa8962316e4588494b879a14d44a54c2d8a6a14ac4a2462d8c5a27c2584c04906c9252e5fd894a9583050c11d49838276260a552c9f308ae15445848a6892f3115c1778368929714d41e68340916f25744a58944910322dc55288b48f7f21fc30488808f3b27bc095897884a309443ce87be955f1be44b0893c94871494521411d823a2b02547c9dd0bc5255629a85251289167621a803d12a910464fa859d08220f0a030c76711d630b202dc6730b46018402d4895815e137241dc98f112913c62cb8adc8263047409844ed82462aba1f0c3e109da13c456143c993ea16541e446e38dc61aaa3f0c9f102761f82332c9eb05421f5c33280c68833106421b88588e332a3c38c403593de00d452387f3107533e609180171916165c58a4a37946e27d244ac2690c0e225417e4cf78a8a11cc3c34517872e145c1f84cf58fea0acc3f783ad13e133ce59d82d908ea213616e884c8a0b16e42824cf193de14cc53b82e306e20cfa677c12d0d6625e249dc93b13dd33b6010802313e60c5c22b82ef0a8a2872675c46113b212d2318c6310e8a122a153c9d7097a0a9c17e46578cae222c4414cdd8dca1802667c7d716463092028c03300a1331e3778aac9987331c15d8cc3104e2ab2663c8e9104a251a661c2bb0c1a251265fcd1519fe2f4a376c7770dd916de2f285b69977239c4b08944834324fc553833a833f06840cf87cf0b6d200e564880313010c3e14b830e988f0abc6234c1783f2305a65ac143170d0fd62dc839707e92dd64f9844f05f22dd2658c8510116))) (q (ReplayFast.packedGroup 6 0x29b41a2428786e20b8c1a2425795160d642144043862e0be422f8637064a0b1c2e285450a1e095c22b89eb073210c421d804706d2113402183610082147c31b8b8509c627642cf828705951c7e0bd802e8e3307cc44c43258a4a0c5c2a289eb0f720c9454d851c8e0b113c34c451d8bda11a428e46f793e60dcc21f836c8857230c21588588b4327ac14785a08743078443b405f80be168a109c3a118322d1c5248852841f083c10980c68dbf18742ab419593de14cc0ca46db85d20cfa360ca8913911a8617e881d10251a0622b80391301190e3a3864310a919ce31f81d70e1919be30485e68cb7306452c83288c872434488873a8c6f151426c460b80aa1cca301c5b905f2240a1c6c889071a1d52154c6f70ed9038e2dc80e284bb09744f7424d900e1dd2049c2a9049a024c11c460188ea1eda1d5c0550755179e625870c8bc7028432d865d13da27c415781f30dcd175e1718c7c8b2712d452d84b0881327c4626860918aa283a194c32918322d1c524809087af01ac6028b471a422fac048414587ae102446781510289163e1eb8409119e08bc0a24031837200c22adcd1f13d505ae035816a8a9734e45ca45439a722e7a295cd3911e9149e5a988ec89db2d4c6914467956a23b2219cab51a451076636841c885f31b4633442198b231c21ddc3bb1885107e1dd8c4480170eec005434f869e310a204c34f18890f5e1a7800a876b29d462043a187ae1e6a1b3c3d711610ca6194879a865f1dbc30041a5831e069213bc2770f7d0c563af8cce85b729a44f94249963609220cfc01505b5062e0c5819e857b156467942958cde26fa13fc7790769095637087e70faa1f42105c6df0415094641a8a3a848727c404f8b44844319c432141f183ba13b20f5c3131099071e2158d02838b23742f141c388e2305a028c31900a1070641483a0837b004438f41a988660a520d3c00f19f104be0b7812e831b33fc026416193da2dec518860282bb33fc026415b852609fa0a2c3bf0709035e23e88dd0de101be227867280d70ca4458404d80de01341bd834f02b601341bd834f02ba01341bd834f00160584037806b13de2ed403589f3009a0dec1a78b7b06522cdc06b8c4511aa1e640a28c4118962c445c84161986e310c46788d5180e0f5c59b415d93e231340c6860911aa31bc62c8c4507ae2cda0adcb7906522cdc06b8c4511aa301c3cc822f186e31045bc832913da2ed45b48421085e25a45fe415193e2312c3e38804826b0954647875d04a100863eb875f133e0082035c9f3084a0a3c51889f300de01341bd834f07ae2cdc06b8c4511aa1e6462086f916d2189c5b8841f13ea2dec33b8bb5179e2b1c3c187d90f1a25a45fe842f0c16303c6088c8d00d6075c3ac84570ca604d4466868119ad04d619188290a660366171878480df01341bd834f18ee175c06b83d7166d01364f9852717d22fac149804d062605745f580d90a4e2fa45f58315062e1bbc414815106261cac5f58be900de2fac5f4829307ae22c45ee8d210e5211844c1855900fa2822037c06f07ae22c2037cd21038e306415683130e560c544148293007a2da438c8677026a0c4c3958315105201bc465832313ea1d2c0ad8558826b2de40b5815b0ab2119c4fa832308a2232c2668d27090a04d407e415193e2312c1eb88b117ba0d3c69087290c6e30dc46a8c4318b231bc6308c63144a1ed453887bb16d2189c38c89f50cee32dc191816b119a231c5bc89dd17522ab4570855881b303640a88c4501ae23543cc8145180e31046258c37176a337206cc0d9069e0f5c458415d98ee175c2a580d70c6e07c40ae8c770bae149c31b81f101ae2fa41498beb0ab634841eb88b082bb2de419488b11a4205741568282809b2fac1eb88b1069e002c38281a713e62fa4026852b0bda11a40b041a79a42311446788d5045e301c3cc8c3718821d7c5f587d7184a19dc197418d989a27c4005860911a105461a783d71161036662280d7045e235206bc00b188a233a026c70507ae22c41a7804d13e2312c31b88d5028a22c41a78beb17ba1ca461b8c4318b231bc51289f314e22a1422b86db17d200f45b48719196e05ac5bc805502a217942ed80d713e601545388a8508ae10c41a6854314bd035e51080d901ae2b0a0a2cc4518b2282a06bc54306cd013638289f317d60f5c458834f0016149c20482ad13e62fa40ae829303e60a142ed85e511622f7402685930d8214cc0958a4d0b2e01f40e181a9034e07140e08221048e18ac0a28af6809b0ab45f4815d052607cc14285db0bca2fac026872901ae2de45b4816b020e29340e2818d057a210a026c1eb028227cc2a885bb16b62a7c2f3823b0142090c5528451037a0504251896b009906f64f686a100ae18a40de82ef12c9102662288cf11aa301c1178c37176a2df215ec58f18d5035e0a089f30aa22fac5f48055057a063452e80d708122592394c7d70ebe30945b486770e3327b45bd8a3102d51c161eb88b1069e002c5f4829317d631dc2eb8637119e311469081db02ba0ab414146c192de3122359c7670ed23002037c06f0fc211d2300c33b0d65149e18c83d70c020f5c458834f00160c64293800d18ee01440168bfd13da2de46028bdd188a233c46a8c070f3208bc61b8c410d821d7c33b87d718491b065f5842f16d21dca300c5d71162) (q (ReplayFast.packedGroup 6 0x3344b443338f720af2187cbff05790aee3dc82ea855b1644187416f8ce22e02066c055019a27cc02881f3055a05ba15ac07d166505be28d816f08ea321c15e40cd946e03344f882510c9e033451b89f1056a1d8c0af8b4d057623a44b08a908577033451b89f1056a1d8c0af8b4d05762cf455687fb0da2258419986330e121cfa1e2c8190cad0e86465882b16cd0cd64a88be4837f113c04f80ea8283200446683a0819b03344f986a903ce01541568821079215c40a085cc819b1aa40f38055019a15c40cb40cd878a0ad44f887630d5227cc0df85ef0bca176c2ba8833066a23c44798a2f169a2e7406643358d520ad41e288350bde1d8c41985750bb617944f985b9066a050c3b28523169a106406641bf83ce01540cb40cd80a215443c382f915c216e42d784e101f20af43dc85470072032406689f700c610fc1f24141828216e41d881bf0c5d22c65108b3115a11aa635483b1075e27cc57080528d53079c3db43c593e62b841e2430b97560c2c354486781f20322109c86704251c6e6fc871a915b0c8c33888ac81bf037c34c48af8cea24e21e2c9f507460f12456c2bb0db922ae5b5833a90672dac36142b593da27cc02a82b501d2026c0288833051e14621e7c595079d20ce0b782bc8fc723043f1883290ef266c473876f105d1b7e29986de878b01444fa84590789219e52c8cb090ab00e41bb833e909b33445858b4c86fb35b41be8c7482d70ca452c816a908714ec41f47af9ba21eba21ccd81087117de2fb8de4907f2bd449347af95ea37923b9cd731b0d1d766b8890e8eab35c46c3400b801623423a9c00b119d1d2e71288ae8e57389445642c391660b0c45a469181161a4235bc83f05c102c627385930162136a0ffc00f194907260e481fe871b003435b41a5910a0e320d1c1a303491b8e3a589f48a931d943a941338a9204ca2fac5f513e1184e39589f08a5f184c4fa4211835a06bc1084465836606e4371418f88be290a0c5c18f031509fe0dc827e839b14bc0e64093812627c2110c771044107c623281f08387058c0e14051801a01421dac2130769173e041835183c2165c1a845478aa21d520b5c16b183113d629a8342885b17e448443c988f2151a1a5c533069507fe0ff842c875727c43af877286430c04029417585ce0c8202ac05502ea27ca155c2ab120d04be17582f11a2503a61d589ec80ab27cc42189eb00aa1bbc4b080e9079204ba074c9f116fa0ab40f986770fea2af43b387691986300423082ff0df618cc384873f028612144b682bc80ab13d42dc8551176a27b402a80e889eb27c423088208793235c4b085ce825f057c5da89ed09ea015422782b501de0384050809b00a20f2415e885d025e2d342438cc705c614d414d475b8eb61d743d7484392d227aa23dc47b0231208e2cb88070aad207604b83f914450f2602889f5086a0e5c15e812f0791206e37c8cb8902711843c347bb98aa0ed43dd88f89017165c5ed48078b2e2e9a3fcc8350fc222e23f3c829127d1f961808b4c82b3318c0ac8c608b63006400d838a81d311842d880e88fc3266c39289a909e51f4667f81da8f5f2e5c0eb40e993da28a424380e88beb1ebc2fa43d98fb2253c1ec47cb93e6114460d88bc8f7f2de438e47bb991a32da3dac03d086a0b9c2ce8a6517d91e6e2cb85048f1b1f4c3f287ab10151e0e46e895a81d327b415a80e88efb17446ac465b980a196a3b9c9e10b551c7e626871f13e11db63e5893c8eb310243e38a0e8bc323a4550419f872e005c237819e881323e420441338bc204ca2a1cc930a851d565408b2c8a1f160c2874753933223923a5c2e70b2a2f021e2c05300ff27d421a807f0789076e68381da8e3f23e438f473591f233820edc4ed03b51cce2388bc2878b27d4173859507891cae0f98b928e53149429a8c5d127d14f62a985450a791c9641a898a896727c4626860909651c8e1bc80668e3f315434ac609179918ee2bf84bc86970b9c1a546378f7a35946b6461381121c8a305c2b30fde08e22d8c4610c2507666078c1102ee07640eb441b9052114420d88b28a97040c4f5453d8df224f228fc829086e105c45a450f82a230dc60344339a0e10ca1f6c0570c150f9e1f38a6b07d913d64f682b5174511b64af89c10d2911ae16382eb05e21362231c1fb153504d631f81350e3910a6684872487af11d428243a192be270a0e6c1cd09e90df61bc89f286c3084c6908bea864b0b6423181230e690a1640f80910e19080e5fe83d683b7152c68a8d1c833315644b58c3282cb19dc5aa405380a20b62021c9ed013e0df2008c5ed002207ca011c9ed009e0eb2008c31703b60e843b5804300220a14009801708da05e44b68c2b0286258437c8acd0046076c008828502f2010c1d0805313b600844f68823040617142d840538c4e27ba011c5bd0046014c3eb89db004218ec4f682030b61014e3b589f5106a1be44f7819911ce0a3419281650eb21d4c573863b13da002402989a90f1a0ba42798bbc80230d840ed83a1002227aa1b0c17b147e27aa008c011001a2b544ed89ec850b11a42de8c3883b7149418b89eb16060a3c0ed8597193a115c3c282e305ba2f5c1cc871f007210c421d836108d60b6454d8c2b01520a14111821881b30dc406c436193d60a3c0ed807d0b421f6c020853d14bd0c960b48d1a8597) (ReplayFast.packedGroup 6 0x23bc63a8bb31ada2cbc0fa89df03b60efc10981508b632fd42ed85b913e60be407b80cd17fa1f1c625800b089e0de432789f504fe31dc6e684610616140c1df821302a1140e68a8d651a9e36341c283ff0fa2174448c89df05220ecc5978d6d18ea33fc50f430b8dca35e46bd876d113a225c30b8ac50eea177439c873b00ae1ff42fe80f1061513164fe8b56890300b439644239b9a14ec6b28d4f1b1a1f4450f85d1084611fe48c84c4884735946a789f513be1d542d88422872b27c42de81f308fe12042f689ed0eba218c1578c530a062c145494115822a1b3a18ec03906ee0e520bac52502ea167418e8d2890ff27b45bd8a3110fd23a60e1812102860674472c7490e751e5e2dd846103e627b457d82af089e027c0118bad014603943cb8b2701e221142ed858d0f9d234655484990c2d01be03789ec8f5f1ebc4f648cf9a9e076c50f837d9a9e0df43aa48b5812210ba42bc0a3108b2c84596484386c22ff455d873281b727b41cb844f0086036a41ec3070e3920863b78ace876b0fe41da8c8d13f632da3fbc13f05b108ae152822b0f9e1a5a3f5c67b06751f965bd820317fa2f84399c8e91482317a1c3c73313f6317a05cc9f101720e1c565457f8afe0b823e0c0fd107a14fc2d247bb8dca25841d340bd93da008c157886305e6141c54980bd16651ebe3d688b515951df63b18779971218322eec7eb0bb91db627483eb17410fee6b283fb18e51d764f6802318f11d4e1018bfd13de2fa440f809118bd18de0e986370ee5152e5c78b8d1652152c172473396f20ca43dd89ec89b3276426c4093812629b238dc9f30092286232dc41f0ea5084e109841e8bcf196c20f442f8e6a1a542f3842e8dd33594597838f14362acc45181d70ef11b163998a730eb907d614881f48cdf23243fb44ad9a2a359467f89f10c1231345e688451aca2cbc1c7866f095917863748c0085bf1b143f28b3a840317843b641f5884e08020d4cb3b0ab2116416f4023855e008a01dc5b913e606a41cb81f501ee00ea27cc4f911e914ae6b68291165e1f02262c92305222f7c35e874b0e560e02237c4290ef907ae23783af03d50eb64728c74874313545d2852a86ff17dc42187270e360e8429d8dee81d327b404f80e906fe0eb2223c9f5098a12f422346d788c2215a0fdc1f903f60af21d9c7af10861af41d98380882b25144a088270c190ece395853b0e950e9e36b8a7f074d09de1d9823e82d7153c4104055882a31344f8816b0e3e09dc63b805517f918e647d88fd0c7121a63fa8aa1123d208615885b686db27cc29f837506d91f8e4f988a5196620845fe871c8f832f7c508875d9bde1d723ccc889110a2c343e0475d92561c6c3ae404b8aa2012a3aec5f10bf20e021f1ca1107c5084610886c287c737bc2f843a18bf217c41f1420194e624ac35e83810e5614ec3a5404b80961f2a0ffc961119d07f60fe82010741005e00b816303fd084e1b3821306c1196e101806b0cb51c6e6f9871a8b3337c42cc474b9be21c6a399cdd31bbd1c9e6e8893089db342427645f19bf217c235ecdf90e9517e66fc87268a5714ac3ae45d18bf21d7228bc9e311fd13562958908876b0ed43cc43f991f21e621fbc5d11ab50fd66498d5a87e7320c4f541bb856606ec4684399920627b21a4c349073103de2f280f6871b17b4480409b8762026a0d5c013071905860b089ed16f628c41da41a38356068a0f7c1ef194d09fe4a987e283ab06cc13f418b805a14cc39982d881ef0ae40c5403b93e600b41d183f50c06216c22782f916360b641fc83f307ee11ec22b82eb03aa012401d806d06ca03dc3e743f1931a26ac4c5424b92c621a209cc2e70b2a14cc399802d08b1036e2dd844f05f2027c1f8851707e60fdc09c823f0496036c3e784d485130a2435e475793ea269c3ab493988ae2c2242bc9f5105616e415e84750136215c4468d24924f0b6416e8ca2924327cc17c844f0aa6185c4878b5d14ca2afc488c0491a15243e5ae8a3c920311cc480490d8c0600b415e4371813e27cc1b8844f014e307a1b8c9f317a2180c227845706e211d2483cc9f0d31240e4f882af0b76027c64b802305a211d2305c2e303090e466078c1102ee0e421a5c60b1391052e0a5834a8aff1dbc2bf47479536063a3a1cab710a118b63168c5a86df1f3c1b7424d8e861d1c126416b82d60d82480c317148923d63b08b5e91db35941fd89de8d071a0c404487d90fa1e82474c3b518a9239638f8a1e91c71bd4671475b86021a7204dc5b90136325a22eca850eb5078e09181e308b90bd64f982f506260da246ac9f312f20baa26fc2f90b72137a2aac55513e122f661f89f28eb727fc3ad45b19ada16c463a43718ab222f21a4c525062e0b8c1b8834891a3015c39e48cf8aa629bc4e648c180ba064245ec04f0b451de60438cb28aab1de42aa480188c2079c2cb812b051a20022aec7cf0ab922d615983ec9067147c19f46738dfa24f2337cc3714362acc337867290032c5436f466f82b229c454c441d941e19bc20e47b391c61c9239fc8dd0bdd1b065c286c08bef374c2fb46a993b2068a32bc9510b9517be4a886e512890d861b3836085cb0b9417545cd883e08ba1c3c7b314090d062ac834086230e1c18844cb93361d944dd872489931324265459191ba224a172c2f105c90f265178b54819b))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc5fe8dcd0196045c3de8b691a2a118429d85bb0282377465683cb0bca176c67f804d11de03a41df8bd300ce051463a8a1f0b060ec41ea81fd17d20a645c687c101f2068a08bc0cb1b9a03345fe800b16f2080c32d89f513da27cc1bc864f103e353c63b8d8d1aca16f411581171bba118429d82f901ce094c23081eb0bce0fe428780910ac20ec41478be903de14cc124812b16361564541802f0b9e208a129c3bf070a33fc2338bb31232248c35e83810e561d2c5ef829113be019c68a8bd284570f2c06541fd8b2e0a3c0f58cad08c207cc01e81ef0a6604ac58d8559096a0a0c40184e3086208aa074c4610bce0fe44298abb01d22fa20a2cd8d085a074c23f4141919620ac3fd86e512c2271c0fe83df078a202208bc6e502be1b3a065cdcd019a2ff40058b790bce080c03589f513da27cc1bc864f0f8e353c63b8d8d189605140a883bf01963774230853b17ea17942ed81170f7a2da468a83ff19fe2f4c033842d1232248c35e83810e561d2c5ef829103a631d450f8bcd0ea6210c299812b171a165c0a04117819a193c4fa800b13da032c29d84611bba31dc5fe8b790bce05441df8c4b1b9a080c32d89f30f8e353c6b282f90b72039c08b8bcd0ea614cc0958597174e2a0c07e8b691085050607c84b481d32e3c5c68b290a66040c41140e78dca35e46bd876d113a225c30b8ac50eea183a065c7630ff609fc37289610da2057c3be8b89028218c41ef860f169a133c1938267049a20244eb864b175e194c33689af04a5002e32786e513ea002c41580cb01d2032c32780e71346176c19a82a713e5046e29980ef0c16121a073c0cb13ea002c415864f0dca03a463b80cd17fa032c005864f17ea2da41098151077e34544f9837906c20d9c0a288ef0bb617945288c4b13ea1ef451887c71a9e1f945e687d1085a0cd42308c7714621f945e68b7b1a2a37744fa87bd06f21b9440f8d4f1b1a2ff417c81eb19fe287c63a81d303ea2cbc45288a113122fa401e802d0a661edc5d4860101ce0f5458d80f90236175c24340e98ec6232c66288af0db9032e00589f3019603a465682af089e0be404f80eb0b062dcc1ea82c70bae0baa0c3c2af089e027c07581eb08c207cc149802d03de14cc575851908ea023c0c38ccc822f0e1408b43eb81de0c7208bcd8d0a4e045a153c46103d616c4009879681d3111c2ed85e5019627d400580cd049627cc13f86e512c2108406686d10bba271c157882b089e28cc04f80e9175a0fb45dc87450e8206940788795054e010c40b830d07d5111e4d180ca8843258437287fb03fa1eec5ac86310cfe0a9a021cafb14da0abc227809f008603a45d680e5058e1d245618b4b0ab90fae5cc888287bf2584372876317122cf2065c00b13e6033440f87c70c9e31dc5fe8c4b01962fa41bd88531a42051462f841f179a10843ac852707be31dc06680cb17d20dec690814517fa107c625881f0016193c4fa885318be10843ac87c7179a149c6e687bd1462353c6c68cd916f633fc5b481db131210b4237891903a60a441d98b2f196622921efcddd0a7637344fa87bd06f2353c6c68cff03b610b448c89230d7a0e04395874b17be0a440e98c751a2a287a065c4610a6600f41498bf50bb617944fa800b1056165c0958ba716e62a0c25a8489104613a4065800307d610dc22341179766246449186bd07021cac3a58bdf05221f444ef40e78526113c3db8ba90c020f7c58d8aeb022e2bf407381430e9206ea005c9f30c9e1b944fa800b066a180c17c850305e62f444d185db0ade16c43b18cc50dba236c17f8553126e0b62281c64f001616e44f980f70f8e31dc2818bcd0dca27d45fa846114a2176c14787b70bfa1d8c66288db0dba20e430b86fb086e03e44f345fd989603345188b690fc916c607b844f00462eb416c83e1149508fe57f8698801731dc68a89f3089e35941bc80cd103e353c4fa864f1b1a2ff46e681eb00160abc04f80eb0b620abc227809f01d616f45fa8a510c9e0334372896102be1b3c01182df1556165c59380ad015608fc2c9814f0c5516c66ee8cad0c0614ec1b08ae515d6107c32d8be90b6203345fe88528b630fe41df838507fe2ecc48c89230d7a0e04395874b17be0a444ef806719fe2f4a005c9f513e61f1c63b8503179a2fd42ed85e503d6373468a844f1aca0de4327827f019a353c6c68bfd1896002c39680cd0dca207c5fe89610da216c462f8ba90bfa2fa4429472d9bba0be42dc84610a760c2c1b0841f02a20efc1c283ff1766246449186bd07021cac3a58bdf0522277c0338cff17a51b3e4b087630efa2f622fecaeb16360acc4728a4c8b631b444b086e5103e2ff41018cb116f60dec3be860f17d21c2c4a245039a2a27cc22783790c9e27d413f80cd103e353c63b8d8d17fa16c415782f30b7a140c19a8ddd01ee180c17c8bd115d62fa41bd8d21083e17f42ed856f19fe013450f88ef18ea1b3c0ed83bf10a60fe2367cd651ada353c4fa85d10ee607d41858b2e8bfb268c2d845038b6216f44f982f3055e113c1bc864f13ea09fc066881f18ee2ff46e685fd0bca176c30182f908c22bac1858be906f6348420f865b0a060efc42983f88bfb268c2d8c64f019a16c419a8ddd17ea176c2dc89f305f203dc68a844f1aca0de44fa827f1a9e31dc6c68bfd08c20c2c67f804d143e) (q (ReplayFast.packedGroup 6 0x221c24481530f7d0ad600589ed052627c4157851913e6058c3cb804313ea01ac005864f13da0a4c4f882af0a321bf44f9803d1056269c3bd8905140222341cc4035969a336c1808437163600d416c426d8d92302417e41cb97fe1bf437a832b195e336c18084ab086e0d02035cc7700d62fa41bd800b019a2ff44f7881f1962163c20f822f077e149c3278043066a37740e58d65189a27c46a789f51b1a27cc68a8cff06f232b43e88a1f0ba231d46b6877303ea2cbc1c78d791af62acc57288a3112e0c1c6598b690e3a06fc5bc406b8a6600f400589f113ea010c4d381f30c9e27cc0f5826d1aca353c63b80cd0c9e002c021818716f201ac101858f17fa179c11783bf0a4e27d44f885bd039600f42998d150fa217444f983791b1a1b9413f83350282377465685e50bb6118417c8cff143e31d46b6877303ea2cbc6bc8d7b14362a6422b8741040e33ec30783450286127426b426d97fe09b46568461056a1bf416542b58596059c58d8475164e1ee41e284a708ae20a41a2426d93e22ffc0a085db0bca07ac299803d052616f40f9896111ae0b2c37e8167056a09b458d849119f611d459987b9013a2414045823914461afc05a840108ae0644255878485972ffc0a085db0bca14cc01e829303e6064c05d8283095612a424782a5164e0c644c8886b05960d5c1a98457012e101c1f3420792ba258c30b84e10a71072e00589f10b7a07cc4f682af013e314c11c82d106e1061e08a89f28087002c4f8804313de2ffc1498533037a1e745338b1b00fa2cca083c48706390416230861d0c3e0ba465e4043819a207c0058c7717fa010c2108b690bca176c1b0871f13e6214c5f48533020a27c42de81f318a6061a082cb7915762e3c5c68107020a04ac2cb8cea819727cc1d889f10b7a07cc1578c53019611d42ac804f012a188a065c27b015a1b9a021c0cb0086193c4fa8c7703962fa41bd800b019a34842c78bfd083e08bc40f8853189a317c3ac85270dca1ef46e689f11a9e363467f81db085a24644f983791a2a287c63a81d3028a0a444b083a707662cbc4528cb305da193c06589f51a9e033463b800b13e207cc6e687bd17fa072c5f4885306f634842c7841f045e207c6268c5f0eb2149c67f81db13e60de468a8a1f18ea05142de8d01055e027c11c84610986165c103859285db2da45bc871d196e165c2308bda8087002c4f885bd13da0abc0f9809f047234040a18c5318ee072c5f4837b019a34842c78bfd083e08bc40f80cb0c9e27d44298c4d18be1d6429386e50f7a37346a789f306f2008c57d85ff08ae03c42438cff05da0b8c0ed86611a2a287c63a814512c211840b5813f08ee176c02141cb9b9a27d406587bd1a9e31dc32781cb06ce002c06683610b1e2ff4109822f077e149c46589f119fe076c41588af13e634541bc81eb143e31d40a28961099e11fc16c8533007a0a4c06686e513e200340b38319005e2bac58082870566015c0958a4d06a21d24041848b195a0baa0a2cddd0a760512267c3010dca183420a8a910e162d34366860e88ff003c12441cb8526002c4f889ed055e14640b1816708ea118434640cb801631dc0e580cb019a31dc00581cb103e2ff42678533019a31dc00581cb084227cc2ed85e5103e2ff408a8b7904061c7c23f8b691575133e5f4837b1a42214c38f40cb96d22fac62680cd17fa0d844298b9b01960e1a0a0c5bd03e616141d7814088ff2e3c5c68107020a04ac2cb8cea8843002c14789f10b7a07cc2c283af18ee03344318b790282111a08ac9f10b7a07cc157809f18a6113c18d823901d60ec408a42b593e207cc13684851635072e14781ca837f0abc0df41cb9b9a36346b28d4f18ee03345b4836100160d9c2c78bfd042608bc1df85270fa2174448c89f306f2193c210847f16f227c462689f5099e37346c68d651a9e31dc066836100160d9c2c78bfd042608bc1df85271a2a1f442e8891913e607ac1bc864f13e205042f285db19fe287c63a8d6d0ee60a441d98b2f03960ad2267c9ef17d2207c68a8dcd19fe287c63a8d6d0ee60a441d98b2f071e35e46bd8ab31146225c41e8cb2856b29340b18167056a2c6a25ac93d12821c2c38b860f0df6050c137860d17aa136c21b886688ff27c42de81f31a020abc04f8c53047214640568370888f31344f887530d291086147800b13e207cc4f68d01055e146405683df13e501be4f885bd03e627b4629809f055e3404227806f0bfe0f7c2438471015a02a40a785670b250f7e4f689f10b7a07cc011847500dd0f564fa864d019210dc3ab43cb93ea20ac4128891102221d450042318aa60be42dc84cd12d62734619823105ed0f162dc846111a227121c2c3b1128500d6564803486370abc1798aea84a711dc0b3872e8347363447787d1034508ae0f3822a8017002c4f7853317fe2fd4528822b94ce18020d1c5d113be11fa0a0c1f30b7a197c1d88584822f00b40fd84750b721612065c9ef05261e745d481bd1635002e32780cb13ea002c4f689f3019a0be42dc8763198a1b942308141022e294424a8499093a1b744e286fb0cea2c9441c803f15da10dc5fd414185f216e44a886bb134e1d8c230811709d212642c081fb05fe2d243358a78822f25443fd86e50c2e2b144a2831b0b81032e066800b16f2080c4fa89ed13e60de4327881f1a9e) (ReplayFast.packedGroup 6 0x10546008c2d155e1b3437f88290e7604b406c86a7039e0baa0a2c03d0a6603641718832823b0abc4b086f903e604743f78bff07bd04762de809f14662fdc1f640a9855e033419a809b0fae25840f985bd013e2fdc0548677142a0aa435940a9855e113c04f80eb0b7a07cc6298d0115f60f7c17580a9028e053c2cb84b0822f19dc50a88cb10621d9c4578b1e802f27d400589f10ebe1fbc00b89ef0dc21f5c08b89a70d76072448f876112a219ec33c8cd115e20c9c12e866b102222441558774822f27c43e38c4b019a2ff400b89ef17d20dec690841f100a002c40f8d4f13ea06346e68bb516d2279443f81610eb230bc293864f0136045c3de89f306f234543e8814518ea33fc50f411781ea033400589f1002e27bc327809b0a7611846ee818d17d20dec69087c718962ff420f8805103e2da45da816113ca1d6443f8c2f13da27d413f8dcd1a9e35944f985b906f203dc17c844f1a2a0c2c0d140f5887614c42ed82ac81371fbc3af891f0cf219ec0af8c00802f002c00b89ed13e22ed45ff85330455005e005864f0df200f414989f113ea026c4d383d90ec227cc00b84c7090620ac1258cc511b6257407a8af1158e22041618731036e10dc4f08a0113620ba42f9894b11ee1a9204dc9f10016193c01e829313ea27cc016811d022e026c13f819312ba154c4f8824b13ea20ac23087ef0ebe16e44e68b830f0e050c27285ab075612243d587b1117e06dc36b83031099064e4f989f10a66033400586f9007a0a4c3f7814b005a010c300409b93ea2ffc0168461007a0a4c021830f08ea11dc04d87b90356271413c888d011616a421e8cf1019103d64ae824b13ea20ac1ec89a707aa204407a8a01161a18843c64017801627cc01686f9007a0a4c3f7875f0c0616e417c80f712d6005c2a989611242273430b8b25075e11d40548b1b15c6060448f881b032614dc1f08669086e0ce428f8ae8802f002c4f9802d0c0625ac22785b90df21fbc46d885d0ec6028460981f902c604640cf8143002d067e2278cfb07da1ebc11f41818cf619e459a414b82c623a208bc0cd00161be44f887ef0da2258466c87930e7602840a589f10da21be43f7896107da113c08b827101c1047601684610a66002c06686f9007a0a4c3f7875f0c0624342dc82f901ee07ac021830f16360c0c08e81210386247c5da86f1033a050c33d8679090e1d24600855b19aa1cec39e843b0aa6185c02b85af09c2131208bcbff022d052e4b086f90fde1d7c48f815f062a1c2c33c83b88017166c005414190aa155a09ac59515b205b459d410793de14cc01e829317fe16541738435072e067c03f8b1b0ab2265405d814a80d71d145f94043805a07ea005c0cd18ee002c03583610086024e5fe89ef17d2207c429871e808703344fa80430282002c03589f310562da41b089a7189a27c463b8bfd052600f40c0864f008627d4005806b012605040838b7913e204d42ed81ca83032fac4298b9b0e3e0e1c6078c11191a27ec5068b7308aa115c25e8aab0c96280432481810db5041e4f883350b762544372803d052627cc0f982af16e614640c18189020e232c41588af08fa237c4708967115a336c22b882903dd041e44988651052293c5bf81070c5907be21b83428283002c0358c77019a2ff40a089ef17d2207c1bd8cb110a61c7a0a0cc77001603345fe818716f2080c0358c4d02822fac0488b9b16d20e1a0a0c00b030e2de40a085db0397002c4f889f30c9e0334021833502d6080c0358c77103e1c7c5fe8461195a054c5b48aba82a70be40e54141801627c409ac1f308c229f41294093989a31dc0668bfd13da2dec518820301262dec1018bfd103e1c7c5b48be081272fac4298b9b16d21cca035c64f019a010c0a089ef066a27cc00589f1195a118417c816b13ea01ac3de8d4f18ee2fa41bd8bfd103e32c42c7841f045e214c6268c5f0eb2149c68a87d1085a0de409a8b691bba33fc50f8c7503a6054c5fa85db03de033419a89f313e232b423082f902d616ec4a886e503e60abc680809f089e050c0758093119627d441588af0dca269c46f88fd0cd622b44e7892f045a183c445880e8127224c43088290b5e2cb40498a1c83df2de438e81cb971a1f0407e80f90806175a09acc7702822fa41bd800b019a2ff44f7881f1962163c20f822f00d6193c4fa8853189a317c3ac852700862da44f883351bba1ef46a789ed16f621fc518813513e634541bc87d118f610b463a81d302a727d43de8d4f1b1a07d45978cb3114905064fa806b0f7a002c6a78c77019a2ff415a836706c2084c67f822f0b1e0efc29381db085a27cc68a8379143e31d40e980cd0c9e27d402189f31056232c457803d05261ef44d3800b13e207cc6268d4f18ee363429981410a6627d4465803d052620ac4b0833511ae20b44f981cb0ef622dc4a789051402222c4428889110e1b1c236826d0f3105066ee85bb08c207bc65681f5165e229465981410bb6054c0f784610b7614cc4fa882b119622bc01e829303e61b944a889f3195a07ac17c83cb115a20a440184370862336c0d988e11956218430b85af09c212642cf8b27001a2baa0a9c3cb17d6072c0a988e10cd6336c18084370ab2200a0a9c1530c2e127c24c84b9164d054e5b489f51056269c5fe8cfb128a0364401890501fa10dc50087ff0d1e))) (q (ReplayFast.packedGroup 6 0x20a4412876f139e2d34361833b0afe0c0c2aa8523189a1c942dc8b210286247465b8abb0e3e287c2a184d51232248c3de800b13362104372881f0a76118407a89f306f205e46ee8c771b1a0be40ff816b10f2255407c81b300ea05b40d441b39a9e31d40e9829117be1d2c2fc83810be237bc5088b2f0fc62fa4149803d0c9a1d0a0d0c0cd001605e44f68cff1a2a31dc5fe881f16f2080c038817b16d203a41df8bd30f7a37344f9837902ba23bc5b588cb108214ec23080f51bba36342158aa70d860cec4f88c4d182a16ec59085a501fa2aec38f8a1f0a86135448c8923031e06845f482930ccd06865b48cff1bba363438e8cb307ee074c1488bdf0e9617e41c085f11bde284459787e30a26353a0c7c81302d603e20bdc07113e6002c37289ed02f22dac46589f5086a165417380a7034220a418f83c708c216e405840a793ea0b9c2ca843508c214d442a84af078d01c64f6800b16d605e442086e508c203d44f988dd1332254435d8549112621944f88829104a079c2dd876f0d5e02145b289cf00e102164f88143123a138c2708495093a1e141bb83730b3e1e02038c46113e216ec59081e7105203d44fa84350b2a0b9c18f8b2d0dc6021420885750786272c0538071081a08f41588b2a82f327cc2a2831708e617b4292818f02f605e40d7874708c633dc5c183d708ea01dc24b84570f0906be1d782dd106d06964fa83a30bda1d1c1d2807e824f2edc4a540b3824e139c0598190834727b422780a3055e027c5d68afb0b8a2c84422848706be0a1a0c9c2f9089e241a0c6c14303fd06066b289df0eaa286c5598d6d03ae0eb20aac94b091a1274255861715c61bf4554414f8a2a1c82040c0810649045e2558c5681cb2da41b08bfd0e3e111c55d803d171e2ca44ce820f0dbd030e137860e81831ee423540798f561ec427940618bda27b4431829703e6272c1578507089e027c2de813308ea0e545d680e50472162c06180c102aa14a2005c589001501563f7875f12a2060448f402f858e292a00bc9ef17d20a12005c05500c224bc08b800b005e06bc33b81b910d227bc0d9876704c60a84181855313e6005c230845b029e33bc328406193ea002c08b802f035e19dc0dc886913de00f40d9876704c60a8402a855300c2005c1918451119627cc17c84cd0332011c2dd8461195a2cb44878ac9086e20e2017c0550aa627d4005811713e6018400b8193031a20a45a6830110ba1d8c05082f90dee0be40b589ef052616ec0f980f508c232b45ff88130b5e1384187859f029e03e4017823d0dd601e4596418d93ea002c08b89f3032619dc030801713de00f41498cad17fe06320ccc3190331064e066805512c6154c00589f5022e27cc3fa867700c2005c2dd86f904fe2af43b48b4d08c20c8c22888cb118e05ac17c89cd170630cc3e584cd0286015c2ac873d121e198c37b836d0bb211d441c8457061a00cc21b89f71591015608b800b00aa06bc33b81b910d227bc18185330455015602a89ef17fe14cc115418d8a660c8c22888cb05f207ac26682490ab20bfc1938ca91005015600581170cee2af43b48b4d13ea002c08b89f3002e19dc19188cb02d62da406686f908c22af43b48cff03262de41018bfd176a17343fa806b103e34540c6837911de01846ee85bb01ea32b4008815315522aec204842300aa2fa4149803d0969064e00589f5022e27cc33b8061002e068c0d781b303720c0c3b3886904c627bc0c982a1007a20a44f98cad0a66200c21b819f1219068e4fa800b022e27cc33b80170b7603340f981a30cee1be45da8abd0ed22d341918cb50d15068e4f7802d0326209c4128b4d04c20c043b182f30fee34020cfc82b0d35064e4f7802d0646232c0afc603061d051e4f789ed13e600b457d82af0b7611845ff85a5108a32b42438377009217fc17a8ce8822f03d44f68061002e0a9c4f9409b93da027c15785bb03e6180c17c8023089e25ac64282f70146292c09f827680c3033400586f913ea25840af8193105619bc0308677022e1a6c4658831033e1f5c54b87d30fb210dc1918415180218344f78665105214d436686ff007a022c307878b034a1d0a030c00b002e01844f78293013606bc0d981b906061d9c36688eb0ca211840a78cee813711844fa800b0326005c37c815f13e62bec030814713da27bc016803d05260abc4b085bb03e603d404d806113de14cc5ff89f50016064c00b89f313da0abc2dd830110ba120c0e4409b969a2aa42258881014610dc36f80c90f1e163407980f119e21f3c13c84fd09d601945368bef0491018606689ed002e002c4fa86f902be064c337882b12c207cc13f809b034601840db800b02be068c04d801713da0abc4fa819313e62bec2dd81f306021da442e89b50142178c3bf85ff0c2608cc2ac81ca836f10546008b4d129a2d441618913121624542ef81b70e6226842f987c30485072e07788bc8393156405080d90bfe184c24341a38cf619e459185e08327002c0c980cd02be25840cf81a313de2ffc299822a834719dc4b08abd10d22094100419f96a22454154419382be005c0f9800b13da0abc04f811d0136132400b815f001602a44f9411d93da04744f9415f802e07cc2f684ff1a2e0ec454d818f13e5053e0f9827919a5051e4f7803d052603344b086f90cf619e43e487cd1646) (q (ReplayFast.packedGroup 6 0x2c0bc86a511ba03d4073897f11e623c423e883500e227cc1e4811713e2092c09c8293007a14cc3088ac9011a032436f82c701e203cc2b1855f0b1a15ac26d87cf130a0a04596814312820acc082895d00f216aa09cc00b02ba31dc0bc80cd0d4a23c447983c9022e27c43e380711462039c5b48c4b0fca2f345fe821302a20efc2938b7b0f7a237429d8dcd12fe25ec23e89f306f237746c689ef17d2207c3728989128213b468a8c7b0a860e8448c89230172353c63a81d305222f7c3a585f9070217c46f78a11165e32cc45240b980e227cc2a985b905f2113c0ff88131706050c27280b912720baa08bc00b02f21a9446e847d00e227cc57d81170526337c30880e8822f27cc57d81790d4a11f42dd8b2108ae03d403889ef0dca25042a988450072028c308898108a6110c1ad828b09b103a62b186de81cf27d41cb82e70a5d01fe4fa82e7031604e403f407193da27cc0bc800b019a118403889ef17fe0a4c01e853300ea03a44f9807113de002c066817913da01d441a87b51a9e33fc4cd8bfd16f22fac0488533007a0a4c5ff846101ea179c10183791bba31dc0ae8d8d0b762c84073807113da002c0bc89f300ea20d45b589ef0f6a266c299803d05262ffc07a81eb022e20a441280350ede23cc392887914021d0c174808b0c9a0d14599818f06b2264208bc075106a232c4f7803d052603d42158aa701922b24455818f19e2154c33940e79aca07ac17c816b02a605ec4148827104a036468a876f11de2da440183b5086e0efc5e980670ba206041bc89ef0f6a353c67f8d1517fa2de42f389ed17d602441018b69076a0efc5e980670a6620a406c8d6501ce27bc57281170fd1039e0bb89df05221b6407341819b9a24640c089ef0f4e2a643ad8b1a8303277c14880e70ec62d3419d832b16da00c4096830f08ea2ccc0c8809d07d2022c200884882f70be423085bb164220d407a842b100603242ac818f06ba1332074c9f10eca1fec3b182110b720be40748829104e20940f38b4d01b20cec1958b6d0d9600c409685f5061e11d40c8807708aa183c39e8553139a096431440e997fe07ac17c85b900ea20d44f7803d0526118407a842b01922b240638cf10dfa059c58d847500c60f9454a844d115e03e419d86171279039e4f78533007a2da440184311aca33fc5fe8b7917d602444f7853b04063134074838719662e6c451846f115235b407386c482ef1d8c66240e9989a2de45fe871d02ee0764354839081cf27bc597812b0fd10396005883511962dac4f787b5133614cc01e829308562a9c401808d01922b244558a6519e22fb437e82e905c624f442882eb0aa6000c02e84bd03221a7424d838880eb041c4fa407193da002c51b80e7104e20940d989f1001628dc4f680e7104e20940d9800b13e603343728071146e20d44f680e71052209c41281e701d201d46a7846102d603d42dc8b2102a637341bc815d1a2a23bc67f899b1aca207c29d8b79040605e46ee8c771b1a2ff42e683bf17a6019c2e889191246039421b81a10a662da455d871f0302287c1488c7517be35b43a585f9070217c46f78a11165e2b9454c8c5703521a72072cddd0a7627b40388a3701ce20a4413882513e6079c0748dcd1b1a033437280751a9e0de40ae8d1511de359467f8c7716f2080c5fe85cd077e2f4c03385d11232248c23085b91642207c0bc817b13be0a445ef874b0bf20e042f88def14222cbc6b68c75143e111c14980e483671d8c19741a985d233020d0ccff1a2a2de41018bfd0b9a0efc5e98067189a359440f853b17d2111c0488a1f030231d41488d6d17be1d2c2fc83810be237bc508838f114632cc5b4871c82f7286c3408ae480eb10d403a40e980161dbc4f982f90b721b9423080f502f223744a886bb0bde21944e68617170616bc37b814309c2125424e8b650f0a05bc3b18457014227c40b5859f18762762073c9f306f2002c0ae80cd02f227b40388a37106a34544778b690dca16446e6842b19fe0be42dc8d65103e14ec2308bfd16f2179c6ee8c771b1a03a4066800b02f227b40388a37106a345442c8b690dca16446e6842b19fe27cc17c85b91aca207c29d846101ea2ff45bc85e704060de46ee8c7702ba3634590816b02a62aec1fc83bf08ce01d46a78bd300ce174448c892302f6039c4ef829117be1d2c2fc83810be237bc5088b2f1ada31d450f829917d200f44b881fc82f733fc40f8b7904062ff42f38b6915760fe41df8d1517a6019c37285911b9a09fc4cd85b91aca14ec23089ed189a1c7c0c08a1f052231d45ef8d6d0e9617e41c085f11bde2844597838f1af235ec54c88a3109e081c3a086b919662a444a0860f0e3a25fc13a8be90e2a1e42074c9f1189605443e380e7077e2f4c28b8919124603a46a7806713be0a445ef874b0bf20e042f88def14222cbc6b68c75143e2f343a98843052614cc5c78b290b2e201c4ce855681d334546e68cff0b7214ec2308b7906f237745fe85950f6a02c45f48753179a287c2a188ed05222f7c3a585f9070217c46f78a1107f60fd465989891652115c2a5407588c216e4590859505ce0e5c03a881d08ae05041728535063e07040cc4071819a002c4f68cff1a2a31dc5fe881f16f2080c038817b16d203a41df8bd30f7a266c6e689f306f205744778b6b0a7611846ee8d8d0342) (ReplayFast.packedGroup 6 0x180c040802d0076254418740b1921a07ac021830f0386058c0908a7d08f62bac372870b02862f2c2b181bb189e2b6c1b2408180e227cc03f844f01ee0be42dc86031aca00ec29a837902f2377463b800b02ba36340668bfd13de2fa440f895112a601e41bd8cb11b9a33fc20f80f508c214ec03d89f1189605443e3830b077e119c0408829104e209468a81b317a62dec28b875312322f344918a1f0a86277c1488bdf0e9617e41c085f11bde28445978d6d18ea353c1cb885f0269020601d89ef19fe002c0ae8c77019a2ff45f4837b103e32c420f89f300e214d403f895100f605441df8467089e16e4230895305f201e407a80f713e20c2c3e38c4b0a7637344a68d6514620de40bc8ddd1b1a02c45b4885318be2f3421985171232248c04a8b7b131210a42a18081027102c667f815d17fa2fa41bd89ef103e32c420f8151077e119c4f887650f8e312c29d84611336113c17c85b91aca0de46ee8d8d15223054392896303fe34545c189ad02862f4c28b8919124602c44f888350dca21643fd88bf13c217642e486870e7902c65bd8753179a287c2a189df05222f7c3a585f9070217c46f78a11165e35b463a8d4f05ce21545e44095924a23cc47886e50ff61d8c0d98a390c661c2439b407b83d6118422785b903e60abc5908bd1013e15a460f80eb0aae025403d8c65009e04fc599407f807614d403889f3001602c4149803d018220a40f3892900fe0304058803d007614d4414800b0f5227cc0f3829300e215242dc89f119be15c44b389e880ff01fc230880312b616e44b340c1816200f4149807113e6002c06080b1007a0a4c03889f302f2002c2a489f103e616ec1578cdf0a3217942ed85710c22032456486fd12ce0f841758aa905de343a060c0f508c218440648ac901e203cc36f85630abe16342b589d30f9e0ae459689f914da073203fc9f50746165403f40b1807614d403889f3001627bc2308079018220a4413882503ce24a406c876f12b616e44f88967055e037c57d84570161030601d89ef19fe057463b80cd17fa2fa41bd881f1962107c4f9807100f2214c1fc83bf08ce1ef44a8853b08c2373429a8a3106f205e46ee8d8d01ce00ec4f7800b13e601c403c846111962dac55388ab0d8630544f881f30b760abc59082f9089e07ac61980c106321184227809f102630cc0cc80eb058e11d404740c1866e011c06082d881cf2dec07384610b762c8457d8457014e00bc06c80b081cf27c462587c718be2f345b48433131210a42a183a11232248c040813881bf20a44e78b4d0a46050c11d80df0dcd02065bd8a31103e2ff44c4853b19fe37346ee8313063232cc1fb81d305222f7c3a585f9070217c46f78a11165e22940408d4e81632b444c0402f95f60abc230835f06ba0264051802f0ab1029e57d85bb08c2211422780a280f32544053403b80e227cc00580791052054c30180b1007a00b44b5810500e227cc0a98603016200b44b5829301ce00f403c803b089e20a417c836d01ee16e400581e7106a266c0bc88dd02ee045c057886505d21bf44c28a0105122f2c2ed8a5710b5045e4148b83022d041607a81af121a26042408aeb02420dcc2b189fd0b2502c603889f302a6113c07b82f90b72180c6b2810513e21f1c62583790016057403c8d1511de209c4128cff1052039c0bc8ddd18ee36340668bfd13de2fa440f827f03660dec6588b7b083e1d4c4028a0f179a2f4c50f8543074205dc6e680f508c214ec48c830b1246277c1488bdf0e9617e41c085f11bde28445978d6d18ea353c2ca82e7072e02c418f8bc482ef1b942dc88dd0bde0a3c430833712d624844e68bcb015a11d20a9c10513e21f1c62589f306f2002c0ae80791a2a23bc41388250ede33fc41480e700e228c40bc8ddd18ee36340668bfd0f7a326c4ad86c31b9a11f418089cf0a7606bc5bd8b690bce1f944028a0f179a2f4c50f8543074224644918139052600f424085330ac6187440141398a76373467f8bfd13de2fa440f898919660fdc0e9829117be1d2c2fc83810be237bc5088b2f114a353c2ca82e701122f6c18f83ce820b01e4412882701ce01c44f9800b027227cc005807903ce20a40388105005a337c2ba85630ae2054c03882af020a0a4c28c86fd0016337c2b8803d0b7627cc03c81e7105205e446e854910c2259c08b4153835e3204124808f0dbd04e63018bd101360be4227809f063615d406581b313dd045e3088ac91179041603882af0b7601e4413882901ce27cc0bc800b13de1b9423081af1642041437285bb104e20943b781e71052273c0d988ab169a21842918ac10171041657d80b908ae21945458981067600e418082c714960b6205cc5bb08c22c84340884480f301c44f9817900161a9423e88dd00f2180c0f580b9052600f42408611159203a205ccc77019a2ff400580e702f21a945b48213017201c44f98079089e0be4301800b02f21a9447880e703e62f4408b809f063615d406589ef130a06cc4a082ff046102e60a883bf13e21f1c625807113e601e422780f705f216e46b2836111ba14ec07a8dcd12fe25ec23e8a3106f237740ae8d8d13de2fa440f86e504fe0c2c429894118be34541ff895d12c607fc5e681430e9a145c48c80b913e220d442c87fb117e2ec205ccb7b017226246a78c7b0fa231d41be852a80f3)))) (q (q (ReplayFast.packedGroup 6 0x27cc005803511c6239c03d8b5109f21a940c385a713e227b442c85bd086e055203dc03b13de27cc1c64071807627bc4f9800b006a238c4738c3103d21dc45a6804316a21a9458c86b7105a0ba409340438bda191201dc9f3019a002c01a88e31332258447386e5066a1aec4a886570bda0ee4413882503ce211c3b888f5104223644f885c7017a0e9c110889913ea05bc35080a10e8a18c4610860e806b002c4f98071007610ec218807b006a03dc021800b00e201ec4f9802d006a01fc301896b089e0be42dc8115007610d44fa8835086e05e446e80811052331448786470aa62ef42f7839c810327cc0058179006a01c403d88dd005a180c3528951061d010e48685330086058c0908a7d0512158c675407f8aea15f453e8474806b01c44f9807b005a0a4c005803b086a27d441a899b086e285c01a85350102118403f8829104e20940f38929035e03644ad85b913e2259c0428cde80ff27cc005803b086e10d44fa807b106a266c03888bb0126002c01d843513ea27cc038807b106a10ac0408461082601fc4f88765086e22ec46488c5006a0a4c4cd870f0e2a09fc4a689e10f2219342cb8bdb16e6046a040c0350a6a002c01d843700e227cc03d8293086a27d441a8a1702f215244f881f30b760abc66f85190bca15c437e816312ce020441489f501b212243ff4081886a27d441a843b0856104c5548afb0146154c17588bd05de156426e809907c22c7201ac07113e601ec0168293007610d44fa8a17001603340408829104e14cc0d7808f13e60204414807b006a14cc06c800b035e11840f38825104e01c40168293007610d44fa8835133610dc50b85bb19be2c84042408f93e2256c3618935125e0c0416c8aeb17fe0acc0a54085849215d42b1848709120c040478b610d3a1b7c4458614806b002c040807100f60a4c0bc88dd0a9227c415785190dfa21844f98071007610d44fa807b0016079c46e8549052627c41578519104e20943b785b919be15c44b3803513e20abc0058827104a1dbc2dc88290312060c52783eb01be2bec175403582c61bf46348829106a285c21d8533035e02140a38873006902064f9800b007610dc21a89f500f620d44cd80711176024c03d800b02f21a9446e8533007610dc21a89f5106a22ec46488c512fe25ec23e8293133601c44f986e504fe25042a9895d012a16ec040409593e227843d0886f087a3434045864d05d22ac4076861f0dbe157c5964093805a21c4021830f087a022c0d5407f99be028c57d80e880f7002c01d843513ea20d46a78437087601c451889f302f2377463b815d1b1a03345fe89ef17d2207c13f837b1962107c03f8d650b720be407b844f012614d44a8807b1b9a33fc4f88c4b02a2118429d87c706160efc2338bb31232248c04f8b7b10b202543b1820b1699027e4f7881f17d236345fe8753179a076c4ef829117be1d2c2fc83810be237bc5088b2f1ada11bc5b48988812701c44f9807f089e03dc17c85b91aca03345fe8be906f627bc40f8cb1083e00ec21a89f504fe1b9400588351a9e10ec1bc81791bba31dc0ae8d8d1a2a23bc0498dcd08c214ec0f580b108c227bc372800b02f201c44f9807f089e0be42dc803b086a27d45e8809b013e02042ba8827104a06cc06540b193e2312c0a887c706160efc5d98919124602c4413882519fe06cc5e98b7b00ce1d4c4ef8bcd0522287c5ef8c750e9635b42fc8b2f07c60e02058c44f05f210d44fa8431087610ac4a085530c2e16bc27284e107c227f45ab8a9315960124499409393de1b94005817900e227cc03f82f90c061644414817680ff27bc01d843513ea09fc0058835086e02c44a680e71bba01fc29d8dcd1b1a00ec21a89f50f7a27cc1bc800b02ba10dc68a88ef1a9e31dc0668bfd17d20dec4f7881f1962107c42983f9077e02c467f8bd300ce10b448c89230a6a11840388a3102f207cc2dd80c1104e2094494876f12b62da404940e793e21d9412589bd12b624a445d88c513c221f2060c4610b762c8421a89f5106a285c215841315f6028c1758845005e0a1a058c07f0a76373463b80cd17fa2fa41bd89ef103e32c420f803b086a27d442983f9077e27cc1bc800b02ba10dc68a88ef0f7a20d46a78071146205e46ee8d8d16d202c4066803b086a27bc372800b13ea2da403f853b08c2373463b8bfd17d20dec40f8cb1083e214c1fc83bf13e60de40ae84371a2a23bc3de8d4f087601c451881791bba36340f985bb010220a44138825035e33fc3b78bd300ce10b448c8923012606cc36183010b6102c64f88c4b0f8e256c62f88f111e62f3466d874d0e462dec2168989123231ec4918c7503a60a445ef874b0bf20e042f88def14222cbc65988a4812734545fe8be906f627bc40f8cb1083e214c1fc83bf19fe2f4c03387bd106a37746c68c4d0126287c63a81d305222f7c3a585f9070217c46f78a11165e1f8c5bd8b87139e336c0a188ab0a45020621a89f5106a10ac4a0841315f6154c42b407f807610d44fa89ef04fe1b940058835133610dc21d807113e605e446e854912a2164445b85ef0d76246c4f8882512c61dbc1f88c6900fe191c5b2828f10c619342f2857107c2247203fc9ef13ea2d8415f8885049a053a01dc07113e6002c01d853500fe180c2dc82f9089e0204149802d12d602c403889f300fe) (q (ReplayFast.packedGroup 6 0x1e0c3088ac90dbe157c059806388ae184417582e317d901860008533003e002c01a883508c200c4149803d13e6276c3eb803f13e21ed457d85c500c22c8421b8457018220a4143878509120d8a030c00b003e276c230803113e6000401e829315f61714590861108ae0bac1718bec807f256c24187eb103500c600f89ed0cee002c3b58a15006a20d44ed89f30df2000401e829308c214cc5ff87b5006227b43fa8677106a266c0cf883102ca2dac21b88ab1052209434e808d15ce08a43a1403185f216e40218763016600fc21d84370856071c28f8827169a114419d803116da11d4096878907de243c0c8854f0801010e0058035003e20d42dc89f305f200044ed8bff0a66118433b803d052627c4590803f087610c40e3851f08a20a1c1b681af099a079c1248b1b0d260114175809717f20f9c203859e807f031c40188290ab20c8c0318065152900d600089f30f6a27d2011c2e305e22252000cddd0016007c0ae8d8d019a2ff44f78be9103e276c3eb837b196227b45bd841f01220fe401187c710362da433d867902c20cec19787590002209401a8c4b10fe30bc2938461007e09fc36185b91aca14ec39480f513e60de429e860305f2113c07b8b83061600ec02a8d151b9a33fc3a68a1f0a2e150c48c89df12460a445ef874b0b320e042f88def14222cbc6b68c751a9e10d41738595072e1ac40a0403f93de007c3eb800b103619ec33c832f104a0cec37089f513e601e409b893e807717b43a3403593de007c3eb800b0046206c33d8679065e209419d89db13da27cc29e80a6804727c4005801f13de276c4f989ed055e008c0248a32804727cc4f8800b003e27bc4ed8afb195a115c01a8023013616ec4f6846113361b8442282c705d6154c530802f1496175c20780d9035e14d4280894111e62d34180864705b210f4545403593de27c4005801f13b627cc4f68afb0b7607cc157845f062e15142f68ced12ce22f42438457009217fc17a80990e8d008e00f89ef0016276c4f689f313ea27c40f982af01ea036a00fc00b019a00d4473803b003e008c4148827104a16744f9876f13ea266c41a8a3b10ee262c03785c7007e00ec01189f3104a209c0058035003e20a42ce89f510ee07ac3b7883511ce266c4c585c7147601bc4f881e70a6600f414980cd12c21b942f58b4d0602191c110816f16361d0c0508075112e2f2c511403f807e0cac180864702de028403f403f93e227cc03088290b3a27d441a88e71316171c29980d903ce00f44b08cbb007e0c041d88077013a18bc5a68a2301161b3425087430c1e04b444e84550c3100fe0f589f10a660a4c1878b1b15d6291c349804517960acc17580571912025c4e44023803e00f4149803512c2002c4738023106a28ec01f8bff00e200fc0058035004620d451d89f103e6007c299803d052625844738043127a1bf405d872f0ada15c414182af13da03944f9407193e60f7c21580c9159233c437e8169127901862f6815a807f002c01a8023106a28ec4f8801f12c2239c54885ed02b5008e00f800b006a27d4011810713e5008e4b088e702ea2a4200fc03b019a00d44b0800b11ce27bc37285eb12aa27cc00f803f1052209c41281e7169a169c3b783010046266c51d827f0c8e1c944f8806f0b8e26a44d9822102de028403880cd006a002c4f785eb007e2d344b0803b0dca239c4aa801f1052008c4f988270b4e28ec037816f014208844128a2f0ede266c39289b31352171c4f8864704fe0c040f381eb0bda24b454d871904f60acc40482bf056e227c45f864300c21fe2038c1f700e201d415f88bf0fc21b1c03040758eea202430782b30da501c621a8397103a04d2030c5d90bd21fb433e8143073e08da011c9f5004605b423482de807f007c4f9803b019a00d44b0800b11ce27bc37289550bd603d42e58a91129a254c18b846901b2008c4cd8835147627c403781f310b210ac45f806104ce28bc459803f035a05bc41086890d0a17a201fc9f1062e1b9451c82e1007e083438489810976183c1ba837706e60acc0a181330d6901864f887190b7a07cc03781eb00c2003400983b100ee02745998a230692022c03882e910a2227444d86c7101101c623489f103e617b41d885ad062e03d42908785016e0dcc2cf848480c307cc23483170bda07ac54d827b0a3a0acc4048305069204c412b82bc804727d421a82e70b2a0e5c0a6401f807600d44b0800b11ce27bc37289550bd626e400f89f119b21d9426586d115de27b44fa85a9086a0b9c011882903ce2d340b683010cba2cec5a785bf029a15d422c80ab04f5008e00589ef006a239c00f89f1099627cc4b080790b95007e01a800b137227cc01d896111ce27bc37289550bd6008c4148827104a2d3443b8821060227d42d4843505ce04d418f801f078d008e005884113e6033401a89ef12c2239c2f58a91062e01c44cd8a3b105e1dc401189b910821b944b088e711962dac5aa83c910b21adc40c82671096220c32a8682804727b4011806080e3002c01a88e713de258454881a513e500ee01a800b1332238c4f9803b13de01c403d8829104e2d3447a85a7060227c42e2831b13da01d4323816f014201fe4f7830f02ce27bc01e82930a661ed418780d901761d0c349804517960bac2058a2280eb27cc01d807480f701c401d89ef0526) (ReplayFast.packedGroup 6 0xd0c22b8125017605fc10f400d801615142a8855313d6001c4f7829d006225cc4bd897d137a1144227835d06aa27b401e800d104a009421b81c7086a19c4517832b0d9602bc280812b0c1e0ba400a4025807a260200ac19104d21152006c947082613d2005c5c713760be44f58001000e002c00689ef053a25ec4be8025006e11842698015105201f45d489ed018e10dc20b8858802b15640568014804b26ec01885c708c22cb200ac509127500364f589ef053a2d74092802b0aca15ec10c896b00520354012819a801726ec00385c70062002c00689eb0002079c4f7829d05f20b6c5ae802b08f2159458d8c0c801b0be4023400b93d6001c4f7800b006e006c018845714be047c02080450b42249a005c0310b8e26ec17c89eb0002001c4f7800b0086079c46a800d0c36065c0da85710d2d00364dd82f908a200c42e389eb0002001c4f7800b00860bac01e845710020014222897d089e27b445787fb0c520514338862713ea00d40068015076234b42d08971014210dc2fd8bd50d3e1bd40ea403593760be422880310b8e27ac000800713de002c02182eb007a115c22789ed12fa25cc14e8629028a189c4fa86710ff6001422288af03ce00d421b823517aa0c0c37a86cb02561cf43a78a870322009c19e8c94806b115c4f5803d05d60b5c1a3865f029200d2021c1e713d60a745ae802b0ae2332a005c44f13da111422889bb000e27bc4f5800100620be44bd897d136e26b454e85c70fe219dc45c838d007a071c40086f9184a22dc151897109de015c4c8800b11a900ae0f689eb00fa2d742b280c4801725ac5ae400780560ec41d7803b0dca00ac2bc8569075226ec4f5803105f225ec4be85c700aa03d422b804312f600c42e389bb137a0be44f58001005615a42bc805508ae03d41cb89f507620a3c0f3897312fa26dc4d6853512a225344a98823003a00e400389f50b8e154c2a88c15105226043c2843705d2298c30382170326126c4f6891d0c1e002c126400789ba134c0a18007007220a452f804100e9001e003841308562c244f64007930205042ac82e909362b8410b886d14c60b1427985d917ce001c39e805706ca1134030404390c224fc5968829007226040238437089a01c2015c9bb13d6000414781e7006226f417c897312f625f44db8a9d0b8e2c4c37280fb008610dc0318435142e10ec03785710ac6179402a845700ee1b944bd80630062171c4dd82f900de15c42b1805508ae224c4a8882910c2297c26e82c7092a1274015407780e214d44a689531046007403b8c150a7e20a4412878505d2298c3038217032614e409689ed146a2db451781c680ef14d44f5843b142e0be426e80f900ea20a4209841915a60d9203ac78505d22f1a038c45713d60be4430893f09ba2cb4414882514be287407c804515d227b451785a106060af2037c1e70f35019606981b080c7171c0f385ed08e6281a021c5c703ce010c2f68473140d010e372897b0b8e26ec4f5897301f6000414781e7006226f417c897d136e26b423085970a0a03d42f2804305d20b8c02a845705d600e44c08829182a1b5449f8813129a138424d857714c621b42798539000e01841f74043937627ac000897b0b2e118437281e70062171c02186e512f626ec4f5859708c2171c14780310252048c01f831f00b201f42ac40438432010c42a831f0a6a1f9a021c2c7008600fa030c43f13b101565ed8b5d12a22182021c0b509b500fe59682c70aa614042f784b6806b15c43c3403180620a3c4f5403193d6000404189bd05f2171c01a857d006100d664481e70b2e2d02018cb3100e615a4052401797fa005a017c42d03a62464148892317be1af43a5872b070100866b288ce803f27c436889610df20f043bc4001800210944f940118a7e13842d9400b911e1762000c00b003e00044f98011004209444f787b513e9004601889ef007a0a4c0668011003e0004005802f13ea20344f8811d11ce2abc4148c510df232ec5a889f312c203640f580350016007c000802f13ea20344f981eb106a266c47380cd00223144557882901b200c45ff89f1023a1fd44f7803d0526258437c83010c8e088458d8b01032a29dc02b8c0b086e09cc614403598021bcc366812d19de183c0e78b1b0d4e0aea018c01f00160004008802f13ea27c440689f313b627b41ef84710151004600f89f1002227ca017c9f30062007c005800111ce00bc557882918a22d4421a89f113e625844ed85eb038a2bec6008301026900c63da89ee805f27c44f98011003d0006005801f005e16e44f982f9000200c401680cd0df200f414984610a6600d43f7803f006a00bc00089f3006200b400f838d00aa057a01fc03f087610c430181fb121a0c3c0e18163024204640a589db0286067437886170e92121c4fe8c3d0e7900fe230803d0c222b2406482c701e603c426e854f0a7e1b7c4fc4035800214cc230802f007a27cc4f88043034500be01a800b003e018c017895b090600fc47987c5169a2e72017c01f006a018c21b819f0876018400089f3006200b44f882af03e6051c2a7853f14c200bc0d782490132128c5a285ff097e093c56181710bad018e03080010a66002c01a8461006227cc01e829300ca007c4f98001052600f4299800b08c200c42e28b2100c60594414880280c72bec031406593e2))) (q (q (ReplayFast.packedGroup 6 0x1044f94005800a20d401b804713e1001602a800113d6001433b8597051e079c589807313e60144004847d11ce23cc02d855109a200440b2832308a20be42dc8475009604ba004c03b000227ac00289690dde2c4c4f985970cee0a3c0f380730dda1ddc00388350e4a263c004846117b6115c00688cd1166071c4148981007216e42a3400d8002001401d89eb12d21bbc41a86770dda2c4c00387770e4a263c26889f300a2165c14781e700e61f5400687dd151e2774164893f105206bc55280530056114403e8ce7038e0fcc042405593e2011e4f989eb000a01060f58051070a014c0b98b3b0276078a008c4d113d620a45a681af064100361698a2a80131f543778677001207dc6018750800b19dc41a803b000227ac37c87f5012a00dc3bb8c1d000a004400f800d155e25842e98703169900360208095000e00ec3bb80110e4a263c37c8001106a00dc2cb846117b6079c58989f30d5a19dc60e89eb051e20a4284851f058624f429e807312ba204c0a088230fba126c0064041812a001c3bb80110e4a264c4c786f9000220d401b859708c22f6c0f38b1313e61ab433b8c1d13d60a3c03984570082230c0e38451118e168c17c85b900ae2ba40238865059a01e2020c59708c22f6c22b89eb130200e441182c70a02204a00fc06f13dd004601d80950df200140008835006e165c2308bdb03ce2c4c4f98677183a001c4f5828f003e23c44798073002220a4189851f02ca0c8c17c85b900460bac45880590082022c03e87cb088200d40e087110529004601d8b1313e602540028001106a00dc2cb846117b627ac14781e700e6115c003801f01ea19dc0d7805511e6001c00f87770df227cc3fa89eb051e24bc5a683010782110432c80350286022c3d1806b00221f6c375803d0436099412f806100bd01560b28b9d130216e401c802305d5001600086f9012a079c4f987f50eee27ac1478677106a165c581806908fa239c4798091169a16ec414892f0602190422081af006a022c03586eb007a001402a805e80d300ec4f980010b2e27ac16786f9012a2c0c22b80f503ce19dc60e8777106a00dc3fa828f00e21be44f58aaf18a21b444b08cbb1052036439d80690e0e112435340718122024c01d8091104e19dc4128815162627cc41481af0b761184000859713d60b3c41a8b0308ae03d437c8301006a02344618a17038e11442d1816b05f2015c0388707008d024e2308829169a024c3558431025a1c042c98241048e089c4ec87cf0b6d025601d89f30fea00044f586f9051e19dc41a859713e207841678b0308ae02544738009155e31445a88cbb1052209406c87850baa01a417482e705ba000c01c89811186071c4638385006a328412a883b13b9025601d8b1313e600042cb89eb13e20b3c41a8b0308ae1be433b80911052209c41281af102a02544f88091104e20942ea89f3105206bc2dd80010b2e27ac16788351606115c07a81e10df219dc497833b0602023421881c708a2168c02b809702d60be41b68b84812f2d0434880a10695025604981c708a2168c0b580570b76118400089eb160603d42cb82cf13e61be44618a1705f20e1402380710e0e00d2049c46101722604432850100720f34411408d88c22a2c4c082d90072023452540918b7600ec4f58835162627cc07a80010b2e0b3c0f086f9051e19dc0b28b9d06460b0c46681eb070a00d404785530a7a25044bf8023129a285403488b10fba03fc080830d0f9d023e1c28199011d000600089ea80bf011402f403b93e6165c0f385ed0a0a0ec41d7803a80ef165c000807716060b3c664408f80022c0c05c408d80022c0c1634085825a1442040c1dd171501fe0778ade80f7265c3d94079853e280a01bc997000e00da03bc28f094e12ac16e81e519ca0b6203ac9eb03ce000440f89ef051a323c504800b006a14cc04182dd030901be00589ef037a00d2032c3fd05c60c42031c535122d018621f8cfc806f1ddc35740178b2e2ff45f48091186e27bc01b881f08de12cc1228b8f171a2ca4351810314aa18fc00b8c4b059e0e2c01b8c751a2a287a02ec00117e22c6a002cbd7108a00142a98b0f05f9016e03281290b25015601c837708a2113c4f689810cee071a023ca7b031a2eea021ccff06f20134477403d83ca2b7416c403786522ff440f88b4806b0a3c4f78b1b0f3900c64f989ed089e0e0c56582ea805b27cc51789ed16e61c12011c47d11ba139448b8617004614d4088402b80020794695402996f227b461b842f179a2aec0ac8be2804b30dc507845d0839005656285c0801b27bc14e803711822882003c00713e5002e2cb8214800f00344bd800b0a8a26f42a7853f0aa627ac00389ef053a00c417c897d0b8e00f401289eb000e00544f68ba913de00b418740258a7a24f44a386fd0a6a079c212893b0176261c22b802513de0a7421b8859179627b40578113065a1a62012c33f06860c642ac872f08ea01f42ed80d1058201740878a8c802b002c2a288251052001c4f789eb007a00344bd89bd0aa2154c000829d006225f42e380150016079c2a289bd13d6001c4f78001053a25cc4be8437015e0ba45318a08802b00540458441169a0cac36588610a0204ac3078619039e1fca00ac1e71052151400a80af13de140409586fd150e085c10f805b0ad2035468c401593de) (ReplayFast.packedGroup 6 0x27b44f58037002900f6000857280671184000801905c632644f7803b0b7227cc2cb80150aa200cc09e84de802b009c17c85d707a227ac0068617128220a406c85c306da0dac298854f00ae005201dc28f13d5005601d87fb002900ee4f88bd70bae01941e986c0800f079c2f285b5000d00de26880528067154423a82f9063218f2002cdcd0a760012017c9eb13ea10d417387de805730bc03a870c805322c44f5402792a2018a002c005005d008e002842280430014300401f800a038a00cc0050f6d004e002864e80230014583400b800a234a003c587000b27ac51b89f308c200042cb803b000a27b40f3800713d62ea4005801117b6296c29a85b9051e113c17c801911ce004c47380f705f214b423089eb051e079c2a985af1026124c58b807f0f3e0fac0858b6e802725044148013162e164c26b81230286328c3d7804f0c45006629a81e7000e27ac14789550a0224fc4b0882910261c6c58b40138032007434c401191ba27cc24a89550a022584409400b88c200144f6803b13d62ea4003800b11ba27cc0f580350b2225440088861128a25845c1400b88c227ac002859717b600444f5800108c2079c147859700261184000859717b627ac00f800513da2ea400c801d13e6113c17c837700921a641b28559182a0a6c196800a802701cc411401193da0004147882913e6113c06c86990f5a069c0278332801f00e41bb89810f0a230c688400b88fa27ac2cb800b0ab2048c03f8aa28017115c2cb89eb035e260454580390a9a2a8a004c2e909561c4a003c9eb051e0032002c9f3001227c400389eb01ea000414781e70b2e07ac007808b010601f42208035000a20a44138a53169a0cec03d8303057a1fec23286cb08c22f6c09687010f4a115c5518593076e096c02284e100c2168a002c03b13d627cc0f5800f00fa00d4002805315c2239c4b08a90800b000461b803b000a2c4c41a8b6906ce0d3c4f589f303d6003c03e8035001616446e6842b0112353c00489f1011611040418379189633fc0268d8d03ce01d463b859717fa0d843fd8461180e275402d83bf08ce0044473833b115637743198d650a7616e468a8cbf145a008c0338a9905d617444ef89190522248c5ef874b0bf20e042f88def14222cbc6b68c75143e01fc0144011807620d400289eb000227cc00780830b2e079c0f5807d006a002c2c8846100b6115c2158a91127e154c4b0853510261a5c2ab80391302156405684e501ea0a3c0f388b104fa179407c400f93e600ec41a81eb001627ac000828f03ce165c0628ad713de003c000859703ce27ac1478217025a002c00489f1104e004400489f114a620a44f98835162627ac000859703ce0a3c10b81231686031400380f5060219c432c82bd00e61bac0198457021a031c3d082f9118610c41328b7680232d3419d8c26801f10ac2c8807300b20fcc06382eb006600f418084610df60cec49f8557162e018a005c9eb051e0032004c9f3007600044f58005051e20d40068b030b2e0b3c07a81e7001600fc4f58835001220a4215800f007627ac000800b10521184147800d0b220c6418985970606004c0408123007a164c008855312c2023a008c247048220a401d89eb01ea165c548850b10f625d447880d705d221b451784e1083605ac59c8a570611003e1c28558801327ac000800b0b2e0a3c0f3801100ba2fa401383030026003c2388081015a048c01e824115e6012c5b4803b106a00145898cff1a9e31dc0008c3700122ff41dd837b1a42301c1df807510a610bc0ed84330e6a022c4f5804d08ce165c1678b030716182407a8d8d03ce230c218842b017e20945a68d15171a336c2208a1f1aca008462684ad1a020e842de89cd05222de439f842705f637341bf80370bca1812013c9eb0002079c2cb828f001a2c0c1678457002201745f4805105fe00cc0138a8b005614d42d18451038e19c419d886514bd00ae01d8835000a2c4c68a89eb085620942188435118600040058b030b2e0b3c22b828f001200341c5860901ea363403a8c7701b21e1417580fd000600ac0008005007627ac5818597059e0bac00182e901fa353c1c58c77186e00245fe83bb06f6348460383bf106a2c4c67f8bd300ce0134233828f001a18246c681e700ea1ef44298cdb085a2da421788f3143e31d431b8291084e010410b80cf025a126c2438c271bd62de4626839b077a229c21c8c35006d00ae52f85530e7e37340df8b7916d2011c6f58ded09ee126c27d859f005631aa028c9eb00220e1416c403f807e27ac03e8051168500fe02a84350862285c2158829002200fc2cb84710102078c111851a807f2c0431a82d90bca15b42b88519008a0a945eb80d905c614d42968b4b19762e140ab803f16822be44ba850c80ab07c42ac804a80a327ac1478bcb0a3208940ef404b800227ac147800d1606165c16784570022079c4c0808d0072239c4b08bd712aa0362023cd4f186e2ff41dd837b1a42301c1df8cff1a2a2f4c03389eb009a119c6b285d11232214c2178a1f004231d41488d6d010e1ba4659803711460e6c4548c4d0c4a1fec587404191e620d44f5808b14c609ac4bb863a806f20fc2fb87270e9637bc2fc85f1070100ae2f2854080230ebc16a400b851e27bc3ce8bff003e002c29981670ab201da006c9eb0dfa1b943ce400993d6)) (q (ReplayFast.packedGroup 5 0x7ac4f58037007600042cb80050042048c10e84f113e6002c1bb8019164a118417c802f000620a4003843706620cb42098839041224444f6400793d60034005801b003a165c01d802908c203d400380f880070014010830313e6002c1bb89eb0072006459282f9005e003c68a8001186e2da41b3834f06c2301c5fe803b0b2e00140108123043a0c0c00684e309c227ac005801b003a03f44f983770072000c00c8b2508c2007c17c802f0aa6153c2608cff1302010c21b843108762dbc1a68c6b01ba042c625803107d6275441c8b79141e209455d8cdb0056008c24a8008801f287433189ed115e260421b8ae90ce22f52002c00d09c613844f5800b0036007407e89f306ee00e4647800100322c94230801f1a9e30dc5b48367069e0de417c8d8d0632011400289f300320ec40f5803713d500165fe8361180e34541b4836b0aa6153c2608451089e0f444f68b791af233fc5458043157610dc21d841316de1cd401288b901f220945e9867700da00440338c7703a217bc00b8004801b27cc00c83b103d627ac01b801500020064230803b0b72165c30b800f0a662fa401389f300160ddc4f5803908c2005401d800d0b72185c0078535128220a44c08437104a255400c8b25003e165c04580bf0022011401081230c72164a013c4f1042e11d42528dcd004d00461bb801d00360be41b5806d08a2113c3a488b913da030c016400f88c2000400a803b001a16e430b89f300160ddc4f5803900322c9400f81eb05f2165c01780091b9a164c008812b02460c640228be91516009c218843b017e022c102806d001e1d2457c80330c2e183c0a18ac506d60f6c11b403393da2a4c227810906dd009e4f9800b008a0c64000803b001a0ddc4f580390032118400f8b6906f214ec5458437086210ec4f5801b003a03f46478003164a0be46c6802f06d20dac2a7853f08a2113c1ee834d117227b45bc8047072631da004c00d13d617bc67d88fb0f0a260421b8008802b27cc4f58019076207ac01a400b8002165c01d84610016006401e85b913e60be44f582c7002a202c094821d016a035426b84df11ae154c00685ef0ef625541e68190802b00042cb803b08c2002c00c803d058e0ec44f981eb0b720bac22b82e3193227bc00a803b08c2002c00c803d05d60b1c1718c9913de009c4f982f90bae0f441e98457006616e42eb840300ca05f415989eb001a185c4a0882901b20dac5a5805707da037456289c88067000400c8b25007616e44f982f90b2e27ac23082c705d6115c17185d719320f4c1e8840513de009c01989ed01c2013c010812309e2003430b8aa3128a23ec47e886c802b) (ReplayFast.packedGroup 0 0x262c4c0f389f303d627ac00c83b1006a1b944f980190762))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080050000000800010000000000800a0008020000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080050000000800010000000000800a0008020000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080050000000800010000000000800a0008020000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 77, 87, 101, 103, 115, 156, 175, 204, 206, 219, 235, 250] 0x4000800080050000000800010000000000800a0008020000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
