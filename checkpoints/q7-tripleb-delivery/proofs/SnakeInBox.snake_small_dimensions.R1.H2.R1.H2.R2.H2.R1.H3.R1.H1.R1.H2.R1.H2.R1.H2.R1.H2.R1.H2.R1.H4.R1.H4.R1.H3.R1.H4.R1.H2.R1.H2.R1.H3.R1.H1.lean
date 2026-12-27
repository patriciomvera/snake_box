import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12d8aa)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5788f)) (.fork (leaf 0x14e29451883) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122814)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe7dc8250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc7d8830e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfe5f525e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xee19c2b847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeedd63aa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb7d68236)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x12263d272)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4581300)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfb5ef25c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0x10c147) (leaf 0xe05b924c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b434)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2844f897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106605262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeb5cf252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xcbd9031e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625449883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x116e2626c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12589a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10c611266)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c828)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x125e44274)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf8dea25a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b724c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x110619268)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1318b2)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe95cb252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11c63126e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xff5f73ec)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe3dc037e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba354668c5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11562326a)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd8daa248)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10a60d418)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12781e)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10760740c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x139842)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcdd94242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744a88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a626c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c678cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422744c821) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10d613424)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11d88a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1662ac51883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1348b8)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x103e003fe)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x120810)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfedf63ea)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e2226a)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd7da8248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8d6a236)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x12363f272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21d42a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11f80e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfbdf025c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x106e0640a)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x121892)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a233c668cb)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb024a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x79072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf3de0258)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbdd742e6)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e8ac)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd259d338)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105e04262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea5cd252)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1388c0)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcad8e240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2844e88d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a228448889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3946a8c5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13683c)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19226444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4f01e)) (.fork (leaf 0x1722644a889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbbd702de)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x125643274)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc758723e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfcdf23e2)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x113e2026a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x108e0a264)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e27c4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d5254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10de14426)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xf5de4258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbfd782ee)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf75e725a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2344580d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdd5b3364)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x134838)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x122894)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x103e00260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc8589310)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x114621440)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23bc758af)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x124898)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b826)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb8569236)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x122e3e272)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc4d82302)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef3dc)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe05b9370)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c268)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4781f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12a824)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121812)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16625c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c6b8c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11762726c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdb5af24a)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10ce12266)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12c8a8)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbd5732e4)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x126645274)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12222408809)) (.fork (leaf 0x1762744d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110619430)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc3585b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd1d9c336)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe9dcc252)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x138840)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xca58d240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744a81d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16228448889) (leaf 0x14585a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da394668c5)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd95ab248)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba56d236)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x124e42274)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c868))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12789e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11361f26a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1328b4)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1398c2)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xce595242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x102dfe260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac678cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdc5b1360)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844e891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbf57723a)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf85e925a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdedb624c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be35c4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10fe18268)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd159b244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1298a2)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2844e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc024e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x114e22442)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23bc738af)) (.fork (leaf 0x15224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd85a9248)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e891) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10a60d264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x85)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf05d9256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb956b236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x13a844)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f88e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf03de)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe0dba372)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x107607262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11fe38270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcd593242)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe65c5388)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac668cb)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10d613266)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf45e1258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d80a)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13b846)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfadee25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101147) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11161b268)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x105e04406)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeadce252)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x11de34270)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcb58f240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x128820)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c678c7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1368bc)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1922a444809) (leaf 0x142854))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12581a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f899) (leaf 0x154878))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1338b6)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5d03a)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf25dd256)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x125643484)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12f82e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11518f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x113e2043e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd65a5348)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x152874))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10960b264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11b806)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1035ff260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c738c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1378be)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x14227448821) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12d82a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc05792f0)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12964b276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4c5ee4eeb9dd62bf27aeceeb15f53d6e7758af89eb33bac57b4f579dd62bd277bcef715dd3d5677b8aec9ea73bdc5754f519dee2ba27a7cef715cd3ba67748ad09e9b3ba45674f4b9dd22b327a4cee915953d1e7748ac89e8b3c345604f439dea29aa7a0cef514d13cfe77a8a669e7b3bd45324f3b9e02292277dcefb14713ce677d8a369dfb3bf45154ef19dfa28a2783ca1b1e0e3bc45064f379e0e282279ac8eb09393cce474828c9e6323941414f2f91d204ba796c7b313721eda795c8a9099e1922794c8c11e4f1bcc40d4f2591822242791c7651e431f743d84f1f8c1a26043054f1d85de3b0a78dc59b0c153c662b8857312013c5e5fb8bf91e2b1bd44784f1397b23b445ed4dc391da03746e180e29e2314243d84f0f80d2018a6e6c2bd1b9a0b12725c2d9065e0a1c1934eed9482290c773c4d100ea23ca774cac51d9e2b1a77bcae30b4e2b92779cad312762b52777caff02a22c02775caf11dae2bca77cc50b017e23ba785cab1155e24d45424f059532033c54d4f0d9e1a2aac54c8a9b1dfe3c347818ef515563c1452d8a6b14fa3c3477a8f0115563c145568a9115262a1453c8a691e16296277fca6f126229c2782ca9b153229444928a529e1b3c347828ef514da3c0c52f8eff149e3bec51f8ef91dd63bbc7798ef71dd23b9c6cf8d9d139d3b9e77389dc9dd33ba44f54ef79dee27d2779cef314053bbe7778a129dd73bac5114ef99df228c2782cef51e063c0477d8efd15022a0c5378a7114d6296c52e8a5114a6292c51c8a2b1e0a3bc47768a0b141a281c4fd8e4b13f13c1650d8a15142e03547824f0d9dea3c0c7808a95152e2a147848a7d14d62974785ca49148224745214f09950a29bc4968a709e0f3c1c4fb8ecb13f13c1e77689fa9e0b15544764ef594c23b545314f039e023bfc5264f019e023c0c77a8ef11dda287450f8a171416283450389fb1c9227e2781cefd14593c0677d8a3a9dff3bfc77e8ef9145d3bfe77d8a3c9dfb28947698a269df728cc7668a349df33bac77a8a209dd73bbc7758a109ddf3bcc7778a009de73bdc77989f29def3bdc77c8d9d1b36273277ccee713b53bde77489e89deb3bac7788a0e9dd73bbc77589fe9ddf3bcc77789f09de73bcc77a8d9b1b32272a77acee713b13bce77489e69de33bac77689fc9dd73bbc77589ee9ddf3bbc7788d991b2e2722778cee713ad3bbe77489e49ddb3bac4f68eed1dde36546c989c49ddf3b9c4e94eed9dd22782775ceeb1dda365c6ca89c69ddb3b9c4ea4eeb93c63ba647489de9dcf23944e84ee5801225dc0054ee3801225d40054ee1801225cc0054edf801225c40054edd801225ac0054edb801225740054ed9800a24440034ed7800a243c0034ed5800a24340034ed3800a242c0034ed1800224240014ecf8002241c0014ecd800224140014ecb8002240c0014ec991d6239c47e4ec791d2239447d4ec591ce23ac47c4ec391ca23a447b4ec18016238c0044ebf801623840044ebd91ba002a75dc8db00153ae646c800a9d6f23540054eb591a2002a759c88100153ac63fd800a9d5f1fe40054ead8fee002a755c7f500153aa63f9800a9d4f1c040034ea58dfe001a751c6fd000d3a8637d80069d3f1be40034e9d8dee001a74dc6cf00053a6636680029d2f1b2c0014e958d92000a749c6c700053a46361800a9d1f1b040054e8d8d7e002a745c5b3000d3a262d880069d0f16bc0034e858b5a001a741c5ab000d3a062d480069cff16140014e7d8b06000a73dc581000539e627980069cef13c40034e7589de001a739c4ed000d39c627580069cdf13a40034e6d89ce001a735c4e5000d39a625c80029ccf12dc0014e65896a000a731c4b30005398625880029cbf12bc0034e5d895a001a72dc4ab000d396625480069caf129c0034e55894a001a729c4a3000d394625080069c9f11dc0014e4d88ea000a725c4730005392623880029c8f001c23780049c8b001c23680049c87001c23580049c83001c23480049c7f001c23380049c7b001c23280049c77000c23180009c73000c23080009c6f000c22f80009c6b000c22e80009c67000c22d80009c63000c22c80009c5f10c40044e2d87b20022715c389001138a61c380089c4f0a7c0024e25853a0012711c29b0009388614c80049c3f0a5c0024e1d852a001270dc2930009386613a80009c2f09cc0004e1584e20002709c26f0001384613680009c1f09ac0004e0d84ce0022705c2650011382613180089c0f09840044e0584be0022701c13d0009380609d80049bff04e40024dfd826e00126fdc135000937e609980049bef04440004df5821e00026f9c10d000137c608580009bdf04240004ded813600126f5c099000937a604b80049bcf02540024de5812600126f1c0910009378604780049bbf02340024ddd811600126edc0890009376603080009baf017c0004dd580ba00026e9c0590009374602b80049b9f01540024dcd80a600126e5c0510009372602780049b8f01340024dc5809600126e1c0490009370602380049b7f00a40004dbd804e00026ddc025000136e60028023000d36de0028021000d36d6002801f000d36ce002801d000d36c6002801b000d36be0028019000d36b60008017000536ae0008015000536a600080130005369e000801100053696000800f0005368e000800d0005) (ReplayFast.packedGroup 6 0x3c2c7a18a9115523c345614ef39dde2c2a88acb1d163644547798b0ca22b3d3456e8f551eba3bf67778b089e9b3d3477e8efb155244547a18a929dfb2afc77d8aa315322a6c55e8ab1126e2aba77dd115151e2a3478491179e7e29d288acf3f1e8229ea79fcf3f222a445c77d8efd22263c1a88bceed148d445687d8a56a22728548328a16a2232f2c76d8bcca21f301476c8c06a21b304c38f8c14a217442c4768cd1070a333a885cccf20223342884cd35079e34da883cd61214e357a79dcd811dc6360a882cd891dca362a7a1cf4114fe3d0c87d8f0314b53d067a091051dda3cea882d0fb14b13bbe57f8eef11de1774580510383ee0774880c0710f8e23ca87fcfbf1d8a1c443d850fd91ea3f747df8890a1f729440438a52a1f32abc558857f0af23b2287bcc4118ae30d461e50f580d6018a879c8f305b209f418b50f191ea225c44c876f1fb943be7648ed51d8d43b647a88a50c5a225a875c8f50eb2427a874c7171fa5439e3a48900a1cb23c43958735091e43847648743120143863a090e0a1c7211c4dd8840a1c31d1c76450df90aa211286ec4f908fe11e286dc5510a8d43662d380870c9e079286bc8ed214a435627b84f91d89434e3838853108943467d58ec4a19f181c7408e5f1d91433647990c9137e1df2865c80d135a203a864c77511e53a063018e810c0d431e16a82cb1d8d431635b859f0c05430e1e78dcca18300e416a82bea17b10b485e90bfa0f201f476350bd824a41ea85dc19302c942e60f581e51bfa3cba85bc8f5112226fc44b4f1d85d63c7285ac841133e2122859c40111e942c63578556a15f23d44608890a15b0c7c70f8324a157053c1e38168a15305442e388eea14f229c20988f4a14b23b42ad8e6d2147159c76450a18332066c761509f9146226284ec3bf078623fa84dc8ff048e07cc0f55099923e077a84bc147212b046c0be816ca12707d408d81e0a1233dfc76380370191423e20a81f903b9423609581e4a117066c03150898e261c647625087815202b4761508587320e5c761508387820f1447f508191e61b7c3e18759114641f283fc8f30ef626b43be4e6d91da156c7368556a0fb1ddc479507b83ea07b283cc1e503d637f483bc1f71d8d41d62bd857d120141ce4168829104e20ac76485750aee2402838cd1b105e3472837c79f0f463b22836c1db1232077a835c8ef04a2050c7d350698bce05ac4a18164a0cf1f643f18900a0cb126c478506385120cfc1904ff1884a3fc2830c7710a3a1ec282fcdfb1d8d3efe3b88fbea0bb23bc2df86430cf5416e22688ef0a121a4c2dc86b30cf941663858ec4a0ab1dbc82a50579ace10bc6b450558e161eca825c8ef0d26412a829c4fd0f79414628187710f65413e47786ad0c7a19fa826c6930cf5412e47785b909f61abc33e50358fce40d2824cb371699411e5c181fb170941162b4856b201d410e3f287bca0830394476503f8efe23ca7efc8b71fbd3f1625e8fc4a02f1f3480b503d843e23ba81dc81d1362208281cc5bf206f16342c350358d7a237a738c5a1103539ae7358e710ab940ce6a48edf1a9540663e69018a063255410f502f91de09247ec502d992a0cd464b502b85b60ffa814c2db0801409e476892101c140966358c80a047337476e8cdea04321dc42550159ad6405280fc38d07f540764b38402a0371bb440f50198e0a3f4a80bc5090e0a1ed27f7cfef1ae940567f78d72a02720a44138900a0231fbc4784fb58b6e16847da500f917a22d4480500d880a254c1fd5007a00e1572805c76f1fcd4026477822112a23f1a803c97d0abd401645e86b511bd400e29185290ab940063f784991fc53ffe27b84ba9ffb16447644ffb88223fe60ce84009fef18bc2c34ff5882210027f9c6130c2e24027f8c19d080d3fbe6b78ee11ae13fb62d2881a9fc73f8c4764feb8f9a3f4a7f4c4510f9a1c147e94fe191da12647f04fe78c8a190c7624fd58eda3f527f2c8ed0a4a14cc2ae4fe38aae26242ac4fe191da1abc27d85569fbf22fc4804fdd8c8218fc7624fdb8b8a211a7ecc8ef03623f1a7ebc5bd10953f563b58ec49fa713f43f287b49fa3069410f4fcf9cee3b227e6c6eb0e553f2e478872d136a1caa7e4c22111dd3e267c488f29f8f08744774fc58ee2190428184ba9f871d943ee87ba9f831abc33e4fbf8ede3b127dec8ef04a2089a7ddc22711dd3ee61ff88f49f6f1f3428485429f0b0ab47c24fb59d9e18d42c585869f6723d431a8fb19152224a7d7c12303dd3eb6477822f034a088a7d5c5a10c053ea60cb82269f4f089c4ab82209f4b0ccc1978ec69f473e8c47f818f02fe18127d1c183032a18127d0c331083a0c8a7cfc5b71f053e767728879117a237a7cdc8f5113e22d47cb4f998e5e26c43994f97912e23d27cac73d0e723b227c9c8c111e93e4621183fa9f1f1f5c3ef89009f0f1e5c7c34f8d8f8a1efc4804f8b85f20bec7614f899d4e1dec7c3c79b1d913e161528ec29f0716842c34f818c1a26543034f7f81d203ac7634f7d884a020c0f24f7b92b219227bcc42507f53dde36e882b10153dd61fd8f7385ea0bcc7614f7183de24fc0f54f6f8e6223c2753c8f30eee3a9c3bd4f6d85ca0b847614f6b85d20b9c7614f218e9a3c827b4c74d0f6d3d9e6c88da09e273c4c5f24f659e262f8a7b1cf1317c13d867898bde9ebf)) (q (ReplayFast.packedGroup 6 0x3264908cc87241f31cc906cc612417312c89bcc371e2f44346114f4997ea3d227a8cbf31ea13d4e5f88f52a21f2fb47ad510d9ebe44348878beb1e2e2fea887d10f181144368868c169e272eec7894f6597723d927b1cbb71ec544465d98f609ebf48247af9111176244dc5e05111a2222f3a904cb9b240f2e1c902cb7124072d74900cb4b21cf2cd47a3cb211e9f3bbc5874f57956a43ea777d1091dde3d5c7a78ad715663d1a777ceef1605442654e8f3b94e62a1a79eca071e7944165028f3c9ecf3d9c8828f3b1b0d44168828d8e9ecf3d9c8848f3b1b0944268828d8ca06740cc6a391091a7940ce8198d50a227444c6a291091a75444e8198d4e9e6f3cdc6a191091a713cde8198d4c9de33bc48858cda9de3408c6744f399e72442c66c4f39a046339a776ceed22163352776d02319c53d267a48eed1e2e300a776d10f18213d268868c1e9ea33d447a48f1718013d268878c0e9ea3443460e4f539ea63d4478b8bfe9ea3443c6064f53a21a306a7adcf5b1ea63c5c5fe4f53a21e302a7add10d18313c4e7898f5b226e2f227add11117ad3d967b28f5b226e2f1a7add11117a93d8e7b18f5b226e2f127add11117a53d867b08f5b226e2f0a7add11117a13d667ac8f5b1e962b6c7a94f599dde2c1a87dd0fb1eb23d447a48ad8a1f73bbc5824f3d9e7a43ec7768f391de23cdc88950e18b1e18d48ce50db998232fc86d8cbf06ee330286dc7c911e54046808838511d9435638990d521123b34262876121b612ea872c65511e2196432d865721ca1b9c764848f0e5e43848734e9191da1aa42ad8e910c093dd647a84211ee947fe47a84251ee9422e766807f211547f676887110dda1b428fdc8ef029e3d128fccecd098212ea8fbcecd00ce018a897c8ef0d5e44ba8facecd013e01fc031509983ea046c84c9092a1bb3b2c86e50bb807242ea81bcecf206d47ce766808300c541ce766908aa13f427c47a507b824641ea83ac827105241d48394ee59dca237a81acee520693ffe7668ffea007400c4765001a00223b2802cee5200947c677288dea3df0a9c1578f2311e147b647a82f71ef147ae477822f1f5147a647a88a511253e0e7678f829f3f3b3c7cf51e7864a258419350f5816a3b3404082dd034643d28f2c8ed1b9e371407351e38652248c19151e18a8a260c2a551df8f66263c3dd51dd91de40f44a38222a3b705a449c816aa3b31af4772887f0fda237a8ebc8f5080a255c1ff5027a04e4102735ce6b11d9475633e88eea3a73b5404e51d1880623d28e7c3fb11e93b6e76d86c4a39b0c3c47951cb9da21b42770cee111a5472639588f09dc73b8c22a51c78cfe23ba8e2c67b11dd470e76a84f4a3831de44794f9d8fc63e72797c5a71e5d46fe7688276a37b1dec4794f999f3223c28ddc73511e146e639688f0a36f1cbc47851b59d9e044a8d9c30d11e546c618888f2a35f0c4c47951ad862e23ca76ecedd071546ae18a88f2a3533b5c2da51a79d9a018a8d2cecb00553b6676c82a0a3473b5c09f51a19dbe0f6a8cfced300b546767678586a3373b6c13451999dc6235a8cbc89511e9465644b88f4a3273b9446f5191912223d28c7c68111dd463644c88f4a317224c47a518981be23b28c3c0dd11d946161fe88f4a307088c4775181844a23ba7d3cfa711dd45fe2ae88eca2fb3b3425d517b8ac223b28bcc55711d945de2af88eca2eb156447651738d0623ba8b8c55b11d93bfe33e88eea22f19e447751539dca115a7a5cf4b22a62ae47858aaf15622aec2b688ed15362a7c544911714de3be45384efb94de146c5385153a2a63bec54d8a991dfe3bec54c915322e2445c5458a731e7a43ec7768f391de2444c79b8a05122a281a77fca8515123bfc88b517194de029c538516f832e45b61258228a2d723bc33d899d0cfd45a6477869320b9459e3e385091e59459605d80b71d85458e4768255008a03728b0cb310c322cca8afcee5088e115a8aec0e311d9456e7658709092e11e28acc6111e35455e42389b7107d444e8898a189df73bec5515107a20e35928aad1071ac5454e77d8aa49ddb3bb452250fba1f629528a8c85f108d453e01c8dd3057d448e15382ab224620fa8a6c08504aa07928a5c0c10346450a8a4c84d10a23f7a8a3c6df0efd451669f88711a81450e76682e521e945065c1865d170944fe64a879d192d41563e690550f661c3c762513d893221a43014e23857a388c15f513b8c42064c76491399db23b1a89bcbbf1e0e2ef289acb8f17222e0c5c28b7712b62dba899cc470e7e3122898c6af0cf144be28b8678a25b3e2c203512b9f7e3cb2894c0bd089e08a2893cf8d0f6d449643b9089107d448e43b88f0a2431e643ca89009f233e4447a511f810a447621681e4a23723bc0a7822d044944662e085c91d893c1e359824f11dd3d16477823320793c260dd81b91d85403680688f49deb16943014f03829e40f2780c11d0476059a786c49911e13d062ec85db1d893d0e76584789dd317542e68ec49def1d6c3ab8ec49dd70cc419688fe9de71ed44de87b0a22b44547798eeb1dee3d345708ee91e863d047868f011e063bd45608aaf158629bc7848f4514e22ac42908a429e8b292452e8f4514e229bc5588aaf14a2294c065854f11d93d165358a5914d229fc5488f05154d3d067a08a791e8a3c2c5464f439e8a) (ReplayFast.packedGroup 6 0x4da6144832f23c54d9e02288ed26cb1f94478536386d60d829b0c0b301621eca9afc5110a2a3b129aec02f23494d6e8bf8e5322f14d662b4856b12014d5e267907ca07f260c81f535591da3b2424790a4a6a723c443b84991dd2433a9a8c8ed0aca13648bf534f805a01048d2534d87aa0ef27ffc4dd1ffd4cb645f932ca01323bc0ac825120114d2e4788877093247229a4c3770faa23ca9a3c03323494d1647684e31fc54d0e308859b0c094c56477824926294d063088ec8a67f0aa41519328a1f70b5415d4f0b98f2323464f4f4d9e9a3c2c87d533d80de49ca8cdc10523354cee6148c3ca67313747625337966206145995335992a0d1464b530fa61e23c2744c59b10423a24305533399fe343a998c8ed010a461a72acef50b4a3952997cb5b16c539ce82090ad1efd41be64a906f192d39e673c8e7323794cb64398ee49ceb40fc73a907ca6571b548e55329835a06bc761532780f2474a992c8f1236e26bc7b753239662187459953218b4a21bc77a8e559caa182a98fc49911d94c768ce8ec4a637323c651531997ce4b945f4531791de094498ac1591f8d3f661258fd8a62721bc77a53119a06344c691530f8de621b48dd530ba61623ba986c87523254c2e119906aa613092c476530796c62dda982c8ed0fd223b4271849922f14c0e261917c9d0f20247438810a60323bc7e3894323054bfe23e8f42a5fb45ec4c39170a5f723b42b284db22fd4be647a81a525ef10448c252f589be45f2979c4cf0d3a150a978c5d71e894bbe34992d4a5db10b4096914ca5d723b405e824b230d4ba605580af1d854b9e34592af0d094b96370828111e54b8e3e087cf20254b86430884d10914b7e36d91fca5bb0f1c01d82bca5b707a449e81eaa5b33b1495d8f42a5af1a2c96ac5b90d093ad675a8900a5a7388c9398168a5a323d4212900ca59f174c0a79116a59b23d42128ffaa597228c47a90a7033a42ca964d1171332471a963c4d90aca158a962c87d1de94b0e2408f42a5834aac8508ec31be2076295fc23f045a471a95ec1f502464a4295dc5cf0b963b1295cc14b1d854ade043808522f14ad6480901310b22032959c37f014a0d82958c2490451433e8e491b71d3e433a957c5c30b7e3b12956c4851e854aae17780ab20e54aa608c814123694a9e2e88877107d4a960fb807d03d1495e47984c71166495a937d16524dd40de2df9036a4af23cc36f9256a547132c2b28546a5431b5c8e5529f884a10bc8c8529d905620b4764529b89a647e294cc8a523154a5e0c092958072476a949c91f23554a460f6892703dd4a3e20890a723154a362e2885510954a2e36c91fca513091412b88fea50f1a9434391d4a50b09f48df5283805e02bc0a291a4a5030a2c8df527f91e6104403591cc9ff73fec47a527d91ea10948e7927b836e06d4761527982fa06047d25277872a0e4c761527582ca25040b3527382fa06047635271817a49be1bf8360a0e7020c0339072a4db08fc116904ea4d708ec934c11902cd499e47a88a323154996018815b2349498e287917ca4c30ac41598ec2a4bf1bac8e5525d8e3a1ec292dc7c906ee23ca92ccca3194a40b46468c6f18f1495e47987c320f9495647785cf0a3e445a79bcd1f1e6d494e67d8d10a4a333ec6864eed99de33147765201993632ba904cc7519113d866268c62a21b443461c510f984a30e2888d111221d3d7e5c48b9c9eb72e245d15207a1ce2dca89bcb5f16e548365af8b789e8f3d1c5a64eef9dde2ca2907cb111651485e7778b22a42b2c44591510ba216485490b8cf0a217442c67e5215a4263bb490a8cc6a42748449098cb0a423482c9088c9ca417482c9078c8aa417482c9068c76a4173c5c9058c649e2f3c5c89b8c4e9e2f443478b8c3aa21b44349038f5b1ebe2fba886d10d184d481e9038f6124122ed2903d205240e2e7a902d203240a2e2a901d0e724062dd2873d0e724022d82873cf4721ce2d3a84dc953081e102c84d4f479e9e3d1c59c4f4f9dde3d3c5924f0f9d9a36a47b58f0e9ddf3d5c7778b12a49f3b340548069035e018a926c2d50e8a1d2c16590eea27718740c5913aa20f23bc2e786af0a2619e27fbc5cb1d9e16842c78ff69f8b3b3426a8fc4a0733b3c32190389e771fc424f510984ba04c279fc45305093d367a68f3ea1f73d3454f90fb22122ada7abcf4d1eae3cec5505033a066441a90fd033243d486e90d921ea497346469352499a2e349a923ccf71a11491667b8d06a48732ec7785241992232a291fcc93194d48f66488ca6a47731ac641523998da320291bcc4318b148d66228c5aa4673d246184f1397523c4a918cbab1e2548be5c08b92a45b2dfc5c9522b97022e52914cb5716d5489e5ac8b6ca22b44545a25225a22a2d0a79fca9f1ead3d367a68f3f14ed3d365398a8a9ecf35e47b34f4b9aee3d9a7aacd791af93d766bb8d7ca447488c5964efda4462caa88ad223222a2cba7accf591629488e9118efd1eba3d547a58f4d15bd488e7ac8b18a4433d6458b4f679af63d9a7f7cd6d1fdd441e6ae9106a43f356c88351559ab2455290ecd5722a940ce6999032a43734c481951139a5e444a90ccd2d22253cde6958f36a217485c6764ef1999a3bc279ccccb1e71408e66490232216335a811d02319c9485e90a92171986442c6695217a046338290accad2427))) (q (q (ReplayFast.packedGroup 6 0x4dc6a039370a8a3221c85488a311e623bc284925b235a4f84a06869322d53e3e7c78324a15323bc2848f2d11e137ce477850922d5510628f851d1d8941568c38929231150fe22688ef0a1250faa03cf1523c5513e38891cb0dd61bbc8f1543f889650fca07844d07ca0fc4a278ecf089650fc7df940f089a23bc1f283ef07d20fcc1f88119280e1a4c82a88ed288237cc85494091dfd5106477869320aa23b49e7944b236a169c477881d1e2a478c3788fe722d5501e0a59407111a5102a03c8ef280e23c48b3940d11e5513e4778ecf1f7e23c4a26cf2d22ce496c8d6544b911a45aaa06c14b078e09fc763940d22d551260b68dcb20bd511e38893daa88b23cc8d6891b2361510e47792af209950fea07844b089a0fa41f983f107de50fca078ecf0896113447783e907e2223ca1d88f0a87f052c08c91b50b4e50fc3b2888b0256207478a91e3220e23b2a20d1b50b4e4f3c4378820a87f3b3c477943b11e150f64118995103950ee71894250e2e1ec49ed901111da50e60428324a81f112ca0788f30eb21134477916711e150de451942ca86b021447654338d1a133c2a15431878e50a282dd05b11dd50be31988a9113550b64058991102150ae31e88c3113550a601d8166a84f1bc48e554259e461f74a11c71721fd506683090fea81f0f1ca07844d086610fc1f283ef07e65062a10c1ed124207a2a0fc11904760762704c509283b1f343d94def86ea4b72a0dc70b254149763d8925d283550660a594191bde04648da5417831a06447754def91de37bca0b868b283937be6f98def03b607646fe8e09047e3e94775941d032200e40b5541791de18cca0b869122d5507647785c5238a21bc946871d28371c6c7f354198a1223baa0bcdf31bde372c0b68dfb1f49505612081d8a8133c1c3559408a82721f4794541191de223c7df85c32389415647785b91f81502604281e4a81f0e9c22683e507de0fa41f9940f08961134477940920aa1a4c0a5940ca0ab23bc76790552485503e9f08fa4a0b71aac92a4f119182226aa06c23f0232372a82ac645111e142482a5409889a0f941f783e907e6502447883b50e3e0bfc181844d07ca0fbc1f483f3281a00e4225844d11de0aec6e98dc71ba23c4434c869302d13c46921888f1e224f6c82d91daa81b4f847d2505ba02223b482d940b810a4622a04c2ff06060b146e68e271d8e4f864778509280e18cc08b81f50242077c8da85d327c208fc77f540791de052c08a91b51bfa45ac346869903bd50168d791ad00d609f4761540380e246ba9fdd3fb1b8642b47635401986a23c46288c532266308488753ff8a224bd29fec8c323214fee47680e900f645729fcc8f503623de29fbcb311666062c9fac1931d8d43ce042831ea5270b6413e929321e5428e2b290a2a7e7059c6ff8168a7e323d446190f0a7df23b48b8898522ed4fb63e687b4a7d7076470081dca7d309fc16253e7893245c29f2c2d905164a1296bc6af25ad4f8e019814d02cd4ab628985c3092a4ab29f0cf070d5607b29efc2bb12c60b0a8d9c8f3236625948e653dd882247329edc7e50a2e1ec29ecd25b20220d243dd4fc18a2e3f0279bced71d9140fe479903f2381490e477850922d5436e86d92429ddb33ac86d8eeca28b451479b510b9e7a33ac86d91052632442c6885023a1b6408a910cf3d2441444698c91109ea74c647a94f51a6323d42919d31924653bf679e8efc9eb33cf47ac4eefa20a3cf477752239e7a488a886d1051e7a4c6488652079e7a441490352039e7a4414901520ba20a4c6479e920a9e2f441479e93191e2e318a90bd1051e7a485a902d1051e7a48145ce4f479e7a44147a34f4f9e7a44147a74f579e7a44147ab4f4d9e7a44147a650e79e7a44148738b78a45348949145227a44a489a90dd145243540ce8a29032a43f451490f5113a28a444a90cd1452431491e6759246a48b33ac9224f39a1b63ce2778d0db197a3bc29ebcceb19e54f566758cf4a7a714042828ec4a7a310a41e9838104b211148a953cf825646d28f5c8ef049647aa9e6c5110ee21ec29e5cec31e3a4f26145831ea78f1a349da4dcb82ce372c0b65131a26223ba9e2c8ef230224cc7dd53c382ba057c76153c18bae44929dfd047171d4ef6426885112014eee4768e41091a42929dccec9253a1b9c40f53b78e2a23c29dac6af0ba21a12995c6ed26554ece8e089a923794ec63af87611d894ebe4519196a75b311c9268c48a6af1f1c9ab53ab91e2126443e91c8a7533c1c355819d1ee14e9e19c834111fd4e964378846a7470a8c1548ec2a74323d431e88c523214776477822f23b93fe647a84251ff14e7e558856d155d3c2e4798c71205a3c2a9cec42d025a079a9cdd29d20754e6694e880ea72f23bc0ac9395849246029c9c6dd1d914e46477824b0146460a9c7c8ef0466053c7dd538d8fba1ef29c5c6e106163b9c83e53898f861eca9c3c06d03ee07829c2c63303664e0e1248fbaa70323bc77f918f0a263f9a9bfcfef243a40549bc537d9e8220fa9bdc7030e123b1288ac8531091489679e9225222a4cdc58f51159dfa445279ecad3023a2b52882d105007a3cf29bccd7f1ecd4dde28884dd22f94dd647887e526a54dce8b08b0ca6e3222c40d4e699cd239948bc536f86f20d82985c8ef01464c2a9b6cec51dd24dae28a84931e85) (ReplayFast.packedGroup 6 0x40f2aa9c5a510de206aaa8c03d1e85553e03981d8aa9b0b7c3ac88f2aa971b7481f50dd9c6a4372aa4c8ef045e02c481e5547a762528a9c9c6b71de950de26585650a914e66451929d273250dc2c89392aa8b0e3c1c894eaaa873484889534591da1fa49a255419be253aa915c7592455437688c90dcaa7f23cc8d5891f235954f620b8ee2aa7721bc7eb553991de40f44979180a457228c7a9522fa45e48ac5c18b8516f6256c5b75537889a42148e755358f861d643de55338e3a2102a98c22f1d6b06941144eb99d723ad27a9c8f52316269c8c6538391de05649c153d5a0262404456880aa1b7436c9ea4ef19de24f52922cef124893d8e7b18f529dfb3bf459f5247a4462d029ead3d5248d3d269ea8d04a427408c64d8cb49ddb3bb498c91051e7a484a7a8cf5126323d24619552f9ea230ba9ebcf511859408e81193d69e7332e479c54eb818253aaa96cef909fe23b2a95cef90a3623b2a94cef90a3223b2a93d03b11e1539e71f94e6aa4b38d4718871d29094c9e6db9326a78f13ec9e3552388a208bc058815925615486376901b132e208a7b8c42d00fa3dc46f68322a85f1d64a17548185da5202772c8751dc94eee71f93baa6571c0c99552f18ba24bc2a8fc4fb0d4a15a48b8551d8ed6497a943d28711dd546e47a88a31125499615692649e1f368c78754cf808a533a9f2c2a5071e4f92a29c49328a54ffe3b393feaa331d14863874b1e6d518ea3188eea7674ecc47952c9a59223ba945c75725153cc69728f30a41f4884907551785b20caaa8ac7c709fa1edaa89c8ed00f24572a88d01320ea1a6c2a3550f8b4e169412581eeaa1b1c7438d8ec4aa1723048c6504191da41044979188aa130e3c1c88ec2aa0f18cc8c55505914623d2a81c5092a031aac31e92eea9ff3e148df53af91ea1d4446093aea9fb23047cb54fb996e3ce2a7cd08911e153de24c8602a9eb0f347714f69817a3da2a79cec51dd2167c31494e49ed33be47b454f19ca21522a77c8a3231953b624b90cea9d7030c76154e981620322a73d29d0b26202aa72c58f2339538e124812703dd537647894dd2695538647a844f2165537e4368f28a9bb1bac9a954db889e51e2a6cc47b1e853da63e38f68a9af02d405c8ec2a9ab436c92254d3984230a2a68c8ef0d561c742e894bca99f02840a2935ca99b5284a5288fea9973d3c7a39049266e2c7aa64c7c70f6d376e6ed8ddf03b9531e388871729695316436928ca987327ca60d3d71966408aa5fc693295152f6a5a9116a97720cc68e4de981ee15b44764de79bce37b40ee4de39bc637a40ee54b98a8e25e42a453418c2a4d02a5bc5c50d261a14a5ac63b0c723b12a59cdb71b6a36bc83b9326a9632ac455780f7273e23b2a57c7150fca1ec2a56c8af233152ae477823f29533bfc4d291c4a94f1c54a3c54a5988e0b4c62454a38db2472aa50cc49059e311a900d2011dd952763ae949ca93f3bcca4ec2db11e5526e38d8f40a93323bc77f91c51e0e26940f550598e1e4162a4bc8f5230a25a48e8549591e21f948dbc499236d524e47687e522f152462ec883ea91f1f943e387bca91b05bc48b816ca31f23bc88b898b231d522ea358ec50e361ec2a44c50d14e23d3454d8a99273e028c5428f569e4f21b479354698a06130c3159468a90f05240a68ec2a90b21bca41cee9107d520616d88f30eba459aa3fc1d91bca077aa3ecb7717194c4690c93d5262151ee3f288eca83b1434a0e4fc39e4626347e154798f7626343d8535791524d5aa3bd35711e551d64528810a8e71c6c8e54ee58d7a3b92993cf7f264d41de0fa9076a8e30b8ca37c411080d51b62cd887d0c0a2674304546b8ec61d9c76254698ece13848be5467914a4e62a2dc15f1b460ab4018945aa8cb00c415e5463a30224ac7e35461a53a2082803d00711d9517e460909ea8bb092c0fc841d010a07aa9c4c7592711516e76190872349516624b85bb28af11fc7a15455a0221f946e153718eb23af63e387b2a8a716ec86e508d885a4232854c11902e147c6120822f1f833f04477544d846605a2a11d4230f613aa6160895f057d3e360c6819111fd3e3e04091a6a24f027c0508ec2a8a30464a2854119c46453c763540fa4b61edaa1fd3d51a05514622688ef0a125144a1f940f089a112c1f883e507de0fa41f99411111a223c89383b91f1d449e11d940ca82323bc8b59411282a08fc0398ee711e61d64a0692c90d0e1a5435888271052404c8938f8d1d5241fa7c7c8ef0b7218cc83686451d9e46d40f1882710523e3c77f86a30d6251348088325284a23c2a26c7b7224e51327c7c6330cce5054343869500e623cc7c7912710f647c27c7d0111f1d50463458691281b052ca18544b8d1e216c8cc508180e64202a1dc27f1d8d513692d88f300e646baa28c3ef07ca112ca1f83f107e60fa422688ef281e51444478509289a0fc41f983e907de112c226940f07ca50fca28888f11de1424767943b11e15136a2688f0a8774b7ca1d8fe6a7c3257c8d74df389963b22a28c8ef0a123b3ca288df324b61f1c8d688f327c2512ca064df39be604644778509029646d42d38ecf0d1a1a6434b869303b23b9ca08812b21521d947df882b105a514c83a90a31d7a4dc447654538a92120c1e38166a82323bc2848ecf24aa3efc79688f0a8971a4ca2594111135)) (q (ReplayFast.packedGroup 6 0x4ac60ac92b0ac53113caa456278bb24672b12c81f13662082b11c11d10115846477822d11de0694781537981f60b3476e53cf9b9237441604dc79b8e37041604f37867e1e7c79b52c3892e4b0a879c42d21e54b0e28392c2ac3b23bc346916aa47323bc319916aa1ef311c8638c48ac4354ac3e6941d0f7a02f4a3d52279ec62e345d05519988e54646245567807205a4a44cdcf1b8a4622759d52b24b60d3479655e387f20fc481e4eb785b23b0aab5c2db2c25580647781a5089e54e29e0d3c129061dc443b883f0bae4a9c85a96012ad623b49af92111d6e4a9c47781972782520c3b8956b11da1f94b008877107e4a9c477948f11e64d7c9088355126612642eb95e29d6f1dc447687e50f7a3adc24c88ef10ee08b47d490311e0e113c1ac8353292645c495b8e63253e464418f8f150e6e3acc82255e391da23bc11691811e0e3f8c95b8e63253e578cb05561f824207a2ab5c8772ad62c347ac92472782520c3b8883f0baa175c9538b9911de42d41e790572b163214694824b010a587ca959489017a1ec4a578f2d2ace32ac808925b0f9a2d543e38c21244e23cc638902d2c4218dc7ee81a716b62dbc5a3822d208e2d9c5bd8b512302426491693bf16c63c4c5d28b7724663d945c693d717423d8c6148c4121ee48d4634923918fa48f46478ca329f63bc4b0e8fa52526535c08c908d279e342c6a990712492486c7f79379202a487490c8d231a2633e4a1f562190ee021447988ef017a1ec4808929f2c16092c1e79621253e23bc05e87b1202202141259303114a462c44d81b105b619440f583251bfa38bc1968fa5007258441169538ac4308b40cb928f230258840cb822d21320b6c21b8443215a0c94b0b956eac43462c8c887fd2c423c54042824b21b2207c14594d70ca24232b10d17d1dce07648d981191c1e535ab0fd2a711de092c43b883f0bae3ea2b0ec03923b637146e79040ac37169c40f56199bea0792b08c209086e110c7c68168a4234d7ca57560b863e25941904fa991de08b47d453c1a16a4a9c43b956b1c7238ec9e0960b11da4844477824b079e1dbc7688e351c7608b40cb8fbb230254acaae94d71e463cb480881190f8e372c0b6808511e64f3cb08812b085a07c470190771f4a5862b08c76f10ee58448fe86ed2c36169c3ff881eac3707942178807231958661448320a79f10941f883ef063e42b49e78f152c1a41e2b0bc0392c2b505c8ed56139f4a4da4192807b1d8d5846376960cac1f16944125211ac1623b495388ef1c7238ec9e0822d220b23bc1259319832e4f129abd35711e53cf630e8604a047488c8118f3d263244149088cb49ec7488c7b14eeda4463bb2888d22322213d969118f64a463488c9184f13a4463c4a886d22322193c5e9118f16ac1b230caa9560b8fca1bb49a55609913a4d62a47c4fd291d581e4798ec71f4a09fc8d5560589fa1f343de5603835a423279bcf371d8d580671b9482abff17443578606abfb0b64afdc287237d57e643b8ee9109557de92d87151fa557d61ba88f2abe721b442455f1864a0c8c8088f15237557be6fd8df902d957b647782491f8d57ae05d804523493a162cb919d1d0a183a982c0bd2a5a4c1299ed1ad235e09fc99e55e991e21f9486755e7881a3b8aaf2c8ef089a571aaf1cf15275557862cf90e0a90721dca4155df85be1d7447955dd91de172c89755db8652378418f55d986ce0b5c1b055d7845a4ac2aeac2d705be3cb27d8c8f50eb23ec2ae9c8f50eca4642ae8ce3b1c6e1264aad55cf83560bd404091f6a65f2e3c89a9141265d573685388a503b1572e92d836f06ea1ecc3ac88f2ab93124cac455c791de4e5c4959314a9db1c5ca7655c589321abc74055c3988e1d2c62455c1a08e2e32982d3050d6e23b2adfc40f1dc556f638b8497239156ee248874b237156e635b85a50ca556de8388d20ab6b228c78855b38922185430355b1a4b61f0c96e55af9c6638c428f94249be737cc47955ad88fe3b1296bc63325ad56ae03680c89bfb092c0f58dfd03c956a626f91789f133f9c7884df39be63e22a59c06d2965552e47987972a95569e94e86e91045569612581e4ab4707e40f988feab43175c477822d2a71567e0fa81252841567631a86371d89566e2d1919cab3314747a05597a6124c02acac7151e41564e47a954d2321564694881f5217d50dea1b89792545563e042837f063d48ae91588f4a4472ebc11f8baca48f491c911958d164d488e9118b3eab1b2cc4599894d163d562e62f8c5d05be1d7447955898a0a4b0a8b7c22d017a053c8b75587a14e228c8d74e679cce39fc7625585a14e0f7c8ca558383320e449e7558191de17448c7557f80e608ec0ec957d929e075aabdce1b1c3e46aa97fc70f25fd55e6386886f10a6212a787d1271e1d55de40589ab101d55d628785131d8955ce0c1817f11fd55c6262917caadf3b1c83b80712adb378c6f38ddb23a555ae424899b107d55a6476837f1b85559e586920f16762cf499b8b1f24293f2647780b1046640c647790311f9146f647987c923793af677b8ebcaacb0b6ca4e8ebd11e5558e4649192aac3230c31688a511353f667ec88eeaabf046c0c5816caabb54ac7df87b0aab73ba4301539389324e4a958c1972561556627d8684a27f327c650913f190a4822aabc8771fad5556477822f210e) (ReplayFast.packedGroup 6 0x44da80acc95192e4cd479b56cd89b25b328aad15520295d766158c3c9e6f1e8c79b50d19dd24342b40d68103d15d6ea608c29193e30f4646975998a25ae463c57578f461e02baac03323b55d4e116814329195d461e688feae9f2cc459993f71daa5b527b1cba11ec55d3603291a6ae97020c8f990ad00ca3b1aba4c0851bf95d1e1e78846ae8b040447f5743810a458aba0c71527815cfe20c840b216556fe11e95beae7b0b1448b82c2ae7721449de901311762082b9cc087200d4c36464930cadaf23d4b6b9688a25308b40d29128ae6f21b488a560191de08b4b004fef9e0e1aaca04894f010a079a89fcc7b191a44fc7f78c9ea9cb168ca725265808a02849325735aaea3b1424a8f42ae670bb41b780b106c15cc60429054ae5f3c1c88b52ff89124bfab96c6af2262268477f56bd91da23c4b5e84990fd256a27b0d10f1ec15cae05880a32a5652bc47657298e1a212a8c9c6b12325537638a884aa2eb23c4476849913121fa48ba84f729b945d626d9174ae4f4af485f572580f23b1ab91d50d26e15c8603d80f50672474ab8fcfe727695c76243856723c15c6e176836f25655c0eb6e9702a33b167c8ce4f7985da3de2b8cc8ef2c5a5872b8bc24304564602b8ad0a323c155c631d9570ae2722e448057118d561a12b83d00d05da5c1aab2c2ed2ac95c3e84694d6ae1b067c0d891c4ae1708b4a5557098a1213f47ec88ecadcb265cb7256e9963e5ba2b83c7152e0b1f943dc50c5a02223c44768ee909321adc80090c509b242249a95703adca5b8ab80ce590a8d5bfeab496fda15a41e2b7dc5cd0b3e5392b7cc7c70a85497e844925eaae31384ab8512984a244a2b7bc2b923b55ba690b96e8adeb125c7a1525f8db2497ab79c6d924bd4dfe889937eade33b9c0f056bdad7a23c29cbc8ef032e4e5ab77d3351d8e5bb664a833f192d5bae4298707109556d63a895b4add341249b99668adcf1fac8c9569d8e9a5a72b72ce411c8a5b1ab71d35126a95b867209354adbf419c3de56dd9c7e390cb634fff898a3ffab39c1212ce5595636e9654adb71b6437691caa8db1874a364df3aa9637cab6cc42f084a427ab6bc6430c8a42247f386ed2a8d5b5630e86211d915b1647688f12d8a39f673e95d0ab070464ac156d38db240fab68c8ed0d5e5a62b67c23f0d265a52b66ce451c86428c8bd897f26a159b65c1966d17095b2e85193bb091a5b264c3917aa9b3122c7a094d91d895b1e94e882320761b9c2ce8ec8ad8b23b447887e9093245e473196bda1125af2b61c1192369396e176900c9ca7394c72d8606ad83167481d52f791ea0b8c97b56bf8e2a523ab5ec8f109321fa473694dcad4359bcb508546a34b00b48d2510da21a3d82961c70d0baa4b0aa3bc6d928ed5aee3a28ec89fdf40b4637510b892e5542adbcd0b1a1e56da90ed21d2029408e3e3874d09fa1f843dc54cb8e9a1f84a8a4efb847e08b48e25669acd23beca65558bab1659a477d90229ddb562c77d96691dd9488eac596691df6488c8854f61ab163d8291dd58b24754096ac590249ddf3bec777510d9df659a488652079df659a490352039df659a4901520bab1659a477d92232415485e77d9216a40b3becb3492049e8f3becb348f469e9f3bec7a74f4d9df63d32824d6692091439eb348efb21cd48a6b349228a44b59a49128b5716d9415e82b8feea02b415c80a56b9ab16319ab5bd66916a55ad6b348b50ad67562c63456b1807a17b40b356af8ba2214c3839020ad5b190c32290892d573d04425569d8e2a5a72b54c6f31045469601f91a4ad4f166c4169624ad4b067c0d8916aad471f1c28487b2ad434d2415e55eb806657aaa89c24701e6544ab4fc7e926955a763e3850927195a6e2848684ad3323b427d87e925f64d52b4bc36f25b93c5eb34958b1df630d478b537fa0ae487c9bf569582365234b49ce0303bd57fe24686212bfd5a4608e880aab9b5a2cae6568f85b6564ab46c8550b8a2102a14c3cf10aa50a2b45c8a300e623cab44c8f50eb2499ab43c4991cda433ab42c7e52d071c543da4f5b9eb63d8ab40c5a70c05541e47a88a52a0d59feaef8759235559f647687e527cd59ee26e965aacf304b494856779c060782b3ace6d2bd159ce08a91b4a26b2df489a5671a5761abc342566f8a8e25ec2a5566d84060804763566b8842233caa95669968e067c5a453bf96de2dec9df566780720afab30d1710a5e3d0aa7cce3311e2125ca7c565791de3bfcb2b9660accb03f48c456638d5e4e02b30c6af11d9597e16b88f5089e4b32b2ed43f1a25596e38887171d89596601e82bcacaf5024ad28efea8cb0dd4a3256559056204295cc1532571594e6e59651a1325922b27cf5f2221493e04182dd249d5936477824b29ae4c02a2cc5070e2e5162b25c4971edd592683b8ec700e20782a16c82b2859591e1938927065159167d282db0631590e477824b017a4c02b20c24b029e08cc051844d045158fe12580a3271d58f63f3930cac571424b1553259d8a51ac8e554f9a9f24c92b1dc425229958e6a86883eac6f3bec4768a99273e3d3a77cd07703dd3d5e7ab8efb94de29c477d8ef911d958d65b28b772b8140a62129028ab4b0214ad25633a7ae30fab18c6b110f6464ab17c42505b610447dc896f1ff558b631786311d893d5e7ab8f4d273e2a6ab15c6931dfd)))) (q (q (q (ReplayFast.packedGroup 6 0x92498c513fa27e3ce2b3ac8f111da1abc3f296749f9323bc0a78fc8b09f54bc61f584d806a476a8fac1b723e9612e1cc90851ee63e3ac24c8ef029e58a2c23d2bb263961160a596c2a837506c76258439182109cc12542b914650aaac1c14b2b056106bff881eb07f1044c1ec2db1fe160ee1e49622a8731094a1c583991de053cb08892f2fcd5c1627e9704b06f429c4519496a8f754aca6b947b0f713e260d28ff4aeeb10940da9774ab5f56bc7c44ef5a5763b1424b86ab1de93d2e9f98ec6ad2f0a9cb4b582f845a60ba8c2d0a711464612b6ec8ed11865b9435696dd2dc55aa646096a89ebb3d747a558198b4a6062c1ac1cb02cd5b96b7297bcb06723bc319868d248560c612a808506fe5bf2bdacc212f125ae46238c492f6a443ab3dc8ed2cf6524ac17d4d722d93fd616d8ff4b05b23b4b5387e12c4a5b2c97d929c9ca7394c76457cd91da394cbe6582b92da4612c14cf4d2429609e62a96b6b03f0bb4c0f4f8b9f163e42c12c2e31fe94e5647781432729608e208807303b9608631c85890b32589ac0fc421239d4d1647684990d6e4d12c0ec1432fcd44a60a19128b0370b6c7758324b02b3fdcc0a55e18a3a510495d95e0b033232c379881aaf472d6c5b1920d2f45605e11d81d5286160569459440a2c745948b158139662063c599581196b6480c823964eb01f1f8428b87b6af07568c1669782b01b36dc03c9078a4bf176492f8f40a47750840f48f51810e3f82ab8c5012ae144ee89d8b30a3873b247c391c2a9b3141471894d8a67b23cc1ba933cad9b5b344764f0f9b5236ac78755479c6a38ecaa3577f9c625dfab14c8ef034a58a2a2dcda71b4a516a918d2311ea13c4e7898f50a46748c49194f559e2648ca82bd0571ea93d7682b8f5cad675acc91d5111ad6631fab5bd6b318f93bf677e96b6a48f491cb5b4f65974e3d92b5acb3d2d693e263b28f88a9db53b4478579baf3623bab10c7052c4154dea9b88f4a6db54349b6572f8bb65cbabd0d7a111dd4c3635c930cae7f5cfc47a502ba05623d2b96d72d11dd399e3ac96beade71d3cb795709aa565c22b20c1b12c815ac61e796b0a9f338c4a7c562fac5e23d2814d02911e956eeadd88f0ab93173cae455bdab7a23c28b7c45122dd437671890dca9cf390ca7354d18e365342993cdb5264d4a4e94988f2aa47065ca91579f879a5e7ab7dc6292df558f635e963cab9f027cae755fd84f657f2785d0651e0e03448b852ad8e124ab2a8fd51f11d940de31c85a3206d3cd68328f34a27f44fc7854e4f9c9e399a7afcf5f22215cbe24b86ab26254bae8c392eb2e5d4f3e2e893ceb01712348b855eb855257aa845c06b211543ee01c90faae9b01dcba658098fa652b2c03d6251046233486c55d78286575ac02c14502823b0a902d2052221600e21281eaabd70514af5580180e2474abffc6970d12404abfec715107d5fee08c948caff306740e281ecadef0adcb7b5193918e464a9e7c6ab0c4e445ab1acb8d1eb5544ea8988ecaf8f5f1cb1a4dc79b8e4f3c8135783af0641dabfbc7d127795fd67f395b4afe723b435796bcad9723b472096caafe3214c36f8808afdf1f843db531991de08b498c57eda1321044ab757eb884a5c9abf4c5030a0e3b12a53c7dd294d5f9e477822d034a4602bf2c1972c8543862d090e0ad9323b485196c921495f8e824920cafc31f74ade4f5fa40e411c7af50538e1a1f8482957db91de113cbed57df8fc24d7c3db569f91e21c54b4f57dd91724ef2bedc1b12c855a7e47886f32d3d5f660b6891302d55f5e043917ead73314cb5c57d58d56463abe9d48722d95c462e89710af8f5f1c5c650c589ba4312be8c8f10fca4d2aae8c6b72ba1400647686b720015f3e18f808709fa524abe6c48d22f55f2e55880fd155d53ce38e871b29e55f26a439538aeff38dcbbf5745955e03fcba257c7a2822dbabd9d7b322215f160b7811d1011415682a88ecae635cc447657c3a90e40f2be0c82b0dce208abdfc37f28714156042825520a95ef67238e411c8a4ee2bddc715107d5ee67a48d12af6f22ec9ac57b58e8a0b2c888974f2f675d7c7af54e58c525392bd8d7b111e15aee99193acab87311c62495c32d755ec677497af8dda4eaabd6c48f27dd5eae8519006ae035c042a157a99e2a582aa00d4012d715e9e47780b11e895e9661e97889f53092c7d457a3a08e2e32ae8c59f2ba1396e47a84211cb55e3647781a5072a0e4cbc656ef9dae3b1a94acba51ec95df6bbe92952ddd5e86313868d238d3cde1a28f36af3f10d41b695beaf3b3d04a5a86ad231d5e6e35594b5231d5e667a08846a79310847618f7327915e5e38a93c0af2b2cecb5a5793879e211a940d3a325015e462058406af1f092c7d3577b85ea5dea815c411205544ee89d8b32af1b53ac81e578b80fa07c2bc4cc512d715e1e47a88a90c6e462aa26c03b289947e626a91f8af0b20a441388ed0d5e12648b88e6d1e333c6494e5783858e568abc0c1a903563b0abbfc5031d7947ae47780a323d55df664a8c972dde0d0c19d8f8caef7020418f4fff8c763ffab9bc7072e6d5de64a781e6aeef0664bbac12722995dce31e918eaee345947c7576f837a0724859576d83b624e40ee576b82325d4abb4d04916c95d9e856831f1e673c547995765a5b65d8e8569076aec31abca7b575fa092) (ReplayFast.packedGroup 6 0xaf492d82ff310a387447891e30eca3cb2c42c03300e223bc28483c7310a5e0ca10905f23b61a4c2dc80852931417e6e9905ea8870ee4c869909078e46fcc7e83f107ca0fa41f98433087e11349729443271623cc035895f00e20c0ca288ec300660afc9d483c7006601c447785090c7a540435591db257e5a4ca0853a9af0650849d48ecb11de1424349916922d63efc7f3944f11e14ea68ed8dfb2821510e8df83e507e610cc21f976d2f060fcc1f291bf2eda1134477844b07e2510c01c90771c4a4f84a7f88f0b10b23bc31e850911e23cb43b787712fa94e2e3ac88a30f8e4e2abc1c1f52f05510ec8483c71d5223cc225844d11de53fc478578383ee5e0c16482d11d8d6436c8688eca02f01c4c76976cb21b1134477844b321a113480b88ef0c8a190ca86590da02e223c9ed88f0a203496c4798fa527c246b4880943aa02f23bc2e8912eb2131c3422688ef08963824478990911da112c3b2875911e646fcc7e83f107ca0fa41f9844d11de10fc80b901131e65144c86877111de1424447876f28861d943ac88f32faa490c95d9885047e463c04294391e0e50249d498bb065a169c0f9931d21060474c85590d91e2112c22688ef202e1f643f187710ede221c445990d2aee40ec73d98851f7d64363b8844d11de1424447876f2ffe3d048e2590b83b201ac95c8ec30066059ac84c88f0ee21dbc2269902b09b61347635905825a09540f85901abde3e92709cec51f7e47f2c83d2971d8d53fe3ac91669bcb3794c76533da4f24cf2be2c3c92f894d5e479875926ad55867df9560a37f1134c194e739ce623b2787c0811e1d63f6226983331f93c464528f10a64f4c9c0fe81ff11fd3c463b28f10b207640c47758fdb1fa23cc13e88f1089a23bc22598fd11e614241f883e912de46fca7f8f2d0eca0cbcafd828723c61c7cc8351bf889a112cc7e88f31da20fa41f991bf1c26640492d87cd078e0af46e6803d11de1424c8286450c863f9cb2d849725b1640678a88ef0a123b4479687711116223c14592bb320244bca1a51bf87e225bc15291beb20f3f4c47654ff9b5a36ac92d953f1c3e53fac82d16b047e5fb2c81d2bb225d6406477887d2576206c8c78f0731e9448635186b1224163fe2d09846b1fb1134477844b0eb2459c47858fb847641dcab6811b20d9591613f9644b1f31c14a9a58cbb19623d2c63c759318e23d28ebc8f5084249dc8eb58f780e2379c18c4ddd90de211a6f5cdeb1bba0c928cec62923394f8647993e1236163b64798ded27c263b2997cb63277e2df499753ed8e1a4fb2c7ac5a70b4a0792c79cdb51b5e01ec7d28324b03321f4c0c58f1899e1f1c2a358ef91e21f7438a86f3239163b66f68de523615fbe27e97eea0930ccc03d80e923a5524e47686b709fa1264a4957c7a1125cd2873cf5724422c9cbca8b6521ce5f1c82458eb851643cabead2bb2fa963a647a875923155f160c080352f89639e476929d1e32123c8b8520596de4812c72c4d722f9495e479875b24ad4a8637692a0b1c723d47df918a9b47368c7b598e180d6469ac6fc12322994ff647a863d27f9637621780852159636e31e9190b1b323d43b290aeb1af0b5c93750538f9a1d9482958d591ea2304ae954459f4a5112c69d1191095634619290112391633e21e844911fd633647a844d25f15e8e477822f032e4e42b49c11b2d2605c2a56c7c5295941267ab9221164e5e5490a90492f462d6c90190471eb5632e2118fb8b1933f9c94f511d825a4472c63c75d0eb2625aaacc6ad0c7a5562c62cfe7231562de42a98b6a8571d64a1558c3a04a48f2c60c19d25b552e626294b8b17f112c3a69166b17b421496858bb833a106c0fc81eab173096c8a958b78b2220b486558b5899a1922c59d3410c1d55f611f957c9ffb4a7440796551ff95c563499714b16323d43198fb0b15f543494658ad91ea18ccc55c8a9231555b683b956d1d8d629634998a4aab31a4caac58a9acb6523ac53c15908a20ef2c52d3d32389505608181071d8d55f6abe9414a8bf23d43a8945ea9df53bc47a58a38fca596c7794f21acb63c82c50c12303e1627e81b8ec4a97752ec68d51f7835647dac4ed50d0f7955b6036956cb1371c54a6258999c4a41dac4bc19d084a3ee278cc82710523c62a3ecb6328fa3d8ac4ac44d0146056412895309db707ec76d58938e0e5aae42996aab123145cb42588f91da02944768255010a0dfc9fd588d8d1a14248e24f339c2a3cca7b2cb8d1ec9622e08d8ec6b1130f3c4245281a5023b0ac43c823132e207ac42d2bb2b11620e8328fcab10319b441f587f8ada0322c3ec7570eb661ee7a097bab0f323b435696e2b0ef23d431e88c3232961d662a96b2b0231c1c88a56cdaa5a5b328a0d64f22826042c39d133184161c6226875911e961be11d9430b0db1ebc88b586b9e2a207ac34c2a72e355e36477844f045a5e328e1c4cb23853d9e35585d130cd5d36ba68ec2a63f4c7ca495057a0ae3d9ac33c68d2d3561961b2936eb0af0bb4c2b585987320e5cc2c586389ba45e2a38c19d28e15d16ba28ab0b0c323c437987e92755617e24c8e6cab531abc2e592bb2aea56a2c2ec499219d562624b9588b0b73c54379958eb0b323bca759610b0af0dfca1c56cb9c7e5b2a821c51720853ce664f8f38b0ab0b6c97c585391de53ac817585191de)) (q (ReplayFast.packedGroup 6 0xacc8d2599d914a6582a67c2b3299d666eab9816ca2bf0e0c8af544f87a20f5c47f51a19c3a4682c79c42f11866374c79944eb333021477c5997878e00ec711599589265982810c7152041664e47794871e8966461e7884ab31f122c7a1598d90da5aa2a07c367281d662e38b86f30fba21b424b91c8b31321b441f598791e60b5cc905779aef207929bec86d26f96616460995b13464642cc1c89d1f2d660647793292b8d65fe16b9362b00301f4c005591a17e57bcac857a391de5e8c4a491eaade71c4cb79582b91ea60ac8594ddd8ba23772cbec5bd1bb965ee4768425010a095485691891bd737ac7634de99bd2474acbcc42f0842206a75ac22d1d695fae0ce97ea9f57126443e8faab2e721e4cb958f98fca63e272dc8f5071a112c72d59779c7638dc08e931cb2eb57747df596b888a65aacb9c7ed200965c678a86f32c8d65be01e854ab2db109494f8fbf11e965ae1be9152b2d323d47ea90aeb2cf12fc269917cb2cb18f4b8857e1afc223c28ded1bd25ca0af2873c03327e5470e7228e3d1c86470aca9c8ed09fa1f8480351879d8a124c96c5309a0ca12649849186abb30dfcaec593b9c6664ea77ecefd1662491c7ac8b0d12962ccab67c68d2d9d5d2e0cd974aacaf52a4b2b549ba936654ac7fce3331fd4a0678e9280b05f065cc1757c79e825f1ac95d92b11dd3d1e7a390e6ac2f3d1cb0b57d5afaa23bac52d8a511dd56a6ad488ecae67113cb9954d99c6a53628a1c19b2285658e31993c6b243648447958dd918263726d1c1ab1b45625ec4b88f4b11b623447755898b9e5622c44c3c731116096c1288f49f133e2447a4ff59fea23d2c0fd81f11e961664b798589ecf189c7b3519390f6464a9e7d3cf11dd5e4e1e39792a03b23d480e91ceb2c323d48ca89c32315648ec9188eeb2bf226447a51f585d247d28a2c5cb228941260379048a95352a4477532b8ebe4caaab8c7532ae151ce3b79472a36f46dc478595d80e24f82cadd50b11e965666dc8db527ed655e2168320b2ab428477c50df8b7a437a935c03b24d5654e2ed8f410bb23bdca5155ed91e609fc197953eae875d0c47656eb90da5baac49c86d312563267df98c8af9f23cc197953f1c360c9a99fc2a7267d5726ae4994eb2a33e94b2351438106450a99fc71f267e23bc47888770ba220fa99fc8f110ee0a8c154835106ba0d5c1af871f267e654447a84252f9e092c47697d11e2a20fc47884990b9a175c2e884fd2bd95f3e43b97fd0bae17447e355ed91e264ac7e395ed1e0e5af4be75951a67e23c415182a906ba0d7c38f92a722465d042e685d732563f1caf688ed1e0e13f4b5e594f9f7e5812ab4c8ed010a55a2ca6c71511e1586694e8ec90dd250f2c72c4bd31c964b6c9688f29bef37dcb0c58dbb1b623d288ec087223958264509608b29722ac4578900b293177c2f08542b283650447958c5b18a23d2ca3c8551ff9651638a88f0abf709e4afd5943872e23d47f398d8afbb5f744115941882206744798073239a46bc9f58e252ad9598eb3188ee9fc7021c7f1593f91de1abc7f39580b27b23bc319961cb2771684c7f880510414dfe6908d5326fd3f2647784511f9164e68518e7aa34707d40be91a2b26f14b48b859078b4e51827e5c8f10dca3f2c8dc87450589569e7228e4110de569a858c8ed0926144c85856cf8d265b3cc8359358c6622948ca593391e609fc9f48e279c4e54fac98cef9325f5e0c9f4592d84fa4732bb9d77311dd3b8e21c8ee2a80723cc20a8347280564ae12593291f8d64a61e38ea89bc337b46f081f0b24f145cc92c7e51de5648e77f89a1222d64860388333235d647e0cf8633212564761e3944ca62f23d49d0c7652741465e31988a5232d3c264778f0929ae4c5ac8dd54d0eb254fa8fac06923e96466038976cb22f1d9ca534f9f8b1a3e7ac8ac8f305b209f48d55913a14e10448ca5911832e08b484c590f8e9623c273dd1e10a96151477393492399642e808837f0f69387e47680bd06fe0bb4125958f30ae02146e18e1f289f37f4763569390a642d29d4c8ef09f658729c5c14f0ba623baaa7c22f08220694aa7505f834a10449f54e7190de39c2a21c42f118a473aa13c6d7284d585678a86f306453e3e47a862d11863e5aa28c8ed01de0dec8ae58fd90fa206a8a2c6431f0549469289144ac2f439c7b158eda0221f741924fcd8fba3f32a60cca129816436b2d93dab14307d4c505909a9ce3b22c42cdc91b8246228dfd1bf07e20f941f9844d11de112c219843f078e14241dc98850e3e4dc447999092eda4f84c8698ed065e1a4cb6796171d8d6436225844d11de1424c42871f26e223cc8f788f1055a0ee4c8683c7237e63f41f883e507d20fcc219843f2eda4f84c7694511d863e3c8b5888f1d6651e48d9901125ca0ad4bbd8f15065e23bc284916b23963f9c83b94592c296426035807128a23e12c42c44d11de112cc4294ff11e16216c4283e53212510c22688ef089614241f891cd24b6417c47785090ede1dc44478f412389417e79688f0b10b0fcc1f291bf32120ee422688ef08960f1c1f88433087e1a4cb67988511de53fc478588591e64f84b0b8fa4b2131134477844b321223cca7f88f09f9f5c047e75909a8860ee422688ef08961424c869909078e63f41f883e907e610cc21f806b00e2514476180331d52) (ReplayFast.packedGroup 6 0x3b4c43791d32c4a02f4a9498ff2539474e33a9003108d63fe47687e125f55896437962511da1abcb5385fd2d914fb66f895290fc24fb4c7f80bd017202d4a6b8ed123a6421447899171bc9474e47a876524ba6362c7fd5290fc263fc47a876523a654a43f098ff11ea1d946f894eb1da22304ae986730cee190c3228fe72a1a6274b30849511e1474e92e98d89bcb3d04bfe4de791e6379c0388de523a54fb63f0952920a64fb438688f501860304a759605210a3b443b38f4133e163fe479821b042a63fc06180c124ee4214c2188f1335a21b4bfe86f31e4e19d44118e832d3163fec7f925b2fde23cc20888f30436085481458ff91e667a4208811d1db6086410a820b31fe37646ea927f20be07749f092e504fe37947639003101a376410d8215274a3b4c3f09529301d4e96bf7831d216563fecf48df11db6086410a95290416385cc7f8ecb1b7623cc20893a525ca23c438a99172d0a66c42ec886d3136440ccc892d2a74b0af41d283cf274963fe6f888f30822086ca948f6b1d8649dc7688e11325a54fc77398ff27fe191418e8ffab1ff3d04c16580fadce4b8c94e86a525f5400e1e78855252d522e3f086750cee1764a45946b09be4ffc801980ea74b17449d2582d8d5e60b2ae6d9e9042a54a410580ad0162028c05480c7018a23b4ae694cb11e61044aa78df11d863dccc964e1991e601cc208992cab9b1f8447a8765301e497492d968932c2429cb4595cd1be23b0c70c992cad43214434b87cf11424662ca1c715254d5fce47a864331a965a647686af2d9623d446098d50fc21d948c992fb32b64a74a1e86f10dd23f9c76484932d4e4bf443396089db73b6c43785d12a5265a4bf985d11db60e34bfe88f0afe723d4c6c86432a1a20fcaa28643284a23c2cb4cedb2a5238dc766996924ee02e4bf94edb9db6650cc8b88f0b2873b6c43785d12a52650c33986af31aa23b405c80b52d42421471d85a131fe398442359439db61744a94982d017202d4b508e331c763b3ca6b99432ffa23c2cb4c8f50c8a6362730c8012c495a862e8886f2a1a20fc84288f5284a23c2c16c86f305a1684b504edb817a54a447686af2d960304061886f2d4e1744b738edb017a23b4a9486af10de1684c164edb9db638c426f8e610cd665a484293c7300e5f72730ce391c6202f447696e70d5e0304061886f2d4e1744a9486852e3e398447a9085107e211c38f83cf10aa2144aa0856926053b6e05e88ed2dce67a4a9486af2d960304061886f2d4e08541058edb10de1744842950d107d3b6e47a88c12b4e5b2476490a309264beccb48fd51d8a1f6c335918d1da21bc485388a129d6208c40d8df1202617cc76d58078ad61f6c8bf57dd8d125ffcbee53c791da1ba476490a333da639276dcedb03bd67a6cf4862f0c624f1ca8699dea60715ac85190750dd25f72746c81113262032beed7dd108d3d6e3da89c10f654f1ea9499e90ce619dc31786310c6623d41cc839729d6535cb5059ef8b2a17bab50c8ed0fc2522ca8684932cc21ed2cf8c70d10a62102cf4c68d2a526674cf499f10fc2270447680a3017202d484299df0f4e5a847fb950cb3e366742e899e930ce67c4cf78215042254a49e388ed017202d48428f5b30ce3a342d386ab0d6254944378ff71bba522ca35885126061edc83a808721b21f04c0381ef085e4ef43c288ad1dc13d6e358886f1bba58944289074ad43130c98198e52e021e343c5929d287967a61ca839329ae4f1c47659f18ba267bca9499f1333a4f1c47680b50172421405199e90d1a086410598670d461ac4a9299df1fee3774a86946b079e214442684c30f6e5a842a587c125ca3d6cb5859f3a8d6529a7adc11d27a9481e90390471eb567c69e388ed0146667405a80b9210a1a34a9499df0f4e151c2618ff72a1953962ec94e4b3df02f49e388eca5fb4bf447659ed8f121e1c8bf58e791da1fa4c7396a8aa8302c410c9529041665bcb5081671c225502cf5c27f2e795b9e46386b510d65b9acf4c3b10e3e677acced99d11e93ebe0fa8faeb3cf55cca4659e590de5a9acf1d08933115ff643697fcac433efcb105585885e56126dfc7153311385e70b8dbf1d8567864798fa527c1677e2e899dd90de20fab3ac8f1093259d29bec0c10e3e53ac9308ed126f9599647680432cc938267df8e089dc31994770541d8e1a5072cedd0670f821ed297ac76d25e95fbe3b297eead4365bcb5059d9807a17a40b34e519ca24782cebc42f2b21675623f803d02cd649e38a99269ca71c747a155c5ab8a394ace9c087010a674647686af0a2e4c7ace7d65b0fba47229bdcec526f65622826c8ef0b8a413272ece6d22e23974764533da67a05a2ce6d2e5253a202ace5c3c702fa476aa8dc7592a356726477819f0ba244ba9e5c42d2795671e01990e7282205a2ce2c7111f9952f635594bcb07323bc2269838a03f108480f59c3823a611a9a3c153055a4d1ace0c8ed0a2e1f9473659bf8742342a802c87b200966f624686151f01474647a842f03624742cddc19d20d966e62e28840a233446442359b791da138c3f086ad0a2e45facdac765330966ce43788469f9b3f3447859b19d8a1bac99259af833e18cc7c859ad90da5f02cd5c28933530cbc19159a7828e61bacd2c07320bd5786af0876f2a0d668e21082db26d1668616d918ab33f))) (q (q (ReplayFast.packedGroup 6 0x395e857821b042a395c2d390af017a23b405888f1043208541089529041621b4cb991bb025a048c093881f10365ef4a75882d105210bc851937d0cea19cc33486a52dd60a8cbc99915023a589cac8886d2f26478401e816902ea629ccc488472fee4352ac8c8f304fa0d9c6e695fd2b21645693a8dcb007a65bc8f085451dce23cc9a48fa532294df6a758ed1017a23b485180c31e3a21b410c8215042254a410590a526aa45fc24a808709a63f9c9be8f41263a5e4c08e8dcb2bf641e272bcf7911e946ee47688c30d5a5a9c412528184fa4a02857c8f1043654a438a8ef30f6242bc478871520c254a43d8876f1e82577c77987b504320854108820b313621b48e491bb2f26395cc8d88f110da626cbc9925b11e618cc45295cd2bda4a5c8808411322661dcceb591ba4b6577c47995cd2bda4a5c8808fa51d8e429cc8d8ed525ca4a74b489648a15f577c97c88f2ad4f20acb5352f79ef223d2cf4c3792c8d5a9e41696e2ab5323b43f086af11e2618498f84990e2e1c4426f95a91f563b12c2ec039030205a27c5ce011c0605b28e9d1d311da3e2cc2e96a7025a085410887e111e210b40f280871fc1474eb5391d304360854a9480bd33d223c2b53d6a7042a086c8e992f7294e23c297bc76523d95a9eb5391d30436085497b876504365a9c8e9983f04365a9c10a91d325ee230405e985d2a524634857889d114219ccc7388f0b30b661447a56a791e61f1c3a696a723a23904479952929e202c405e8e512b6a4ebaa78c8f3098a474c10d821529965a8c476871b0e3a543405c97f51d9e47fab53d1d111e654a4b53959511e15a9e72096a72a5202c405e970111da19a42b394f12d914ebe05880bd23a239048e988f32a5239449d7821b042a3de28e8c8f32d4e474c10d8f870e9a1f1c6f9907f214e228c26591d12b4e3b22c2ed85d017a6534c3088ecb0bb61742e896a723a6086c10a9529305a474c10d95291ed263647ad871511e160b6476982d0d5e1f84a658e371c6238e43b384df2d964bec47997df1fca3b24b8f95a7085e4072a21c3cf078e211ac6cc7c711e660fcc6c4f6991e21f748e9821b2a523da4479944324ba60fc47a54438eca1da497c585d8ba254a4c2e91d304360854a9480bd33d223c2c2ec8ed0d5e1f8497d88f10e2a21dcc2e4f8b9f161f744784f8b9f1623cca2187c70e9a54a43db54439f165a9c8e9821b042a02f4a2199b711e660dcaa55443817a23b410a821b23a63e2c479875528861ab4b53952933da3e2c479821b23a608543a8981eb3db23b4ad39553214667b27c5c21b23a63e2cc1f93a0b36f23b485199b69f17085410d91d311ea109480e56a791e2474c10d82152a525a9c7c599e923a6086c10c9529017a23b43f484990d5e3f8497e84df2e7a1c7c15392a6ae7b17449a691250c865cf29a6c5d10d5e391c72188772b8a0f1c9a64f8b842a086c8e988f12a5267a447a842323a6086c10a8211018602f47c5930511da04ac3f48f5103c95a9eb53886d11e167a638a94a71e461da47c8565991ea108c80e53ed882e53d2b88d4b52e213e2e7c588f4a553049c954573d8b12165cb1358e791da1fa4cb992fb31ce21949ac860125f9474e8e988f52e7a02f43b294a711e15cf647691d311ea54a43b287e12e7a474c47a876527da429ccad53ed91da1f1c9f696590f521f84cf482150416440c0ef81f520a6431c9875053a3a623d4cf48215041623b43e393ed03be07d488188f32cb20d341af90531db651fc8e996590f5254a4b46954532d151fea3f943aae7b1ef438d871d1fce6362a1dd43b2e7959668e988f511da1f843b2952924ba63628e9d1d3082259646ea98f7308654a4105915724ee0e3476580b911da522c9f693e3079e438c4785157b08654a48ab87670ec63d04c1691570ec61d9c7a091d3082259646ea80b9210a5ff4478582db05a23b28abd843294e23c2b2cd8432a52565447851d3b08654a4479959511e13756cf482150416375405a81d927da23b2c7bd89b11e157366dc8db5023649ccba95843b3d2085410598432132082c10c99e91db6610c84a80c1018602f447690852b9a0854108952911e663dc8e9965922ae4a748e192a304021f449a8820b2a52085410c99e91db65734c2188f3042202f4c7b96591dae23b48ab882b2e2a11fc8e182011be237e4a758e111da255c29a8c1df07ba41ec35693510cbe1facc045571aae2627a8abd0951b7236c4865811d22ae432c2c68ed7214e0f74b2a881120f65c5436c95712b59455e83b81deacb336e46da811b24e6523284ac3cf10aa42528e9c66d0d2642541e7886f108d63de47696cb0d5a41ec08d81f507ba077ac21d84311e65a744784e5191da159c71f86730cd63944b644e11842a08449485809affe6024809547f83025d4a8e1c82b105a4a7485184db2385610ecf4821504161044171984328fe37c4a758e1106ce63dac21c0c1018649dc10d82153086569c43791d30182030c93b821b042a610c1718411210a596441688230de623c2b2cc0bd11da0304ae682192a52082c85196592b9a67a410a95290416455cb378ee703b204749f687732fe1596613f96590e3e385c42498811be25ac473d565984fe0d9c47690a311e25a6433a866921c639ec1e79658a2af19b48ab51d39d8e54a410c8edb017a03040619277210a) (ReplayFast.packedGroup 6 0x3e7ca2c8fbf2aa64642cb6d4c911e6021478a960b084a64d421594c911e642641e38fa52a7a505cbcc8f9f32da516447854f5a80e0c9c2169585084a10ac72b929f06f664d474c877111e24aec43e993b32da596ca2c87b52d2a496c885910129ea3e348555321a82e5e62a80c8f12a5242bc10c821504161bb42d288c32a020f1c355863d299223cc2e896830e2a3d9c99087b13222646cc8993130dda125c39290610f621ed4ce1954d1b964402990c49110fa1694a8086ab0c7a1744cb296830e2a4c84307853d20c2188472999c32ea5556616d9592a55f4abcaac5553a10a60faca8c2d732a143b676092792f323e9446190ed32213b060c0803921555f5e38e98e29d7f3d04cf156e19c7a5b82bccc3c72156436401c8fa4a61b02a48438f8532f309f496e58b7b16e3b227bed0a708222044479883b1de55eae3e384cf0a99407620895cd20064402c0fc8f5303e407421088f3239e1f1caef87b6b22b1c7c9d556e19c7e5b827ffc75b1ffd4d669ac93eea1b33e2caf79290b18b1c5cc6253778c7a4652b35d0a72d1647328bcce39319154f61b9953ca9931d64a6450afa15e086c10a952922f223d4b35917911ea42bc10d82150422082c9bb90d9322a20acbd5886f287a583c1cd838d072a0e4c9488f7d1bba3f6c7619515079e5dbc9f1566b91da02f405c80b5210a49dcb3585a710de65e47c488f31de61c54478566b91ea428c47a886f2a4a677c38d966b0b4a4c34bcc98872e2252d4b1386891f124b8c75f88f29e333bcc3e3871d1d7f3bdc3db50a3884a5692bd5c5a7073e2072b07c86f2c1d6456a948211042a45e447a99152f56428c3528ebf1e325f5c9bb90af1d8202e405a92772aa53b06a948211042a45e447a99152f56428c3528ebf1e325f5c760917f09b2602abebc42503ca5694beb57abb22a4ddc8578215042254a4437943d104a0e6c2d2859b31ea5694bd550a3b22a43649bb917911ea08541089529105a21bcb1e90a325c61ed4b9c917911ea4364a8a9377215e086c10a95292aa659ac2d2901f072a0e4ca6b935aae731094ad2973903c964569bb90af0b4e0e7c437881aaa2b577c16d9514a1b34ddc8bc88f5215e085410895290186030405e927710de50f440d882d1056109485190d9200d42c694e9886a6ef4ddc061917911ea42bc0609085328623c2c3ec86d30fa5afa9bbc42f22f2086c9bb992711e14dde7c488f29cd721b438a8848af3321bc6ee8801310d4d6e38d871d296a4d6ca8697991002589a9adc82b105a1ab426e935b1d9239ac9bb875b1f1223ca9a5c70d22295456a8a88f29fb721547ed4f199d8215bc78c56ab8e1a5aaa88fc7c1201d40161b995a2a2f342bc10a82112a5245e480285a70b4a168488f934b216210bc1cd943ca16354a4108821522f240142d385a50b42447c47690d92162401caae8fbf0e361edc299971ea69723b435785a110de17449a5886f0ba264529a5d0d921624d6c7df934b253a49747359262a23f21bc2e895a5223e10bca1e9915b22a21bc3ff94732b7a6322c8ac84b0e361c74c645005a2f221bc2e890af042a084480280b9016a0214c8a960d0ba20e6c1cf92772a125694cd987fd30ed5836b06881b085e37dca6b8ed111e256f438a90211fce55744008f82a00b17444378215042254a480291bb11e14016476900510de54a440f88f10ba240844289784b22b207c412839b073e230cad2517990de54a405e88ed0d5e45e4c8a9179017a21bc2e88215042254a48dd88f0b22b645440f882b214a126447851bb91da1abc7f094f7237644728bcc0bd215e08541089179073643647f088f0a2f302f44768211042a54a435793bb22f2126447851799cda45e494e90d9085e50f2857c86f215e653494650afa15e174443792d711da1abc73893f9042a0844c7a99d311e139c6a7b88f0a6975434762884b0ffe51ca9fcd3f925ae23b480296a1269654a4217943d2f0a23c296bd3f9269621bc10c821525ae10bc738881b0b4e5b0ca6b8ed12b7a632296bd0af27f2021405e92d7269621bc10a82112a5263d440d881f117a5ef4444925caf7b174443782192a52082cbde96a120ea174443794430cd21a8c97187b70f6a151474d87710e3a00f4ce18166af7b182cb4d8e8f25c61ed438a88f0a5af028c05890af0ba24fe4abc934b2c1a21bc10d8219042a0844a94820b25ae510c01d944d1e024fcc8a297bd2b7a3efabdec7b724ba4a7c3d8925b0e3e388c8a790bea5af23b480286af10de174442a928d337a4b5c38d871d1fce5c7c7cf86950d0e54347df87b724b64e64479928f00e65ef4abe91b3113a0474972880d256a4a7475784d3200d4e6694d9398a7f3086ca9488f527f20bb416d88f32bbe1f1c3db546f884251ba9a5c5d104360854a9488f110ee4d2c05e80b9016a1c54bdd95bd1de61ec447995df27ca3b0c767955d26f94d2e47888ed0e2a4d2a9bed01f11e96456416859b103d5eae04397aaa03b23d4210901cb01723b494e8f1930155ef6c1f918ab0ab615447a4e57885e10948ca50af91e2626c4788877215d4a0606080c3250253aa857c211042a42bc72b97bd322a0864105937d2d86030406194eb27463c74afd591583ee4a429bed29124e652347008ec7007205a42e89792af7b42bc05e952911e2085410d97bd0b4a46eabdecf7911e9)) (q (ReplayFast.packedGroup 6 0xf5c8a9515590fa3bd29dac36b276949469289154a1ab104436c88f2b15b46fcc5657f791e60b5caf658a78eb247b28f0d2e50dbe5a5aac8c51731f146d608b811f073246d2a22c8f305b651127a5c27f078e3d2ac00c1f706666002757c7050ede4a82ba6cf1d2e995276a4e8e9baa9a23d2bded52b0a123f1ab61c8f505da53829fcc5a531f949ee6d68da51b5223d4842927a9ce31044887d753237e0e3420356b9ad7230d48875473a8e623caafad5f532594b5e0cf8f070c9642fa98fc8ed0a22137498f511d845a42aa8ebc8f50822475aa5fc8ef0b8a52fa8cbc8c1232d3b8e20b823d06d23b8abc2c2a708960ef27c1c38d089a3e0abb8cdab1b525dc2cc7c47b331d52fe4778509297d46ee11d9092a8671424a194f83834a51baaa4c4512a91423e039908eb0ef3f748c8551591de17343219130b0fb02d4845549b95622abca5885792a314576476837f22b951be16d946ead634d241b39684b36723c447a99b3033a5ac4cd98693047e649ca4d987cad6323ccb179942a93723d40ce962f0896526aa6ec1cd2d01526e47a82ed033a4bdc212808511e623c4436969d2d7e61f474e928b0eb60f1c1d9949b29ba5ac4bb781e925b65452b58c86d05da10940ce8dcb2d6260c4be385a12ec154562d39760a74f06549d359b391ea08fc47781b13366053c2269538b36723d4bed88ef049608fcb4f99b301ae23d421280852a2966ce7d385d72f3223c2a8ac8f1276e1f9478a9515063d542638a95f2ac1b09648a9547386ea3862931c0eb26b700d40644fe189323f827dec1431f7956ae07495aaa6d7175438e936a9f1b00ec1e3836f054e388a963c6b7258d577eaef87591f1a591acd4d12701915f460a79030a58f12643f292c6a76f4edcbe8512fa25e23ba87fc8f10e2a43fa8b0cb1f22c266a280fd32f252961c6228987122cd5ce628496f8af8708b4be1580ba67e5c6a8bfc74d0ed223cc2089753a16625bc7dc4de59c6a38c46f253cd8fca4f32cb3c77132cd670e08d8f8b03bd646e6d78db72add65767d2995d1d8d5ceeb9d884aadd35ba489b4f8d865e23ca6efc07d1bbe07aacb6c42f07d6657a88fc6890d2e24027cfc5d110de212a76fc7712ce14c863b796709eeb36b46d388f507263dd299cc71f079e0ea485a57298b9a5ca2940c5d12af14c963789324a1db23c4379887d2b79579e11a8437079a579a93fc8f305d249fa91ad235186a30faab5c4212ad54f9e9f388ec9d4723c424c887d0b964d3495d5355abba23c424c887d32064d3647887e50dda596c8e4539390fa4e4a90acf572429551613e8deea19f23c424c86b70fca1c5496390ce9fc31fa42b1551faf3e679abd0c5092f41435e284961cae8f21bc2e89746a25f17448974f63830a183aae0d5c11ec5621e78a9886a1ff23c4be888771d3e5252b77d4b12f965bbc87c57afaf5e23c2cd4cb272f29618e476957530c63b1270dce1b335152e63e385032971665647a82e329c141161c6943ca76b4cfc95952d58d564b52a32c2ad28c95ab64528e56ab2710bc1f69592aa0306c49ca5681a5b65a0274ec2ed30b542067739080a9bb21b4a6e4f1988a2445a7bec70520853de63c78791237149ee47a844b24f63de29b6c52f26d93a2e2c98e8b0cc619849de880e9e1b1b8c3699324af3321dcbdd53bb8072505c8cf54f596f62e3a857cf5b0f6e1d9ca864ded8e1a5a4a8ebc8f505b6475abd2c8f1186a44ccbd24ddf9bbe37b4192553daa7a650c478553daa7a23d48578f1523a6086c10c8215042254a410594f5071a0e5c1cc94d729d623b435793bb0ba221bca8a979911da3c347365799af324a7447a85a51dca10bc7c490b311e63df478c8e9d2a015e6621288f1324e1b9cc4d967d33a6571447981e5064605dcbcc5501b0423b22a7ad53d0436085497b953d04360854a9494f511e61f1c8f687b69dcb21bc41054f5842a086ca9e9497082223d2a9ec8f10ba254f4a7a80bd2a5223b435793bb215e126443b91711cda3b94a8096ad276a1a5c24c86e7208a66547644ee5a9ea02f4a9488ed0d5e126473688772a7a4eec77290ff27365f042d0859b21ad43fe87f94f510ee174415380bd11da54a4357849922e215ac736951f1fc2021ca9e90af0436086410a82112a8a4d349aa8e9d1d463a7c87688a3113a23cc9de928110963b3c8468719267143b687f94f5017a23b4408883b236d43feca699deaa0321344289044a9ef21dca7b553da15e1bb447859958b36219c30d860ea0c3166ca3054f5a3a653d4bcb88f0a9eb54a485794f520c21c54478506191da1abc83087b10f6a3a6495d99951fce54f4b385995b32a23b2a9ec8ed0d5e14ccb3e88f0a9eb54a4a6490af0432082ca7a86450c8654f4a9494f50c8a190ca8086330cee19cc10c82150422082c47894c911e6508c87f888f28b2125cbcc90ed21323e040c98fa4aa7b23c4376965b21fe1ed424b925b25b24a4c1e399d50232535aa7ad1d32a02021405a80b92a52532447990af1e2a086c10c82150422082ca7a842f1bfa07acb05838306f623c4a9e95292a9a1c543d8553d9f42478c7d294c911e607cc84e953d2b464c8476f92ef1f3e51643518fbf0f6e1f3c88f54f5810a53244798f152ab23e84a7a94c911e6021478a95591f4265b41c1831b11e237f40f58fa5065a07cc84e953d2642) (ReplayFast.packedGroup 6 0x109471c94710732416c9aa88ecb0a73b4474a88f1251623ccc868367237e0a9cc2982e324e223b43f2953d2bad614e477815930a60e64c1f590d9d2a46fc4788e351c7238ec7df8e130e224b94c8688ef02b240bca9592a1251650943d88eb320221f9498e590d9c7638d47df850911e21c443d890111d2a38e4c8694251e5a496c70992e525424a2c98ec8f311da0b6ca1c832d066246fc12a8425263a0214c1f819d24fe6284842992b1f4a01146e6940b01f2427274ac8f11c6a38e471d8e951c26435471c8e3b1c6a384c7f882db0db223ca7f8c38d237e3fc274ace952ae23a5a74ac8f11c6a38e471d8e129d2f3a5c74a88f1237e5b6cc1f88f29fdb230c7f65413affe4752ab8c8f110fa38e4ab888ed09324d32ab8c8f107320fac1fb91bf1da255c4a098fd911e2675c28483ef073247bc28488f11da238e471d928b284a635c4794fd991de535c1258fd92b5a63d2ab8c8f107323b4471a8e3b32563efc757928b25be55c4759927f1d8636ec1d282bcaae338ec71a91bf07323b44c958fbf11e21bb49fc83eb07ea4a2c479905b1d5e4b7c042957107ee0f9c8d6928b11e638ec71a8fbf2ae23b4492d989f0102469c17f93d90649627ec4f88ef27863f628d6d1ad065e0cb4198966f0a125064808976705224424a2a90a32e923cbaa2ad4551c0a169c6fc8dfb217238447838259048e223484e916b2592445c11f938b02d938166d890772841515680880851f4a3cbc6e6945528420efc1e182591c0a606ab37c38d07de0fac1fb88ef27f25d247ec8fa507463732ad6c07f2785627e71d8e351f7e142479658098b4e428ac95c2ad075e0e6476883ef325623c494583991f0a0a9c71d8e351f7e4b7c2848f2d24b649fac95c8ef29ae64aa9fcc8c327f155c671c8e3b2cb5635e1b398d69c231bb4c7e4df18eba1d648e74eb785ba3adab8acdfb1bf205aa8f9c19b23e5558e4359562a6a344dcbaf94b122754a6694c88f4a30723bc7dd89492305457e215915eac9723c443e964aae4b5c9477c4f6991da12647b493e6a54723b427d90a4a387051c1e39296affb346c41a8d1caf0b0f1cbc2548b91de455431c97d4ab87570c4785157b1ee5aca8b0cf5722c22c32c8cc1f732313f9658f8fe4b0875adcc7bcc351879370e47680851b85375638e9550a877053c1168228b1c3020c16e98e0ab1b1d64a4e937cb14b38dc71c864531495ad64798ef720fd4e7604292ed129e4e727abcf572f2a5ad4ac69214b2d310bc2118822a473142491c568d9f4a46bac3bc8c330ed51febf19047244d3b6e7ea995aa61f4cdcbca540b91da0954a05585182866142c8ed91d1bfe50c28e5d83f06c2472c37688f0a397472c97286d924fe42146dd83c70579416e99f8ed106ce635acf6c03323b649cc19b833d2ae55f86bf099eca98f531c82d502b91ea108481550539ed64c12881d207277d3d4647785cf2e594c16211819d1ce158361c1960cae7b3bdc8b354c78d56510431d94b5298e4aec24b94a925b2183c01e85e5078e06148ed556ba0221f74ab552fd88964ed29d0c7dd0ece1ec2cf6cecb2b7a40449e4554b83f646a2827c8ef0a2e413acdbcb6f208e2ddc7b2541991e21424a0c567591da145cb3a4f4d9e9a5e54b5a958d30513f967288b272d6a45845869828a03f48a480f4f13a41a481c91793bf1e25407616d901ca7331d849cc5235907e0ee4a14884ab1e72304c79593b9c7664ea777ce511ddd5ade62b96b6a223315c88856b398ae5acaa97d52f2469461ea978c40a7af4f5c91a4efd9dfa2da2912cefd2449491e9238b66a40f491c5b4520da48e4892b34d669241944deb349136a41f59a45b24f579eae483a910cf5724413d367a6920eae9b4594ba64f0d9e1a3b12867c4fd219d6576cae88f29e8f3d1c90355e1abc223d28bfd17f11e95f0ebe188eea69b38ec9a64e9d884a3a7277ac63b0c723bd2cbbce3332ed66c6b2d99b0a97b52f44775575aaea461aa3dd4eb28f546562129194b1cf639c47757738ba25dca8a9c38322a546d60aa91b4a58f13f49635549aa9223baaefc7652bbd3ef67de88eeafbf21b4423550baa1623d2c8dcdb532355e86bd088eeb2cf1444cb35501aa0223ba9dac2d72769676608e99d8b26b64d447a566b914659aa8afc25322bd512e458944aaa37546c47a59b5b36a23d297dc63f2b35536671994d8a11702dc84558d981720ab40af91a4aee30bbcbb8517b9e0e021c06c917aaea75d4c47a55e786e6579a954c1992551667e05d999ea5431c0c95055898e1256227b4ce6d2b8959d6b3a88eca84f1c2c3b19426a71b1c149c65869889661a2c16c8f110ee525280fd22f203d5f4611997d09e274a54789501fa03e3c4aad3c5d12f314ebe5b790472459437638c90dc9ca33d3491050dd892a4372a7acb6f208e53d2a78c0e900de03228e8cf7f01915c8e3219722a913543442553cbab064f2a8cac42f23296216c42948902c945062e59140b1cf172c89851418d5e3eaa7e8c8ef045a3f4288ac86d22295e4620c9790a407480c8a0508b85ca422a6d1cda91b4559262d09412aee71aacbb951598b4240e2ad9c87d2b664564764520580e61044a0fc1a9283d45068a09204a6b7046c7638f7f26b545464279150ad23493415d59d78e264a9a8a9c25b083e11048a95139a9625f2c89c90f8a63b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113447a88a50c66395c10b820d078e084c0ac98b111e66174a83954d1d6623c443b87152c294d1e0229346abc31a2c47a86332bc24b52b6ec50911da1f94b6e548f8eb2523a8afc3d722bd4b9e3b8965b0a1218cc3b8876f1f7e4b9c2ff85c328ad5dd63d990510ede4aea9d7c2d7267e4d8acb5c25732d5489691293aea79f4aec8985433b1ee50ccc4d88f0a8676344a1988f111da4f3c31996ad2eea4f3c31988a531a2051ca1988ed334200ec1ba97a9302e470caf699caaeeb23cca15951b0eb25dd48df850924ae4994c058f731e5a496cb17803b078e23b4042825520220c7cb9b93fb024664aab17d62f1de55cde04f91271f0a383c15e5257a79e18cc479951b11e2495cb9b59cbb3966572bd4d2652856546cbd4951b237e14249da9388a79f4f3cc4d88f0a97752ecbfe9066af535dd4bd453cfb1ee4f3aa46c4990c1d5ea68fa83751f0a65e476153cfa8664f3c47688f52eea63440a392651ee65ea447a8f7312de52329e7c8f5279e23cc16d943331a2051c1e38dd2a79f4f3ca729441251623c2bd4d8171ff15236c0b9896a73b09549ce561da9363d7aa19d433306623d2a19c8f10a121a347b3943305b623c47b399d3084a3fdc43e98330a121a34c68961d2d4a18c4ba9965b214e5234bd485ff0bee648abd4d7a92c2a3e9476990fb26f6512c39c86d709926422a19c8f30f8e63c4a19928b11e2674c21285090d1a5874a4096a52e3218c4a468e4d0e2e3d4477f965711da3c1c0bc990b2cc943ee1e397a92c2a0bf418090fb1f49512e7fb88f12cb6674c43e8eb32f523fdc478965b10fa142434687cd28963edc9bd873b0e461c843768e8d2a224722a46c12331be595c75188ecaa231f8ca8858f78ba25cb292ccc8524b263dc6475901990a490491e8c8f205a31bcc2158f7b1ee4442c2ed27930ba6404a468fa51c0207c2c95c1f503cd374e6e988f29c2b38547614dd38822374a8b1c8ed010a0dfc8b14dc195622abcbe5857f2029374e11d933cb1a323c42e89798abb330d4478984f2bb1499e17682f124cd5856478961531a158be38a88f0af533e647b790112f515c4e99492ecb3435274cd059dbb3b64ef2a00cc2b187a5002886d8732219584e16b837f2c254cf6479803b26795eae6dc8db721ed38f671e8e3f2b855be67228e472b8536c66d78db121ed5766c1398733085502e47a863333395cc647a88c33269512e3e5944aa95b1a3c42894aca8b7493ca2d9536af0b0f541c697849e4f21b4b5553a18a3a4e82bc2c1472f09465e7df87b2a71365149c44fd591ea3f548cb57e3afc64d52987cb27261d5cdeb9b96eb30a63d02bb4cb6f2ed13a0e379886d10463a0c793533188a2471a759cf670bee3aca9e0c4cf2e713ace7598509278217fc346906526623924478849511da0954b9888ed0d1a142447a940b324602f499f95d8ae6323cc26797312df1502e2278efea66323c475988f50a124f042ff868d20ca1a14c91962d04923b4424c93309d6714242ff868d0c6617dc34253c1a78223c475987e511da1c9c80885ff20ca502cbd58e490a125c4c75e4eb3a78223c428487c72d054f062fb93c11d6618cc479819f2c5d4f062ff98669d6717fc75986310ba2619a759c5ff2e265434cef57138c5e1764c334ebb9d765c4a817d7892221409e28490269f871c547e1596f9dce65bac21cc2930855da6bb4902eb2df00eccb75665acca65ea998c8ed06fe5dd48b29330b087461cc215041a0220dfca3c5271854e0d9c938538da8d64e32c60c085084a6302a48c86d29215eae3e385090d1a5eaca195739807600f4b9c55778b2655da6e2cf8507796406c2e9900b16b0674b174dfd836237f273cc8f31cf262d26f0cde12965373e217907b217d60366d7980c9efb1f347df8f7cb14300e4c5050278eca4e32c50d8a10e2a409c43b8dcf1b8a23b482098a110ee175c38a83b9107d41066e583a7079e210c2e888ef010a4102c50d0271b9e371447698a11d66409c38a93c11b96175c6e78dd31b8a3704c95931d1b96175c6d78db3204e49cc43b87151b9e064c6e28dc111da49fc24b86071e0e02148c4531da63a23cac95c2192a52175c47691171e0e02148c458a191de0214820527faa523f9c9538ed1029645949b8531d90ee20fcb5783bb1d513ace38a88771d6623d40ce9481084a473a9e0cdc111da05841e783c710ee210c2e888ef2a7202f40d888f51f864f02759cdc91b960e941e790b49b93175c1d9883ea04f05bc0b289450bae21dc38a883e9b833704813816f02ca25142eb88770e2a20fa813cdc51b9e409a6e0cdc11b92409aa12c6af27cd4a863ac889aaf672dbc82397b2a47348e447757ab81e25eaaa3ed04728f940be5bb9355a08e489ab98c8ed06fe5cc2a1ed95f100650f2a38c89d32bd5cb647785172e594f7603993dca3973c1c35581eab1df21b4c7753a7a0221f943ee94352159604e5988b3330264e9c9fb505b864225a419353159d8a3d04acd4ddfa42a5d7cb278c3511e23d84a4d8f169c3f06c44768e1f04960dfc6ef538d8f9a4e3274ac5a72735643678386ad1f8d614e478928b11e6614cc8682e31d2a46fc7688e351c76067c98a8fe70e363efc7f3983f0732416c476836723963abc47851cba67e472c80897aea62b4c5447794eb073260fac29d85311e24a2c479990d237e) (ReplayFast.packedGroup 6 0x23bcbcb814f045a065ca9c56bd91da13f447788f12a025af42289798a88723b427e88f111de21dca8096bd2f32510c891814f2d916046477845130214dce47781972c865402be1c8770e2a3f5e42a8fd6a287450cbe156bd8bae173498c8f072d795f8e9aa97e326e659a2b64c8f110ee23b424c88ef045a0d9c3f49031263254b478396bd2d8a3b3c2e68e8529d65b2413e8fcab02321dcc0888ef045a23cc1b38197211644142eb814d0292521c87191232f263db413e9933057a430c0b19650a00321542de8846a18b23b44788877218a4002886cc3511e2443478b568791e25a1c476562190ee214c9619620b29f1f94382887725865744ca74e09ab123822a3acfdd326b1bb47f64f0391de08b47814fed90fa3fb2b10d7292c4154063b294a6acdb51fc91392172f9659b28b0d22122c147a647a876f23d14a6694c950111ea1d64c9a88f0a83721bc47a88a510a655e4b9485d51f7e638c31b959d28361b5c47a9475114a204c8c6529991e6540447a88a51d6623bc119814311e24a6476a8715326a55343b8876f249e01f4199886d31a63e2ccd0957700760dd4a188f2b023a6734c8799291f0a0edc0d69394b343540447a88f1326a1dbcaa699a10e2a229475988ef0466050caf88e57270a567405195e511d93e2ea8088f511e26684ba0529991e223cca8088f51d6623bc11981430e2a64d43b8876f253200ec1ba886d1f160f1cc698ec11e964b4ca3283b7054a66027c5d50111ea23c4cd09740b1a72154c695299aa0223d447899350ede1dc438a88532bf164d6a8088f51d6623bc1198143326a4a62cd0d50111ea229475988ef0466050c3b29961326b5cac9c2533d9a465cc667f8d0f26ff50fc9bf4f2b91e601bc19991aa9d17340474555e591e21f9424a8f98a61723d43b29984aa03540438a88f0aa033acc4779501089e4c2caf28143046609247d3952b1de61f9447855019d6623bc1199500abcb579438a88f0abcb3accaf28f2b2e6223bc47982db0466050c22683e5267a0f3c85a57319d6623bc11995009e573cac4798eb311de579416d814304665cc422683e1267a0f3c85a57319d6623bc11995009e5723cc2088eb311de3cac22688f32bca050c16d8233267a0f3c85a4f2b9d6623bcc2a88f2adc71f9427e96e2abcb3acc47781b12bca65f642a997caac71aec3f39562b1671264c594e8bab6e444abc5d4cd21ee07f4bc54e77886e103485953579a524862cc4c7153311534e6f38d23222544ce13d8ec6a85f348c68795432f2a50ba925d65d20e2492a985c8ed1d664c2a988d84f1852640461e94d52f12492492c9310a2af61d48ab913329a5492e924924aa85f379c7ae58ad991a38f4bac4eefa66e3bba925d21b1a46492c7ae5311a43653ec9888f5ca49748646f35311a622379ac68ccff31a1562e61a88f1246e61cc9eb520ba4163284ac55213993e484a7a4cf49249550ce7a48d14a87f50fc92558d1a87e3452920cc8f248148b66478ca4a41b48349165229a45248b2917d20d245d487e6a9921ea43b354c90e521b9aaa486abcacd55243d379e6aa921ca03b215480e593b9c6e64ea992d3251d894f3e9e788ee9bab141c6ea5877b0ee23d276dcedb11e9376e6ed8de31bcd65ae215996aa2c7369c8b15425a84a23b29eed3dd11e558aeb1588eeb14b6294477517f8eca45fa9a6ce39269963dec7b88eeb16b62d447a5851b0a223bab06c42b2c1963860cd98e0a36b06a48da5773aee623bab34d20f2cd13b8e1e28ee2b2cf18dccb354d98e325362907cf57241d3bbe7779794a07321bc2e88846b1df213442f8848aaef1cf4abb4eb3a3423accc7788f0b39f673c4784eb5b1de23c2cf5c36733d546868d08eb511e640e4c68943302b21d64c5898ad07320e5c1fb8249285e421c1178228a85f46843198eb511e622a43ac942f117a14243469357099e1f1cc7886dd2e0241fc73b8eb11d92164c7458f2a9d6b3ad4c4d88f09d6b3ad4b988509234218cca83876f0d1a1dc4b385731a8665cc48d086331d6a634447688a5326a5ab4cd08f8b202254f4aeb98d1268e50cc1248085207237dc1e38159041a085cc2e91e331c23852b98d7311d6b4684a198eb526ca63448d091bf2bae50ca75ad433207263441cb8399237e0564c1788eca6cb4d94a9e51a191ea50cc124903931a225bc0ac91a111e21f94a9e8eb4a34350ccc6888f502b240e44b78397073260bc4764e219c424682abbd29d2aee3e527b7c8f1237226e47b75039a0726514946887711e1618e47687e530c54b56c4d88f0a07340e496a943311e21f94a9e95d6a0736344a1992d5207218ccb568dc331a250cc0ac92d5207223c41e3886d11da021431996ad328a142475981b12aca5854aeb808504a202f4105937130ba23ca6e1d731326a541cc58954d11e63e2c808953d2bad3e2e1e388ed010a09440ac83251f163b041058dc29f1702141288fa531e6048c1038f8b03cd40e647a92d5328a50cc28495652072525c9e0820b31994f06a1988ed25aa23d4c68825102b23ad2c66d8d1078e1a34a1998cd03aa23cc9e09274a0730694a1952d5a866634422688f50c66541c3b7877125aa145c3469670a5ab6344a19844d11ea22943198e57042e23b447892d520724b54c689433089a578281cd5a50b4e541c81c92e6a5ab23b404298d12866)) (q (ReplayFast.packedGroup 6 0x530cccf86af1fde2a6c09293312d7648249008d01286641c41d08f491a46478c90f83331f4a415c87b93f72f9648749119542b33f23c49b99503217e4f4465588f3205a3f0c6428c71163e2a14c6b8b0d242a2e5c8238b5b22c22d8c5b78b77244e5abc97a8c79191a530c61096a110ee51c43b787712576674c216954d33564884923932f336e576498d922f2462562c812923f29f63bc4c1e8509186a56048ea819f1fce1a24acf84971ca63a04b40853d0a5a33e49d681f71fa61ed45588cff27ee2a6ca5d94332446348c9bf547191e21c5447893732a0642fc9e888f31f86142479687c10f9e60f421699d328f241043f1960b10ee1744425884d07423fbc8ea8689223e403ca3858d7af8623c27e1d50311e24dcc85f93d11f8560f620891bf071a60f2cabd3312d754f4621699d311e64f9415383672fee4f4484582d706fe655c1e395831dc64ae4c6b91651d86667c019907723b6584c8ed88f3204e64a415e8e2d25ca4f3c388951ca79f409c76588f31dc60dfc16b8fe7279e490c11f99c700e2500ca899720ac27584c1928189030e3baab90d72111fd655e34985b9209658ac9218f07033e423485e98d9a2ca55a2a21d519288542fe9b990bf11e21c54c6c50bf91e21c5443b85d12ce96366a81824b032e4dcc47988f131b24dcc28488f311e249c479158d9a7ca43d4ce9842d2c06567c76198d9217e3e9414499ab32ae55348205503aee64dcc284863d0d56540c96792bf078e23cc47893f926e618f4355850911e623c47c191d911e21c54478937311e63e0ccc187c132c94766476967d263e12648ec85670ad615a4ca793210e2e1c44b3d96712576167c34b913d2c114c863f285090f6a4f6c2999320a7f34fe4c0c887d0b4a230c78a96dd2ab22084c899271010a20bc8aa91bf034a579cce1977521ea6364aa957759f4a6574880905b23c609fcaf68ed9058e5dd41c184192dee1c947d157758d5614243da97750e524b128aad3f90dda230c43e863d27fa3e5c3b8993b22a95826b048fdf21e1659631e86ab0a121744cb2868922921f8c996598391e64dcc93888f11f0618f435585092eea1ed434287e30fb21a248a4c87710964524cc193bca4e30b5c22892709d2756247be86432bb940660cb822d2baa5624c85916f232e4064bba85a132ee6284c798fa5302365c4c7e4fe18ba221f48ac98a521124a32bdacc35184245845b18b77244e30a461e88f1163e5e24bda949b242d4bd661a8c21185230f48238b6f11e22d6cbda5331a08e2dbc5ad8a852f66593c9a8d323226e4d4472290f8a79f114427d86af279e4cc426f92f50a4e3f828ecc8bf23b14dce47988f111de4dcc47a8411034a604443b87151d2623c4c088d2911de4dcc47a81a511e610446388a8524422d6c92391611732407c99792952b16409461a8dcb11e2604438a887711de4dcc47a81a511e6104481582db21ea10841c99277305639dccca90df1d96110cbcc90b5045a521c01985cd079e5a540b499f333466574a0b839d23c5372e685907132fa08b481682db1b96113c6f697992a4a32ac61085d70b9a5a546ed963333e643dc6429827247a4c6ca7d8ef12492486c82b8de72432348c67c965c9b9723bc47a81a5082240a2749c8ed09321f94c16997d269a08b416d8e93089e536c6f697991fa642d4a4285d726920f3c7668e692d2a3c1c8808fbb1b964304c4b81191c2d3a4e47a81a5082240a2c08d373316a23ca9b9c8f311e24dccc0888ef11e623c49b988ed09fa1f9424c887d269a053c74991bf2fce60fc78398591cda1c549e693749d2723bc47988f126e623b427e87e51d26450cc88904716de41c468583c718e22a149108b5b248e45845cc901f265e4a54ac59025205a2d8c9cf8a99163e485cbf195d9247e08b461a87152f8643fc9db982d2d625af45868f15190a44dc98d964f280231e46468f391de2492474588ef029e114499f90312c420d5486099509d1732aca5794c32a9a5ee4af68d232e9e487c8869057241248749008e8ab0235af4bcb514390fa23b435b88c32e053a4e9b988ed11e63a4c47893e52b06450c80c842d11de64440cb83c709fa126443e934d0e2a4edcc1696b1295e4f3440c954d2ab657b4783911b217e0edc8605443a2765ecc7b0514391de065c22894eb22855af6b5e94429d274dcc47688f12926137424c887d27264d34774594f8d6e23c496383c711e60d9c15397f705ae21dc38a90ff276e653c867982d26ea3b24749883d21823b5c74390a732b95e9661a8c3d11e25e94bda5373a6e623bc4788b5b150a45845b19221248e4cbc5cc929518e2407cac5902530225e5c2288cab307223cc8168c85247a08b461a8b1f2f862c3490a935511e24dccc089797076e0eb4be1871530720f1c477814f11e643d41168f5311e24dccc08979711de08b447993e52d913d4e9fc88c30b4a3c54376903b1ea655343b892852bf23ba43fe93f11d96125c6ea92689ea73d4cc3b87fd0baa40829aacb6f208e065c1258b7723064d54b10970f2bb23084685931b185241c4a7d8c3d1de25ed49248c79191a530cbdc8d23243e415c90e91131a42343c67c8cfea4d349a476156c9832e092cac194d723055aee58f96bb32b2377ab5dcc3511e22c7c7b096bb1bbd604647898112a015c3e042824b27ca5c3a9b9c8f126e6) (ReplayFast.packedGroup 6 0x41c4b248c85205a48f4ae48b97244e576498d904b11e64dcca818fc32c9240b46428c7116b62a148b08b632442491c99799b7208e2dbc5bb95c9172e489caec931b245e48c4ac59025247a41c468588f12b1230848a78cab29f63bc4924993f0ede511c54d97b518f23234a6197b92b6e4804be19209161a655ac9fcfc31a1641c447993732a0659248168c8518e22d6c542916116c64884923932f336e411c5b78b772b922e5c91395d9263648bc918958b204a48f48a78cab29f63bc4924958918422c7cc9f8fc31a1641c447993732a0659248168c8518e22d6c542916116c64884923932f336e411c5b78b772b922e5c91395d9263648bc918958b204a48f48a78cab29f63bc49249589184214244788b1f0b9e1c5ca2c96f5161a485497a8c79191a530cbdc95b724024824cab8a9b0d5e4e0429e90e8b27f3f9c9218693161a485497a8c79191a530cbdc95b724024824cab993f1535412e4768a9909324e7c357904b1d26485cb3e99c1161a308497a856d18f26004646913b2a323ce49058eed1de23d24bdc95b6b2af2c7c5429215208e2dbc5ad9956ab6f348c6858d012b6e444c819905719f249428a7d589078e23c4a8193731f86674c47982a706ce422cbfb82d7229e3b443b7985323fa4b7c376943d2a7e0af46e6842f006641dc7d290a12c3e3b0a8a7d14f11e64dcc16b83672fee0a9cac483c72b9223c443e8fe7248608fcb5d84993392450484c8fbf31924a3cc2d995d21823dbab5dc8f10e2a4dcc47995031f865924ae4958918420d9c16b837f229e40b46428c7116b62a148b08b632442491c99799b7208e2dbc5bb8b97244e576498d8b1f1fce490c3498b0d242a4bd463c8c8d1e722a6c99896bb2412484cac0899d0d621a24bfb88f110fa61047e190711a165ee469188f326e6540cb24902d190a31c45ad8a8522c22d8c9109247265e66dc8238b6f16ee57245cb92272bb24c6c91792312b16409491e8ef124861a4c11f88f10b4265dcc509651033a33e4b9858419f7e6324c2086b110fa142494f87bd1fde616c971961aab033f9cac0514f91e656246108ee326e6540c7e1964906ce5fdc84582a7078e40b46428c7116b62a148b08b632442491c99799b7208e2dbc5bb95c9172e489caec931b245e48c4ac59025247a23c4ce9907110fa342c2848c35163e38d476585cf0e2e516488596f5161a64a415e921519f209f497a9245257242847618c7923b60464646914f1c5a675479c9077047e08dcb2e94992cc6348c217841d084a10ac54d937f2f825334ba28d0f2e9e482c67f5589a6e65abc47858419fde616c3ec85a730815726479937311e221f428495c92a06065c47893731f865924ce9850911e6092c87a92712b120f1c116814f32224fa4aa6876f0ee24aec7ce86af0ce64d2480889b927c623cc76594592216559c0b38fa52dfa0464b2395851d860a1ccae53e39f7e3b3c8ac85a132ee559c9f18fa52ca23b0c1439646a69323c438a876f0ee24aecaa688f33222053c11683c7032e23c4ce985090f6a4d24af696532a7a23c443e8509092e5164885998f2b7a42ac373946d23ca43bab29cfbf22b21684cbb96529f3b1dbc3b892bb2a9a23ccc88814f045a0f1c47892712b12092c0cb99d30a123e7497790110fca26e43ec97ff029e08b41e388f321ea092c0cb99d310fa142424b945922163824301956702ce257ca878fa5038e07248d857ff9f7e3f9c8ac85a10d0a559cbff98f32a4d4bbe47887150ede1dc495d954d11e6644411683c7032e142447887b5269257b497788f110fa125ca2c910b29da3e048558ed527e94bbe7df8fe722b21684cbb8f1f217659429f4c8f324e2092c0cb88f133a621f42848f2d26924fa480892ef0fc619cc351929f25c663d4c35960aa5df23c4479850933a6092c9388f2d26924fa44dc87e520221f043e7814f045a43d40cb887d1f3a382497786450c8619dc7f38e131da2614c376943d085e22d4c7a86031e3e406c9848ff325c6535c30f97faa5df0f1c479928f253e4bbcc7a81eb2c16559c78a9077103e09fc70e97ff20ea46cccb793deab9323b424c86af22824d34b3e856d3002572480c99111e5208b41e388f3054e0d9cbfb8ec70072453c8554f299e5214cc29785d11ca65c7a794c7e526be1edc3da87171f7d406628494591fce4bbaae4c7e50e0a5722704c14f045a0f1c125819710fa14242e7849728b2442c301956702ce543c83b81191f0a388a9f4c3c7032e54f43d8943b0e3e1c5c388843b088e3f9c94f81eb2f064fa415f803920f15626ce985092b121f343828eaf1c123f9c8ac991120315926478887d0a1223cc3ee87652c925aa479495a921da1bcc4609631281e0214a0985a711e2065c12581e524e24a7c3229422a827504c2d385f91fde45e4ce75413a826639438895ed1fce5562c72c8f10de623043ee963121da1d9428494130e22596c7f398e51e4a4a3c95f929d033a4264769956ea82723c443e850923921ef42fa87c128253f0e9b9850911e23f0c47686af0fca21dc2e887152d0d3f0e478871511e2540c9b999d3085a23cc7e194712a9a66ac58f8a8531ae2c3490a8c7116b645845b19221248e4cbccdb904716de2ddc85f8b97244e57648168c85263648bc918958b204a48fc9e88cab29f63bc4c1e8c352d5e308497a8c79191a))) (q (q (ReplayFast.packedGroup 6 0x3fbc042819d3196472cc0681c30392142443b87152d060e9c1dc93a7251a512297aca8524422d6c923916111e24dccbf199b730e22e5c80f932f252a562cbaf88f50896459c3ad87571956321461a8b63163e342c838948b16de411cc5a8b77244e33e4637984f22ae576492094d524924bd4baf97e311e24dccc3888f50896459c3ad87572916674ca40896f312e10940ce8509137a3c1c8e5977903ee070c0e4968331360e9c1dc93a728914bd6b158b0d242a5a6ca7d965d1a465e5482b8de7222634849408d0f18424bd4a608cfeb36f5f8cbaf88f511e266dc1c6842129024032cdbc8f1336e1aac9628497272623b4baf85092fc652f49b951f99dee47e2a5ec8f529024a2ca5e92d107660e5c1cc982eb36f2a149108b5b248e4584997922f16c666dc918958b2ebe5f8cc5a8c6f204a23c467c8b6f16ee23d4212904720e221f46858509190a4dcc61a8b1f2c1a5d7c47a84252fc662d4478819d10fa142415382ed24f64bdc1d983a5072e5bfc940871533a659d4c4d837f26123a748b290ad2ece3bfc9db828f052208fc79f91091e62371c83b94212bde3cbab06ccab324e1f1c94087152902674cb3a989b15365a0c6108ff925a22c349d398ed2c66103c1d583b3072e0e6490a960d305e4d44c098b972c6a59b4bda8ddf1b826404a60913f248a33fc7a497b9285d5f8e47888770ba25eeab7fcf070d5e23b41bf808522ca5bfaa3fca9b28fe5f8c5588aaf296215e489d54c196b631e464694c32982325464b933524121e8ca21569b96b64c6c9168c95192e4cd464687a322765a6c63c508da80231e2b4dd7b328015d7e478975f26e65a6c478975f211a53649b992a10c8a190c7f3908927625b6a950d373114642347698e411c7e5d7c2e888f110ee53fc950842f2da24dcc451975f254210bc47885d110ee53fcbb093732ebe423447894ff11e2228c950842f0922174443b9267010a0dfc7f785a70c12397c7bc88a3254210bc4788877063e3c547b75761a31e065c98456d191da5b4427d86af2ec25b84be691310b4e499c8088087032e5d8c0f4508daebe23c49b9908d2d3718f445192a1116e1aac2e887c70e2a5a84810969b109a1a2498c508da11a23b44788e6726e54236baf85d111e221dc9b994ff11465abc891908d2ebe23c4b57937329fe174489188a310ee3c1c35794ef033e19143218671224a42241e3884b109a214484f842d2b3e560cc0695690ea25bcc8908fe7092e5544a7c90c73252540c160509faebe23c443b819f0d463c1c9b994ff213e1d6444696d91bd5427e9b9909f085e43aa84fd75f11e24dcc04294ff033e63d484f954d1112616cc7e509f8ba221dc32286432112212c428884d213e22d480787d1263153bebaf88f129de5d7c2e888f110ee4dcc871979311464a8421786af1e0e53fc8b7958332c2443c284904ca21f06741bf9267010a142488798031df60724c42969d2df953be2e888772f754236846819f0c8a190c892908922de53bc216959f2aae1d44b798fe727a6125c7a1955129f24754740853d249a64a46f95557a9fe423432285d10c864494aab842d22de21dcbc99089033e14248ea823f2796551c7f354ef91e25a74a77842f084a43aaa77c8f129fe423432285d10c8644948b788772112212c45194ef010a23c4a7f837f211a19142e88643224a45bcb5788772f264224425819f224655343af8889276242b4c2d832527a65f0474484971e86208cb2591d51d925a0429e85390ffe1e8c83b90cd06ce4302a77d6db29de3f9c9e9888d30ae3a7424b8f4323aa5f0474488230a7a14e476487ff2ead53be2e888f110ee1914321908910962134b6d94ef1fce4f4c45e88b5092e4754301911f102a4724755964aa79702141bf95832b3e3b2c24b93cb1e3a181cb4080b72ee25d2c0e390baaa8f1bb4aa3508da9fe174445188772542463c2178197261155a60cf959f1e0e228c1bf80852ad2553416b82eb1e3a423476592d71fce418cb695569810a0dfcc7595689bd73c1c0428e9d31ea206aab4d08d2df965863578f0732c2462caa6837f010a3fbcc7590ad024a4594ab48deb22b9438e9b988a32ebe4a8421786a30d621744478887729fe56d445a837f24ce02147f7832530b6169c40f929d09961e8c871975f0ba223c443b93732b6a53fc93397930d5e02141bf88a3254210bc783916f1fc263a48df819d30061424b7e8efb2ad26284ab380bb023207241d9912ca1c7438c41f93bd0ffe200438c87d12c4e4ec43c05309817a0dfc04293092b494236042908d31b14c262d393090c054c6628487592dbd540e972903ea68721f49a15557a1122154aab58a98eb262a2bafd37311e223bcbaf824b1cce23b2bafd75f11e2540c98c85d72f315d7e478937311de540c8b78e6711d9540e9b988f111de1d643e38e6724063cb4476952b029e3ea2b36d5d9304e5eacb3657e5afca23ba901d5012e813ea67d488ee9b832a6c4768a85263648b46468c79280237049014f3d8b363cf2bc4cc352f1223c29b8d52d126653244dc9370af135004bc4949b24054dce47893732a0621dc2e897baaa07540cc5a88f2aa074dcc478950310ee1744bdd5351950a4d44baf5503a6e631c44798c3511e22d6c542916116c64884923932f245e2c7c284950316de66dc8238b772462562c8128fc31a16) (ReplayFast.packedGroup 6 0x4662bfcc249036204b421197f91ff6055c8c04ffb833a108c7fd82e924ed5e0e83b97832ccd534e99994d2a227348488954d39a42534aa63ce3311de38d4a635515aa2a23ba9f6c373047a4fb2987cfe51ca24c3a889cd2522255e566919794a6af348c9ab51879856461a90dcd29243540968129240b0eb61d491e56b3ad6648f2907d20f22695ae6b5c9110a3834704479524ba49623ba8e9c19723a54ece9d991bca4ef49dc47a56e3adc623b298ad4b52629565e2849596b2b7656c47a55a18ba256826d2cda522c5485e0ce992709fa1f9438a88ef295208b49ca501da03a23cac9bd2312b15407e94a901f2b1552a62278ef2af3b23b447786ad0fca13f4b5f875b0eae3d04bce94a91c661254c9b97c6afcb05749e194d71b4566bea3587dd2cb61ec28ccc7cf10a24662c46c8ef0ba25204c469799071a66babe4cfbd28f702e48ebd0f523ad55ae210956b1f4a501c8e4569b85d261f2bd0c44d2f4164f638e88f30f8e543426296b4a8ef23cc459875728ed6566cac91389c3f0bb4cb18e1f32795e268e59680a4b321344319488a6235fdccae51c180d6066cc4c5603849602149f2960329ad67be34e99eeafd35fa497951bda37a4702979c47f25e55c8e28486452e453bbe7779160a68f02e49a35269a1ea08b4934524b832e07ac0e29182b3df185424399eeac9b6114b265901a3863b1ac22c39102520684c22564da9ae4d1c76159e7828623cc116995d082a105c0ea99e6a0d754b4284906aaac35becab054fda9fa23d27bacc85205a4c6a7cbcf97232264ec7df5137950a23b454c939f226d468e09191a2b20b021421699049fab3fdc7ea574f91ea2304451875132bd451e47988a3228d3c0e47784511e055be6c1398432f565be4ba79768a2af48847ab9207241e44d494a9843304e66dcb0b513196de2a1454c920f226151fe9078b76a1a75da499d50e18b9a4382acbc8ef2a5a13f4acb50df91ea22947c757adaf5a23b288ac707222944c65bb95c0a39b102420d9752af4323bc35597a0acb33ba4abc5277a4ee59628d1c11b23456266bb691af31324732892d53d25615b0641696c0a77321f49dc51d3845a474c8b65045885e4112952cdaf25494bee2c692faa54b36dc952893d2e4d5456a8a85d1224a44c2cb5c3d732d55c5eb8b88eead9b23bca6b9008a5f7170497d4fd191de050cc0e8fd11e0e5b32bd6c5672f5945a695684fb22d23df285ec24921793ef67de88eeabbf577c76355d1991a36c4bac4fbd845a3ef2c0ed81d11dd584616d995ca24b1914892595b8ea2656a75ad247245d5b0e6f18ec6adb708fc349816ca3db175c2e88fa8afc7136c8034de99d8e3e946f4575f91de065c125911aa9a35344cef50d1a0ca4342be9c1972fa54dce47893732ebe23d4bf188ef23da113c22687152efe5e642e685d51dd23bdcb6d54a78e9a529a8f6d1ed2d8623b447884991d695b0ebf1975f2d8660e447a56c3afc65d7c47888f511de069411695390bae5e628f6d1ed26e65d7c47a97e32d8658443e3983911da54b4b4288f0ad874dcc8f687c72d8623c443b87152ba223c48f6871510ee5f8c477822d19565b0cbaf8cf9150a2d6c8b08b9911ea06945b18b1f2a72175c0a490cf1536437c8698b0d18424854a3f91571eea59328abd221248e45849979295186a58cc80f958b11e2455cc8094d5185230f443b8d29163e342cb72924b20e253ec98892592f565d3cbc455d191da574486797050baa3bda8f6d75f11ea5f8c47781a523da616497b51edad86556cbf1975f11ea23c4b0085d72f315b0e9b996c30f8e5d7c47a97e311de0694478871523da5a6cc1c814f2c220e5c1cc911b11da5c24a3d87e51e0e12643ab875b2f915a6e58f8a8511e25b0c38a88772ebe5f8c9b987c723da437c58692151a52321461a922116b6491c8b0932f17324a545b18b6f16ee411c913984f203e562c8ab88ef11ea10947c48c6f2bb2490467c8cab29aa0694b4d94fb24963dd41ca964d1fa623b2be4ce6d26a5492e685924aa3db23bc11688f5034a47b4968970505e60bd4be488ecad875d7cbf188ef11ea10945428cf905da387c9cf88f111ea109447782ed1c3e12640d288772d864bdc6428c3524422d6c9239161265e2e6494a8b6316de2ddc8239227309e407cac591571f1231bcaec9241163e5f94c2c8a99242e5ba4b278c2b2f4a496463c9245191a49247ba83952f1a53ac2eb94872602020c8f98f0729b9492658f921722c22d8c5bb92272dd2593c61597a51a52342c838924924363d746f392191a46597479c913f2dda65f487f974f161a4432aadc5a511e221f4476949309321adc9a684dd2ab55f8e47897e32d3a4dcabe9c22d2fa566debd596f92e9d5f8e2e897e32ebe23d49b988f1336e61c422591670eae1d6ca458c85150a48845ad924722c223c49b997e3336e61c45cb901f265e4a54ac5975f11ea520497a84211fde463c0cf8e7118de40945b18b6f16ee411c91395d9248233e461a8b1f089658ac58692152d36491465594fb078e142477f86970d12459c4de8433087e21dc38a9683324e0ee4b3a94bb1536567ca1f93312efa500463c8c8d298633fca198d232f2a415c6f391131a42494c900928124123084cab4fefaebe23d497a842111e24dccbf199b70896459c4de948112de3c1c35786ab11da)) (q (ReplayFast.packedGroup 6 0x21b438a94812d3a5eec7358de52922175c8018ebd1dee1094c18904311d9485eb0e88ef049206744799851303a08b40a18fbb2a5a485ccb488f0a42f5874c2888f311da485c4785969833a1f1cb0e87152b2a3cb4a8494a9293a400c8088425010a5d927d7c1231f5e5de40cf8e56a0f741ec8d1882f32d15faea5094a52f5636c494497eaa4bf56d4322864324be678a8c9c7df23255266212808529315876ab09372a41b2dbc823920cb36f2dbcbac99b72c3961f6c3e97d2aac355842e8886f107e1c544784fc791de06ec05a8fc6aac3558486394692df653cca4250ed91e21f74876548591965494a4290b5264a1bc43ff960eaac365f4ab090c71f1e191c47a88c30c5a46443b8876f10de3ba48ce556199f230d44789561150a48845868f57240e48bc90d8a9b2c7240b46428b9911de5ec4227911519563fac6108c711eaa48dcc6194d52b86390c72290f9241e4a54b19935724362a6c5868a852b86391472190f91daa23bcbd889572ac25684b1c8b9933464fdcc6896172f922c7ac68d5c32c7256845cc8a8524422c347ab920724362a6c7228e4321f2483c94a88ef2f62113c6558cf9205a32144788feb18e248bc88a8c211eaa48dcc6194d52a120f3ccc485d720e230d4ab0933b2bb23dd4a7d98d129863234bac93ad045a439c8eb53579a164d5ca7d8f75304e455c9d695cd163d570e47797b1089e32ac67c9639205a32144788feb18e22e64ad0921b15362c3454292211eae481c917911518423d5491b98c329aa66244368c352ac20b6c86395c311e223bccc495612c7251ecad055c39a165b949ab94fb1eea1044ae198272dde58caae1d7ab1b62570c76b995caddf4a549078085084a47b455796ef019a42b291bcc3511e22a149108f57240e562c91b92952936483aa3dd47b23d95ace61a88f12d6661d4c39d87326755d7661a88f12eba5ae2bd8d6392ac20b6c9665561aac2431ac59c8f110da169435b85bd21fe4b1cc5954dba9aa3dd4a6d521b91e2486c86392e13312542442887e510da558c27e84990d6e5ec4872862b09ba56e4bdb8562a4371c5447855a1a18e437c47795a1089e431caad814324355686ad084252c723e2447755a1a18e5586a929560a43723b447887e50e2a556c27e87b51de64074a8458d1a87e634490d54dba9f64d5a863d0c7261623bca6d844f2b41536e47794db0492431cc0e930aa18f431c3869692a18f65f447890c717322a149108b0d1eae440c94a8c21186a58cc478871510da458465594db11de050cb1c81b105b610949eb94fb1eea5da4b1b80852c765d240bb8179236e2a6c7a78aaf2f9665ec0668fa8aed330d499b8b9911de5da499d902f2b9a57029ebc8ef03622e645429221161a3d5c8819295184230d4b1988f122c232ac78993d729b64cdcb1c902d190a4c8cbfc92ed2f1623bc0d8842518424584bfc9749010a4c8cb1c82db17322a149108b0d1eae440c94a8c352c6623c438a886d19563c4c9eb902d190a13f4cd98f4721b6630cc3a8c711b6263c47d285532c293d1ea6d88ef03624bb46859356af172a6cbc590db2d6661d499d949b1e8d431eba088f4a36f23c43f28499275646dcb0a8f1506663e94b0590c70072034c8cf55c1a54a43dabc5cd0b26af33e4838943f2cba486e90d93571bce415abfcd323195623b4bfc88f1242e536abfccc7117322a149108b0d1eae440c94a8c352c6658e48168c851e264f5ca6d933711da4e7c54c8f4726765acc86d88ef2bce10940d8824919f241c4a1f921b20ae379c9ab965d31a2342ca61812d2cf23234bfc95cd03f25d64221978aa6475d044785161b0a2536a857c367215d536ecbe94daa15f496c8575215963e2a1490a91612ed24c8cae055a1a44a23c2a6dd4db2616568447697db244a23c2ae0cb1f150a48548b08b6f2b825da4cac947eab435a7ca6d5225aa4a66242e699f2a9b7536c58f8a85173223bcb1c922511da5f6cad081b10496021421290a31bfa0b6c5869215150a48848b08f1322064a546f68c2127ae41c467c8cab205a32144788c352c663fac63898c32df253547ba94fb287e486c82b8de726ae5974c688d0b337e530c9b48f71191a4fdc87b90d2a9b723d4ba088f09fd71c549458ffaab435d044785225963e4894542922122c2440c5cc9295326e58e48168c8511e21c54ba088f50fca23bc27e95a1295231c4c618b0d242a113c7f58c21186a58ccb7c8f75195653ec77894db0886109416d95e7036260b49db86ed1e2a12649cf886f19f241c4bcc943f2906486c82b8de726ae5974c688d0b29863234898824b010a501c6fe90f31ee255ac06980db218e4eea898cb0d163e2dbc5428a99226239a484685f11ebd5686478963905b65d0496657e391da1594bf14f5f96663d7a869d0d32eb158764788a85211a5874bac4fcf8f8e140c7e794b89ff75dfca42563991e258e438a88f32efe1c54a3b9482a11b30d4846563991de58e447a88f1034a58e447a8ffb11da23bc22795a1331158e647988f1115258e4cad9740ac733fec47688f12fb6480a8d4c663106246a27b1cf630c0546768ce96389ff713f47fd88f30f8e5a144784ffb91e23fec47987ad28ee1d6ca414ffb91e25afc4794f479e9e2dbc77797691e8e2e648d08b1ea6033c1c35793009f9b3f34a4156b9a05e61ccb5c51999162) (ReplayFast.packedGroup 6 0x5ddcc6091cf2e4a23c4c4d97df084a5ddcc6091cf23860f1c0a39481010a0954c5d98c1084a42ccbb2976f081e070c1c1837b33355c9647887592fbe459ca4097253136470a8e7c425272e5b340e182f3072e101abf2d709010a1094bef97e52e12473c7999458afcb23ccc5a983f072e0e649b997df3066092cbf294d703d607141145459afbe62d43e38085084a23c49b9928b28b2133c459869d0b2a492c2dc8ff72c5a5fa47bd8ea71cf256ca925c085084a23bc12581eb2496073c05c80b5210a525aad9d1cb2b653cce8e79709010a109445188f126e65164c1984cf0d3a1654799824b1ef607aab9cc87d2fbe0f1c34684cf2e7260d28e7d7092fbe5d7c8e79372b06b60d40ea81cf03a2059ca1091cb02ca4e2c2d38f6322e6125cb1658358496053c116983503d55c26b8488ef225e4e7c21292a52d62626c47856b191da23bc8d088f309fa4704b5888f0a3835f7c0a383c7238623cc16d84112bda470493997552aa54e7eb8488ef273e626c478539fa0e233e46428a8511da4e7c54c8eef24425c245cb8f13240e4efc94a904716de23bc89791a116b64c1c913952f2fbe4504c5a8c6f161a58dc99b97b3230e5d7481284fd084a470c47896ed263649148468c8d1e7250fc9458c3529025afcc93886d26fa5cfc3ad979f2d56342cbf58c212cba3d84bca92091eba484ca6951419cce23c2897d7092fbe44bc8a088f0a25f23ccc5a983326e54506476970911de1abc27e928b22826744b3e88ef225e174438a8e632e6a14b47e0570991da5f7cb8493658492446c9b295d6ae134dcc47697df2e125c74cf798b4ae3b1a7427e88f30f8e22ccb8e9437328d67be7da885510de16f4cf7996729115c26116970923424e52b84d7092fbe62d4c1f88ed32c6438488d98591e0e4db4478570991e65f7c0a788ed2fbe23c48e797091cce616497b536d91da13f438a94af2d0a59f49e6876f26d95fa63e387572fd23bda799d7df30a656728e7c4cf0d1a5ce447899d30a1221f43e384252fbe0f1c2e88715290259d4b52990b215a0c7c8e78399071a0ecc799829122125c54ad29656ae2b5c5479751cfa902142421298a7239e387c8b35709afbe23bc226970911e21f1cb42530fa61e3bf28bdc11d2db562de43696e5316d5bb6b7690152e4e41dc247856722f64b6acf7c59510aa16f4cf79466afbf5f7c47a981d2ee65584c59997d2b995586ab09372afbf5f7cc0e98b32f3a377428494d09bbb5584c8857dfaac223bcbce991131655e76c598ed7303a23cc3e3979d2fbe14246ee99b92b9a5342cdcc50911e61f1cc0e88550b8a1a4c81b99b91fb64544a998ef72a1a64f438d886b297213147e794b71d623a9c350994a9bbb142476b981d2ac221bccbe85a53286677c6ee94d12e8e17440ce86ab2a4a1c6c426970b1caa4c4c305811b2e22062c8348689007a188c3128f3b1e6a154c2a481f52de15f7ec5988ef2fbe65f4ae657dfaac24dcabced8b311e66074ab088f126e65e74bef95cca72717449c958b3b2fa62ca80bc071202e64b4bc058b3b166650c47858b391e262ccb0791291ff662cc801956126e5583ec0e86f31196583ca849989244a54943fe85d70b9a580476d500391de08b4801906b2f2e23d2801c8ef028654248018fa521ea1c54c0e8feb070641041bd990b293a496c80e9101252623d48538415082e230c87895731d965dac7614feb9fd623bc0a1950920063e9416d94389fd75e5c47a5129b1665584c0e922b11de4dcc8948fea9ff762cc47987c72ac2607491588f126e621b438a928b1ff639aca4085092d3a61ec6f298ef29222144262875b0c765dfc1bf96b522fa1ef489480870fc61f648e396df20261e848f39887064d3feeab0937311e623c49458715303a48ac47791291ff5471e47786a10d12471ac59d8b3303a4d1447858b3b16623d4bcb88f0afbf23b427e981d0fca5eb4bef58b391da6074c599296afbf2154bef84fd10da1f1c945943722324a7426299492195497e21788c31fe94a5eab0937311e223b4c0e84fd0e2a5424cc49565079e175c94b925f2f3a23cccaec4112d6257b4cae525f91e266242eb88ed24be5afc945875b1dd1497e27e88f10e2a5594ab0950926e623cc80e84112d624c447e9581d91e26074284925f11ea485c20895f32c3a40a412a886d0e2a1f74cc495090de60b6c75e8de52922175c801907b33e642bc988581d91e2497c47a88ef033a40a4b0e8255303a61447de95f32a5a050c38a950932d240747ad525f91e257cc3b2961d20525404c28925f2c3a6144af59217211609541b382d7273a0214af694df0b4e5de418e9293300a65548019038abe723c490b961d2be623d481482db082209540ce92bd084a3ee4042886d0e2a6624a848dc920063e942fb9614abe75e5c4785725833a1094c185029a052650c4785029a05223d4b0e98512e4a54044785725a05223d4bcb88f0a05323c447690292c3a23c4ca19850a05340a4ca188eea0531f9438a92170822067427e961d20521c54436961d1cce3f4c41f97252be540a681494a933125424b4297258bae407287bc2552f5636c471e90f71b9e5c9476a9906a0f7067483d521791e6485c47a96891c9e190c32288f125163afa727d61d0eb21f1c478928b3312393cc288f2ca42f23cc90b88f11d7b14240ce87c72c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x4fb47c28ecf1bee10bca1e98c8a7db4fb4bef915f010a09240cb95cd23863e941e381590f9a496c949982f1bea64c4a714dc5abae021487a8249032e5f7c1e391c302b24aa46e294d71f0a05ecafe8ef8a87b1bb4a1e91fcabab26e4808808510fa57548cb98ed31e6190cc9d8e56abb3437cbef92f324e232ac9b9902d10fa30d4c1c88f5190a2e647de92272bb23dd4a7d97b929863234bac933b18424b0ca0e88532e523efa89bd0df26e638f4542922116b63ad49238b0d1eae4cbc8238b6f260e3d94c9b983911ea065c97997df205a30d464288ed226e13f43f293652c6a11447f4984f2d6632aca648c2118e24cecaec8f7529f63bc4bac8c8d298659e271ec249032e5734bef91c310fa5eac71e93ad217a373c7219060acf35f7c7f4843b08a2111c1248197078e470cc1c97b91a1659e485e95f7076e64ba9b5c8f5114a43849b598e2a1bf5f7c0a797c33072437cbef83c7032e08b481a88ed0496436454d959719564dc46388b0d25e65d7c96198c6aebf3084baf871511ea18cc2e898671f3e3e6c35186b10a12676abafd75f1f52481c22383ad076e02e48e192a91f4a535c75b92932bf60dc4cf35207963e2a149108f57240e4efc906923319f240b461a9839190a5f7c5cc8fa9252a48dc90a96033186576499d8d0b29aa3dd4cdb94fb267940d643e8499269a60e447a90350fca13f4acb9371045a5f7c1e388a525e6438438a98e3242257dcb4293cd1d964dac2ea8dd52a9a1f3c3e095f924b26764cea93f303aa074ccf091b3325a470c97292692d0e1aa49ea5597b07208b40cb88f5114a4bcc43e97df08a249c4acb88ed09321f949b2934d1dbe4f1478390e10e2a638ca3b8e312bf14dc6c1c88f531624dc473388eca8ef20ec41e9686a5e760e447992f3298e23b2979c8f33072399c47a54c791ea531ca7f9371afbe053cbaf93711f51531e8b797deb18f23d475798c6b3b71c54b50884d33b55d96c7a83a1103d5c4ebef93e52e2540d645e9034b18f23d445290e131c723d4ace98e29dbf13f447a868d0c663b7ca83533d991a530cbdcd7b919f241c499e5839afbe60e48df98c7316a23cac63c8f12fbe60e4c639765028e4a2cbef844d11de1744a635765afbe60e422688ef2eca626c478576591e2631cbef91c3084a06743e39839089a23bc284844b2902674cbb290112d05631ebef9839237e631cc5a88f2b18f5f7cc1c844d318e46fcc5a93730f8e23bc28492f328ee5c62c63c19d3072631cbef97a126e5631e47897df3072113421288ef089625bc8b3928b318e674c284992711da5ce49b95839833a23c4c1c987d32ba5f7cb8483970732626cb665709b07261f4b848f6732ba525c7b3983930fa6574c4d9790a92f1c7cbef82a7055a0a944798411292e614cc4d88f30822525ca37925f2fbe3c248da886d0b4a23cc16d841131a63f14828939b1da64402bc8c8f308220b6c203841f2f225f7c477900902b202e4b8b9539046242741de83d11dd6513a84ec8f305b61044bef83bf213a3bae775837b06e24de4af69562b07323c4bef995d30fa5c247b388f324be60e4c5a54c790fa1694bef94c72f3560e6bef98390d56169428483c7238623cc16d84110c7a021495f9097220258447d299a331fa3c5482d9945321561f6b848f6711e6657447897df24be60fcc5a97df307221f41c685a510363c541cb82db07d6021418f9373202260cca9e987c9ecf23c47b397df297e626c0a3970928565204b9f937d0a121c54cae87c7321621b4a1d928b2f3e0e5c1cc83b10756536485894b52e125f7ca408ed531360f1c8e1850932ba3b2c2ed90852956020484b8ec7084a42b2a5ad4b523f2471c2ec959b2e7a52ac08e915324de0d8ca8f50b1afbe051c1e3937d2d8e42c42178f15280e42ccc5c95db2ef6103ccf69084af3f52fcb84942b29024b428fcd4b523f23b12a6cd7df07560ec41cc8397028e0f1ca1594812e7e4df4284928b0f8e5364a5a91c72e7a57acbcf915324de4594842836330963b34ab98ee7262a45ecb80573d90da1c54284928b0f8e5a0caad977f2e7a1f647a085a32e7550eecae8f6704a25f7ca5f9709285652049a3943b016a421496854bfb2ba60e4bef555b8e2a1f8c7794f67ae126574bef98391ece4dcacaed95d2ab65c24a5f88f0aac750148da9610a97f5f7ca5f815911da558c27e87e50e2a21b4bd690dd10aa13f4bef87c7286e3ff4c5b838d306d437647982db1f0643741cb839924be5c0c353990d29d617ec81d92e31fa5437647684fd0fca5eb486e886d0e2a558ca5f92f911864becb8196c71f7e1a9c7e287bd31a64b8ca90595dae12556ccae88f111da558c93697df071a13f43f2871510da5b947e8842f11763fd447987c72516616438a88ed0fca13f47ff987930423d04b9a884b1d8a3924426885126b16166c2c87b4a4db23b4478871524d96576aad970932ba525c20888f30f8e23c443688ed0fca13f4c0f8fd1085e37c4b834fd1af5a23b4b8196c70d5a3f42caec8f111da6514936d7df078e470c27e8e672aca49b4479909732b9556eaad9709afbe5c24bf284252eee63048e797252342626c47851a191e60b6cbef84252eee63048e791a103e6021412a98bb254a637c8e191c1078e4fb47d297272eca0dc4a2791e3070655cc71095a2ae4b5f7cb8497e5084a) (ReplayFast.packedGroup 6 0x5e6447a95551e1e0b6c22680a303621094a2d95371b7a08bc8b6544d807608cc357886f0ba2059ca26811d2bfe3ddc76496d51e355556aaa985511e21744bcc5555b0aa23d4479964111da649c4785855b0aa555447a922d2d3e23b2916c2330362028c1258fbb0bae48b2aaad29911ea6154aaa90cf32fa405401d823310de0dd447893b70e2a1f9424c86ed305a629c40b88192c7a4d2ca84979925c2520c1e788510bae173428893f302ce4844b428e91023a39a475693bd27aa17c48d492e52d21629e478929930aa5554c5390cf276e1bb43f28715173265f45868f5911ea405454c8fe51e262c7c98793bf252a562c61a982919f221bc8168c851956342c98f934b290630842889633295231c4c6196f929b54c7eaaa88f505b64b32867c8f5202a23b2c53d299314e433c98f52c789fa59f429b9684a63f13f435b88f1276e1c543f2931f258e59f49a985371d325c12867d29911ea08ccc5380a311e221dc86785d704963e9ac53d85511ea23b4051823311e25e642eb824b1f4d3c3e0dd8f0eaaab23c4aaa88f30e2a1f9427e8ef2aaab23d4c2a88ed202b092c05182331f4e23c42eb9798aba31c54c92507385ea41ca916d79911e14c6e6428c6f11e64c6c91695d12029615647a9855072e0e6422683b3034a5552c2ac8f5089a6154c5358ad9f0a5042c53c8f111ea113447981b12fa2629cb95584398de610c99d8c6f11e64c6c91698ad20dd3efe3f28fbf2aba4f6c7a2583991e223b43f288772a5655742ea9686b0bf23b43f2985eaa775e8c47658a3a516628ac92c0a32a5664944765545835a4ca47c29544a9fb53f447a58ab91ea1d64c5554fd914a53f2c51d35f31455f5e7b2930b2fae23b4bef844d23a7065c7b297df029e474ca9d57d7ad3e3d928ccc69f23313d967b288f0aa7723bc116814f2a7140c69e190309f6b21bc2de88f51f6a229442a953b291218dcbeb4f659eca23bcc1c88f524864ff43b8876f0c7a5f52921cf6511de626c7b288ef307223d4921937b2bba09540cf92bd262232ac9ce8d0b150a4884c198b5b248e53d475a8b97252a48c48238b6f161a3d5c98392272a5e3214c628c7111e640b4c61887d1d5e43dc6109843263653ec7789839190a30d4bad5243a6f65f7c1e38f6511de14249219097047e45aa921d5dd010a4dec12a98c511e65f7c0a383c7307223d492195932eee5de475b81772ea9490e7b292432fbe4dec8e198c511e63e94aee8085273a09540a383c711de478c43e88f31f4a60e447a8f6511de142421795851f2e440438b9255321617ecc0851e3aef2478c0bb96db037e0704cf051e3810a0954479914d23c641e4b7e81eb02ee05ec71095ed07060dec8025311a6f6577412a98c511e65f7c8e183672bd65fdc988819f257a66647d28ec7024e4a4cba65311a6f65774c6297df23860f1cc1c88f51eca4c446d29096a62323cc1b382d726223e94ac297beabbb60e447a8f65318a23cc9bd97df238623bc28488ed0fca5774c6288f31eca4decbef91c3078e0d9cbfb90771daa425c0918da5033e4af478388ed0fca3d9447796e124753b56bef937b2386631447983672fee41dc16b88ed0fca60e447a8f6511de14249888fa51d8e429c48f953f1daa01f46f492e533924a94217842d1cae657c32186450f5a384c24a91711e0e19bc948998f1d295776ce4887d33a61abc24c96e12bba4b6c321864520ee596ca11954d065e5852aeec8ed0fca23bc28495dd284a490c88385332255369611f88ef0a1245aac62d7df26f6470cc1c88f51eca23bca7f87592a366314b6c819f1b4a23b29bdd83911ea3d94c1993729d5f19143218eaf26f551863e387591e595b86217842d10fa5f0447687e509fa126473696e128c2166c852575baeb65ee26d2cda530625ddc78e58c591ea1d64451928b318a523a7b2d7c31eca60e447a92f321be4dcca4990f5326a169443e97df22be38c438b84972b9a1aac95d8f63223a147c88555cda5e6437c9b98f652926457c38b983911ea065c8238cf92b9a230c87a96c1275a44e47f68f151a165f7ca638c7124e232ac542922116b6491c5868f57265e470c8168c8517323ef494a901f31865354aec966915363c143f280d73002577ca3c515fafbe457c042983911ea08b40cb85a5118643d481d882f1fda3c54c9a8159298e4d1cae691c31f4a21f4878947521fa429c7cb968f1d9e55bc9cb99711f42501413f8ed908760decab996f6a1eb43d4bef93e52c99524e7b285a5307223d446190df25e64dcc43e88ed2926126427e87e50d6e13749a691432d4e209437396e31fba5f7cc2293e511da524c04386b7307223d47198ecb1d86452c9b64fdd9d8a60e447a8fdd0b9a3a127b2d2f3205a3214542922121be2d6c75a9247161a3d5c997904716de4c1c7b2993730724dccbef8159226e531c63898c3268e5c4c68592711956065ca2e915f1c7a57348e18fa5078e33e4a6a95d90a12575c21d92a90e2e173c885911d24d255cc1b89292a553575cbef93472e26092487a819710fa0eb4bef91c3307223d49548f851d863b44afe8fe71b9e3e5aaebc509010a5f7c9a38249032e0f1c8e181592bae54f480889b91b8a173c885911d24d205dc7258ef89b8b3714aeb953d0a120214bef93472e2660e412494c721ea49c447a81972b9a470c7d295d50f4a)) (q (ReplayFast.packedGroup 6 0x6534b14973311da4d04764859b10de5234478507f91e61f1c176929d034a113c723907f034a5ccc476844f2b1941fe83f8ea71d42429c4519045306d5636ac687ad0eb61d5ca298ec50b424ee4478554baa965ccc476856527ce23c2aa5d73311da1f9447853e791da13f49f3554fb29a4c2c0d2822f2e6623b4aa79823023a23c43f284992a9623c443e973311da12643f28f830dce5f048dc8ea52cbe220ca16554baa9613f4736554ba53a4d04764859b2a9565367b2994d2e6661844765733ae6645bcbef5733817a069422792f106fe448cb9956298bae16e4b14559f8846567a822d04529c1636e47a88c331b54dde9bb88f4b0e723d43b8864523215adea9585172305609ec1396b7186a61ca9bbc8c326ed663647a863d11861d648c85677878e49aa6ffcdff2ced3ace75999b4a69f0acc0ad934eb15b08ec01d83c724d64fccc5691daadcf46fc8fd4eb3a6163acc477552daa5a66d49b9552daa5a5e14bef552db36a4dcc4788f652a5a5a74477552d91de54b4b7388f12fbe23cccda841105c60d9c1538f65331a626c813882f23860f1caf59933202e468c76356e7aa5a23c47b288ef11da5b9c46085091d0666b4cc696990d4a20a44138f650eca5a8438a92e32dbd54b6bef98b511e566d6bef99b52a5a142427e88ef11da053c7d459b59eca66d4c1988f11eca5f7c226844b11de43b4cd758339eca5f7cc1997d7338960ce47a9833029e08b4a7e8f6521da3f52a7ed4fd1eca43b4478819f2b3a54e4388986111d967167b290ed338a38e4b8c59c5b38a23bc7fb8f65336243b4a35868d11e21f7437985d1313a62348cc90211dfe49643e087ff0d4617e475d881cb38b23c443e8f6521da6714b8c59afb35e435ab2ed65d2f295866b0c8f64aaf34c2c47785d12af1435e86b88eeaaf355e4a405795af2a4ccc8895481a61623bca4088f51ea25534a835113a226379aa40d30b11de23c4a408f509eeb3dd4c214f51a61623bc7a8994311e13d467a8930b11de63dc4769299316261a421294ad010a21bc2e888f10e2a6054779955b324640443ec8f070d460c7c8098f15033a5d94a044f51a5323d449d94de79bce415a9d9c8f125164c2c47798151fee1d3487687dd24723b1426393b30e3e0a9c9d053b391e21bcc1e3803b116621f496e82bf27664b94add94e71f0d610e99d8c85308548e63e4836f1e593d4698588ef11e2650c98588ef11e221f47a8923911ea23c494c930b11de5a94985981511dd5a96346916b2d4a18bc318965b275223d47908ef3202210949da94389ea323b428b84991ea24d34b8c5239a61648e4985868d11dd4ed61829752a5334c2c47792992b4e23c294cd29911ea4c2c47788f110fa23cc7fb93b5033e18c48e6965b1d464c2c4778ff711e24ed4318965b11e64a649d487dd21da51aca3c4ea3b3a61094ba98ea3261623bcc4d88f09d473a8c47691f51bde0a941569085076e49f26f7d1f5078e00ec206842506ea37bcc94827d06020c1c95c94392be20e0c1bd90c105a64c9c47f4ea391de3a8cb965327a64e08e47a553b5a61623bc284868d22d54ea698588ef1d663fdc47a88f110fa112c9d486312cb64ed44768ea32ce94ea647a844b26164ed49d488ecb36323c487699b0a5334c2cc1959af8c5e18c4cd7530ba6164a6422788f508a223c4ba0844f11ea1144cc2876d0ed63ba487099e2a1a321bc76590d126b94a6694c97d126161744478871510ee59d41bf999d2e660a9cad355e991e21264af457d1a61602c4478999d03621c5497897d111e221dc41f599db33a23cc9159390b33b23c4cce88f52f2e4c2c47a93910c5a02c494c82a724e265fc8f490c4b33b4e4447a862d33394e460cb930b016223c438a8233272223c494c8499281623d44528877261602c497893010c06169c84488f1261602c4a0588f50c665f44bcb5089a1124654ad25089816223c447a92f110ee1c548449796a72323b49c8916d029e4a9a844d6751f91502ea0582332112590c0cf999cac874a6447a930b0162502cb2193012d8a6672844c8ed2722067ccce56c591e221dc31a86372d8a42248ba542591da15b4a1251cda39a23d2985d2992616174443788f10e2a59d4c2a8dbf0c666644b2098aab3234a6498585d111e236fc4378715332259d405188f306ea42ac98588f10e2a21bc94650ab846600ec0a7964121566474a78924f283650441db82ad2a8a45b2985d29930aa438498588f10e2a08cc7889741089a053c8c0985511e23c44ba09641261546060d897d123023c1cc1c4f11b0aa23c4119930b0eca5a7c788972b11da067cb1f97990bae5e3a985d85526164c6cc2a8fb51f6223b4bc388f09f6b23cc927837530aa4a647da814f078e00ec11990e128364ca447893b70dda4dac9af853f2d094ca647680a32c7e53c499499c72a894c6ebcb88f09f633ec40cf963eb087610c71f931aa7570214a2859c5b38a23c2bd7c8f10fca1264bd793ab0dce4d7c7cc532991e221f40a783c7007608cc38f82ad054a3e149948ecf2c7e4e3c4768f0709321f94c8a9495269a1b9c9af8e5d1f323cf40b44eb7855a0dd4a788f8500d203240758eb72c0d5e1e3ac97871f66628a7ccc8f11f324d0c72e5855a53221bcc2a85d12aaa1abc28b88f511e243fc9c987e529ee3da40d89808aaab23b447898550ba2) (ReplayFast.packedGroup 6 0x4bf6a96823b00e60dac052837f25fa02149318faf31ba43acbe74faf810a0954759823b00e641dc8248ec702363ebc85381d6a6cf3acc9b3952d324223cc03984110476112ca67983f072e4b02c90d52d26ce23cc31e88c331b664848c8952d26ce23cc1b598db078e5fdc9bb592191da644c759823b11e601cc1b580a524c646bc7d2811b2afd4dde47980730c7a230cc899377324249e484bc23b028e425cc2651918c7a230c8c8876f0ee24aba9b3c7593299533ec6d952d056602bca67934f250623b483293670a2e61fcb99994127de14d48275941aa5a3acc11d819d084a4a94ca099451f1a622c9c3587faa5a533c476851705664a0c9b3906511e202bc0178ecb1d6608ec0a3987f2a5a02bc9a798db02366194cc688c30c7a23ccc8980732d196196a9694cf11da548cce4811b2a5a533c47688f1015e4d3c76598db1b6a08ecc32834b06a6423c840959111e66544abd900aa11f3e348055865b2d63acca96952302360acc9419367299e23b447880af269e00bc76598db0476051cc32900b1f1a4204ac8870511e60dac771908f1f4a561cab9960522d259fc8ed92e5307561fec3f88ed0a2e4a0c9b39065118618f49f790b72e8623cac3fd523270e5644479807306d655fc064987f22d23df48538f0b22ee05bc3218e57010e05ccbbc594191e60dacca0574386d661fe057802f047601ccc3f500b9d663b1cab692f1254a429c72b900b2319636ea968eb3047652741a7835b05da0b5c47a88f32a46636c9a7974311e2145cc7c8f8d33924e1c08d956d1d8e429c89258dba93a0bb447a98db05ae23cc175952d1e3a428409381192db2453447693872b2223c2ca2d9452a6936d66da819d033e6352cc5d28b33165fd26dac8f10e2a36d4a9694c53202509cb7585d92b32176c9c659018476051cc80811b286164067c699009b6b23c4a968eb3047636bc6da8db72ada429ca8584112d3a23cac28d081270d542ea8588f4aa5b54b447a8f6511821d94c28995f214e5d3c47999b531aa067c98b991906ce61ccbf9850926e6051c1e382a711e2662c813965b1fce3c3476892df1b9a0af401999331eca54b4ba782d711e564cec99995511e60d9c15e803d1b9a64cc76396cf1dae64e2caacec711da048c12a808532a96146c289373b36a4dcaa96d7332a594e1e01d8f8d290208ec1e39523028e05c493999c9270d653645188c3329951ce38a886d31a55f66ab997d89ed723cc7b59472ab0f561c712966a9c5f23cc20a81dd1c5e46ba9eece2527b95a361b5968caab308bca9182492d6e1ec29bbc8f50c7a4ddcaac9586aa171d94a8551d391e6104416d91aea24b23d48c6918b033e4bc621788c325495f6684197d89fa73f4c978844d224a474a8fdd2f12f463f4a892d2f12c823f4e7e988ed224a06948fd92f1089a39b478386af223539b647887171c6a38c447684990fca39b49a94fd39fa623c497888ed334a38ec0d2844d2e66053c38a8fbe9c7723b4478912509324bc47e9822f034a113471b8e3b029e1c54a31903d26e947ee7e988ed25e20694226952b0a2e47ea892d2f1089a23c447687e51fa60694892503d91da1f94ce08e6d2a5640f2a31cf070d5e518a892c22f224a571a7e9d9a511e25ccca808f64b34b23c497899a511e63f4c767844d034a532cb9995d123b9532e476973329963d92767c8f12e6623b4cd2992711e53f4e47688f1334a23ccb999927034a4bc42268fd302ba057c84291fe9fa7520c478822f034a23b4978844d28c640f478380ad210a3f4c7678de30e2a5eba7e9c1a523fd378eb3b9482b34b62d49785483b36a4dca978d2f111e25ccc38a977f2516520ac92d7df2e661c54c92930b034a08bc2088073334a03243e38de31fa623b484892632c894bc697897df261623cc72083cf10aa00ec1ba92052bce02b48438f6b1c31579e47995e706ea4c2c11799a500e60694c1184110192378c70582db2bea4f849ee9993290e38bc7148e250886476c47f81911d8d3906478871521694bc6ad388f0b29b18f444d5733ae66653405881a5089e4bc447888770e2a20fa9aed35d0e2a23c29aed733329a21bc22781a501624bc441f4fad91e221dcb435733b29a02c4b9988ed089e23c43f28fad26ba5ccc47688f1091e390471f994d214a13ecc244dd1a61601cc1b5822f1d5253a46e896c2a6bb4d74478844f329a02c41719733261648149309363202201cc1b588ed309213ec1179425007653a29aec44f11e60bb4ca681a526ba4614743954f23c25ccc476984909f61f1c80396551d91498617188ed1f5a498447891f709321f947f1565591e6653422781a5230a053cb2a500791e6132c8038e6f2191595601d9654a6bb3a1caa7994d029e5ccc22780b126ba0bb422788f31146429c7fc535d87324d749559260a6bb23cc8f088ed1f5a1f1c955935d2109401e47685651cea1eac803535d91e661249ae802f20ca595476492a30f5639d2b2ad6551eee0f247804e8785da553cca688f323c206947438e4311e53a1e416859b1d0e429c45194e1085e3b92743c82d329a053c405811d30dd390e1c6844f329a06948c28e4323c25ccc47680b11f5a4bc4743883b106e5e14af4554f889e5ccc476994d0162553c7d6cf070d5e3eb2aa7d94d2e6623b4aa7984909f6552cb14907f0a5659f44785629aa96))) (q (q (ReplayFast.packedGroup 6 0x4a6c41d9488b37b21bc2e8851710aa66f48ac9399315d40c6477822f206154ee28484fd2a753f269598fc92a59647e11d811b323e4a3cabf52b3a56623b4357851711e261a4a4a92b311da4d9c47886af0a2e617cb3e8e472b89525638a88ed11e212643f2949523923a7c72e586990ee23c2959d52d256661a447a52b3a566498c45194cea56761a4a965263aa5a0a9c479836b24c6112c17192b2a4c723cc16b837f11e654b4052823b06d601cc93195752d163e948c55575aa5a5274aba80a525aa429c3ac888f110a23cc1b5807306fe08ec9318fa4a14f23d4a9698692ae94b56aba92d52a5a55d405290a71cca1ebca4e8087054e1d643b7876511e64aec1b5837f2566112c2288f1932ea45ac78386ab22ba5144076968b2f9e582c7bf8e57275d4b5696a88f4aaeb429c73287ad0f5e1eac9b388ed0d5e55d43b792bb11e221dcb435575aaea23b435787af293a23d4b99844b24aa639c77b92cd11e555d69b388ed0d5e55d473f8fab11e155d6a9690a71cca55d447a95790896067c1538ec52a5a429c732957511ea527476598bc9d8b3b1477b8ed111e60dac902982500e6474c974831b32fd55d647686af0f5a1ebc3d5876f0c863f9caba84930a6245c2853d0a733a223c2853c085214e0dfca9680a52e3623d411d916f2c16533c479836b05ae01cc9318fa525561dbc3b287710f5e65d495d97cf22d661b483b8f070d5641248ae93ab1d8e03b472b93aea5575c6c853918aa75f029411d836b00e6498c1bf93af088a0b5c95592b9010a5bf4bdf90a1066200bc841869327e53e9647980730476021447a991f1f4a52cc763950b2f9d533ea9692ab2c164ae411d80a511ea0a9c3ac918b299e18f4321864523c256ac47a9441265623c2a20c8f50eb2462c32286431fce510495d848122b623c2ad5c3c706de00ecad590a911ea38d470988f0a1533f9c7658ec3215250446fd8e032ce665b4a1051e1a3c254b2b05d52d11ea0a9c175960b0eb2462c81f8ee700e656c48f0952cab6341f4ad88e0f28be5b64ac7560bac160baca9692ab22de08ec042837f014a23d4479836b00e6498c89988f31b4e3b443b287710f5e392c95d907732a218ccb5691cb324544ce8c5991f1f4a52cc89991aaa07f1d64768952d0476029415386430c8a647c7f39441257640fc11d808506fe02941b592631f4a52cc76395fd050e65b4a8b503fa07e0dbc931503f8eb254b41bf903f0eb20baca968f8d050e1f0c82c92ff228e54d479b87832c8d40fe76394b323c20d1481f560b9da254b48b7808506fe029447a819f2c1623d43ac94ceac1723cc72b94cf0eca1dc43d587af32ea582c95d8f151c1e23c4975969710fa620a853d52d2e36429c47a568baa5a23d4853d0a7014a2294b4588a311e608ec1b582d72afe661cac3935ab17b112c95598bcae3754b4153844b2e36674447852d5aa5a112c153971aab8b1abc43b85d12b894d9e153952d255654b49b3811925aa669a9b3d52d06de54b49b391e11d6623d422598db0476051c95988ed2b7e36d478386ad25a265ac0ce8425072e4214b9f92bd25964a94974802f269e3b1c9b78f8d2ae60f1c0b891db10ae588a6dac8f131b63acc47a844b1b6a5cfcadf952d256623b428b823b028e1f947fc8eb31cb64d9c94588f5089654b4c6d92b311da1f9428b93ef2a5a40dc71b8e3326ce4a2c11d8147267e4c529f7d3ef1d66396c9b3928b0a2e23d422598db2a5a41942478495250647e4842900d10da10bcb6353efa7de618cce08e311d964214806886d085e5b1c72c97c69ff34b44cb584251ff20e5c84292e9005e4a0c9b790652ae64adc96d81f30392420c0b855bf878a56fa6daceb3033a23d2836c56d01914cfe08e9430a6cf23ccc5a8eb39d664d9ca96933f11e61d6483690a7299e5b646da811b2376637c840938711d936d69b38db52a5a4cfc479875920da429ca6796d9254a4784a9198db311e145c9398db52a5a636c99f88f30eb25b64c478f8d2b2223c2939cec724e623c4ac893872c4617ac2f1905d314a62a2939d2730476051cbe2506da67e23cc3ac8db526ce54b4a9198db2db24784451906d023a046cb11988f299e3b4c7c6959111e13b4e28b88f31146202c41483c70eb25b64759823b2ada4a947698181253a425c73a88f10bc621743df9973250e4ad2836c7592db254b4759823b20da07d44a7988f30a20762836d06d3376067ca8d54cf833e06748c5533fb1b654b4039836b267e533c20a95a2a99f54b4a6781811b6636bc4788ee332d63b74944989b212d533e478933f1b6a636c9b38eb3299e54b497e88ed047601cc771836b3392424c7178fa52a7e4b94c4c86430c8a384cb28952d06d63acc039823b21263e94a9f92ab023209f47615651aca24ab4abd99e8a55b65aca968eb30476051c0f0938703e64ab4bec5899a67e636ca96836b1d6601cc11d99c9212662644789913251e4bc43b787711d8e624c7c655a3866246ba944c18104760f0484192892b46466a76ec36b06f20cb408382cd1db967266da98db26ce54b497e88ed2a466722cbac6af24aa65d2ca8c1e1212604647d299511d86383ca9f533f9b6a636c9b38eb32a5a4bf4476996b267e548c7d797832b2223c2bc1cee32a5a0dac039969733920f1cbc183092ed95f16be290969f5f54b47c6959111e1) (ReplayFast.packedGroup 6 0x8ec9ae95a711de421c7dd8f07258d4d76ad3935caf33175cbcc88f0b3d714247914e2791e609fc71399eaa0e741cc7e94db99b726414791957920ee06742e891f13286608c4798fc9324d36e64788db91e4636dcb4196eb11e136de47984111b6e565421299d3288a0b6c70d4db791e601cc20882e306d64f72b75cf230ba25bac38a8db727b63bca6dbcf23084a36dc9d3949d05ea0bcc91c989b31595a0ead388f0ab2b3c8c38a87dd2b2a5a0ca4f88f324b6104403993dcb20b1744c828f2320ee23b40ce88f10e2a21b4bf68f6b25165eec42593db2c8221444268ef30fb21094042970d286a445c77a94212f12169c394881b1e3e207c7478eb8afdb23b412a88f110da1c542e88f232af2067411d97ed11e6626cbdd884b1f920f1c0a3803b212a3bcc0b48ec72022109482a81731bc16416791907711da0674c8288f10e2a3c8c0ce95a7071a55947918e5b11e21c5443b93a12af241dc2e888ed2b9e067421194352b4e3f4cb86823f222e0e9c1dc956d07c63c5447888770ba21c540ce959f0c9a3c7c946955e9e2b62d44798ef32022108c4768085063e3c54c7595cf033a560c89397e10f8e39cc3d990650eae5e6cb40556daada626cce15565aaca3e429d0c423033a1f749d087b10ec645fcc3d4e5b9e4623c472d95a69e4723c479197411f923c8c7b296af11da624429b95aead5f3c8c7b296af313650344368715311200ecae5991f0e2a3f2495996a2b23f23ccc8f80731d3657b4cbc823b00760a941dd93f32cee4742cbcd97931c1503611d811928196386039823b23a2449c9f998e12571647e4799481047600ecc8f9997054a0eecb3b91271d6d665e039823b0076665c96e8f7f04fa600406491d1013e36b2791c7151e463f24ad34f6b91e221b438a8f6b107d62b695c98ac9ed762d447959a9807608ec4798da700e60dd490299a89b5b052cc56591f80e6647c47a4da79b4e36b47b5570dae1a5262963d2c711d939ce7398f64aba302c4ae854e9845e53a2985d30b32214d769ae88ee9c1b01cc117836b29d238346ff9123274616f42eb926a9bff08bc039930b1bfe0daca748ea91c4638ac7168dd1082a633a985d30b33695206a4099b4a7b74f6cb99565da7b65972ba0d74111e95406a8088f4b16b4f6cc5a5753a7b65d4aa14c76511e94f369e688f49cb74f6c72d59ddae8223d2bcbd79711e9572eae588f49f234f6c7c852038ede23d2791cf2311e9472e3b888f4a3ff4f6c8ff52b38eb223d2b99c8f52e664acc47754358d5e50d48e553dba7b61c5447853dba7b6480c2eb99dca4074f6cbef823b24060474a1490b4a407480c47793db283e1c7ccef541fa7b6507c1e79203207223baa0fd41f11e6228c9ed97df2fe200ec8d782bd25ca202490188ef0eb2677c47788f311465f7c38e871b10723f9c3e3850920fa14ec8e25203ae664f6c90188f0a35f46bc38a88f0a35f46bc9ed941f11e65f7c1b787c90eb2477c47693db2fbe507c479875926c247b4cee51afa7b6507c47987592fbe0dbc3e491af1e5a23c28d7c50911dd507e9ed97df283e46bc47783750076649447851afa35e23c4733941ea35f23b4abc93db283e5f7c2848375033a08ec8d7841100e6646c6d99644b2375f7c1ba991b00e64244052946111e146beabc93db2fbe01cc208819d27d5507e9ed97df2af21044039941f04760b6c8d7951527ba57d401d91bb23a154569ed83752fbd46be9ed88ed09fa23c438a91af27b623b427e88f12e6654528d7cf232f2d46eeabc93db2fbe01cc0ce91baa3a3449c8e853dda7ba46ba9edcfc927b6614c4789579033a5a6c4778509237e43b47b2842533a6464c3b88759111e4aecc8188f322d6445c476841100e647d4783957d2aa663d408e8ecb308d464e9ed969b11de23c4284985321da3d9479691930c8a190c7f3965b092e14fc96c5193a7b65a6c477850930a643b47b288f122d6150479655af91da1abcb3e50ed91e221f4477876521da56bc8c996a91e5a3f9c44e882722d61f0488f569bad363d948398fd2ad375a6c47994c911da092c478948333165e8aa41c8f12e6646fca4194ff1fa605647e3569ba99223b4b4d8fd2a9933f4ca648dd7016a10949ed91fb1eca1f8446084fd034a5f8ccf296192d96159c783995331ea1e4c437881aa99347ecb998f650fc213f4a6488f331c23f4a8fdd1bf23f60e5c1cc908720e64f0c81899d12a6147ee8fd983f11e64ac46d58fd2a56341cc8df93c3256240c2c1fd1bf307d47ee8df983f014647ea839c0a920e555e6abc99b4a7b73f249ed948328de23bc8118da9045e23cc829930502be02b4af1546f91e20e348df819d28de53fc47953db91e20e348df819d28de23cc7e4902311de1d6438a93db11da65349765023a0461c544784da99b523f4a811d02311da6254ae78fd2a5634ac4a985895a906408c4769733034a46fc0ac989504a23d94bde87c71eb5408e3ac9023131e52ba811d733204608bc0d28ef32dce5ada811d0231ec952beb9994af11e147eeb9988f30eb223b4a9594af11e15b9ece881a52dce02a48fd59d1849623c4958821111e667440438da31fa54ac6b998205041e084478391bf25625c8cb9987590fc2145c92e95b4ae47092c47652b19eca092c47692b12e4621bc45185d10a2e1d64cde9431078e0474a2696a3228a)) (q (ReplayFast.packedGroup 5 0x3f5ca06930ca0db5a7c78192b31bda62d44778197045e460c78397a32396480cb3e906d1e06472c9019658a0db41b443798d29e075a7cc5a945f2f4623b478188f12cfa1f94a3c4f03ad3e62d4477819701623c0ab3ec71511e141b6b4f88ed256623cc6f68073045e0dd4a06803b261a41b427e967d11e162d628498b4ad3f5a7c47785091e455a7eb4f88ed2a025f7c9388f6528524f6c4799505231954067b2950111e15a7eb4f8f64a7b74f6c7c94f23a7b63c8ac5ad3db1e4554069ed9500a8534f6ca14518da7b64632901d3db2405472e9ed91caa5674f6c9595505aa0a4f6e9ed945f316a529c47953dba7b6517ea2f97df11e241ccad388eea8bf37b4a2f979711e1529e47894a733ba5f0ca538f6511e221b494595d1324e503447696d72b9e3e148b394a711e24a2c4368f652f865744c9388ed2dae573c0ce8085281a1c544de949d2a520284c85908523fe4f24c0c549d91e24a2c43694a71eca5f0cae8875b2dae10940ce949d2ea626f4a06992711da573c7c287151d86054c932986f21a20724a1a4ec3a10a47fc761981931d61424c855167a2ce14240a980a1234a36e2ceed9dd2fbe23c4839994311dd459e0ce908522ce47fab6bd6d70a3e3c8aae8c23b11e223bcbd181972ba241cc476938f27065a2495992111e0e39f2be1d7c311e1529ea5388f0a2cf1134477916711e1606647898b511e66064226916711dd6066c0c8f65316a23cc3ad87572efe11344778f41316a23cc3ad875728e623c27a0c23b11e221b438a8f41246a528c11d88f110da1c546dc8f41246a470c08e972f2629528e08e851f26296066bbf981911e15dfebbf98b511e55dfe47887152efe23c438a87570dda528abbfd77f089a23bc47898bf1eca3214abc98b518de113447788f1324e23b404284251e822d6c8238b6f24522a6c728924729ea2e5c94a99370e2a0e9c1dc886d1a160674219843f195630d411d989b1e4e41c45868c21246a3d34b19811b19f251f4c13977d1eea4cec81294fb248a50fcb2e94c3191a5d64a5094a51b625eac84d98faa8fb2dbca3e4ded9bda23cc9f588f12f320b5ca8099dcaf3323c49f597992fbe47acbef9481047623cc1ba80731b4e38bcbcc88f1261600ec9e293eb33d54f1647793c52f4e53a4703824d10ee400499c8e27282a5d446ff51ebb3d61c548f588ed279a23c438a887733ba12647e65339afbe4ce48ed924f1c1937fe6ff91da9b4f4fac0cb99eb11dd5d461e59750a6174fac479930b33d623ba9f5d48111e61044bef823b00e606749f588f12fbe52046d388f308225e640398375240a66a47bf82db27b94816a4097df240a) (ReplayFast.packedGroup 2 0x145f2d3e62d4bd188ed1e061f944784f03ad3e3c0c47992b32cfa62d4bd188ed11de065c117952b2ab2460c783953b2d3e5e8c47781971de655249c58facaa575a7cb3e98b511de54ac05887b09e075a7cc5a88ef2cfa3c0c9598ded20da3f5c7819203239659627ebc37510de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080000000000800020000000000000100080600000a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080000000000800020000000000000100080600000a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000000800020000000000000100080600000a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 77, 78, 87, 100, 157, 175, 219, 226, 229, 231, 235, 250] 0x40008a4080000000000800020000000000000100080600000a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
