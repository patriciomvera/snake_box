import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622bc568ab)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120810)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd7da8248)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45288d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c264)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108153) (leaf 0xd0d9a244)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224447889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf75e725a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f636c698cb)) (.fork (leaf 0x15224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x130830)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba13425845) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12c8a8)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb024a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4d62234)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12a824)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x106605262)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec4f89b)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b268)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba354668c5)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe45c124e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xff5f73ec)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4e01c)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf15db256)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe9dcc252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10416f) (leaf 0x1318b2)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be35c4f897)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1922a444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe6dc638a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3a473867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xced96242)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7506a)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf55e3258)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3345688d)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1121dd)) (.fork (leaf 0x15a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeddd4254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4346)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2b45588d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1328b4)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc758723e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x114a27)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12789e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1358ba)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646a899)) (.fork (leaf 0x14622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfedf63ea)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd8daa248)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 5 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb1d5c2b6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1298a2)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x154878))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1a224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a895)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1348b8)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcdd94242)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x101dfc260)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11d88a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12422)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xecdd2254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd55a3246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x107607262)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc658523e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x18628c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c678c7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x128820)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xffdf83ee)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbcd722e2)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12589a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133836)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x109147) (leaf 0x11a804)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10d1fb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x123816)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x105e04262)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239471865)) (.fork (leaf 0x16228448889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc4581300)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12e8ac)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14227c4e89b)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x122814)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12d82a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10de14426)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1181dd)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45688d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b264)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da39462865)) (.fork (leaf 0x1a625c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfcdf23e2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x104a07) (leaf 0x113e2026a)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235464859)) (.fork (leaf 0x12622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120890)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfedf625e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c416)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x107145) (leaf 0xb155b2b4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x112a23)) (.fork (leaf 0x17e27c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x129822)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22e454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e00260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12689c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ba3544e895)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x134838)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c668cb)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1308b0)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11d80a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4e899) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x106e06262)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ca38c62865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2844e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x11161b434)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe45c1380)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xffdf825e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbc5712e0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf1ddc256)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12581a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1962ac45883) (leaf 0x138840))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105603262)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10d1e3)) (.fork (leaf 0x1a224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c5b897)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x111195) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xcf597242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x79072)) (.fork (leaf 0x16629c51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf5de4258)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10de14266)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1141dd)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d5254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x108e0a264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758730c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf225c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17e2dc578a7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x102a03) (leaf 0x11361f26a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xff5f725e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11318d) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba56d236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf0dda256)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd95ab248)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d418)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb255d2b8)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe95cb252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd1d9c336)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c51863)) (.fork (leaf 0x14224446889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2dc4f897)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10fe18268)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be36c678cb)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xce595242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1025fd260)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x73066)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf4de2258)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613266)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x132834)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394568a5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x111e1c436)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1005f93f0)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xbd5732e4)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12c828)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xeb5cf252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04406)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfadee25c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba36c4e89b)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x110e1a432)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x103153) (leaf 0x122894)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12223c46889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x610a212422843084)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12d8aa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de33c5788f)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124898)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2c45688d) (leaf 0x15787e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b414)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94e12982a084b7096c150447d8eee284c3ba444f889e254a23dc8ef12cd01f603e84b312a10f061e0895a88f3090411e829a80e301c424b895288ef2554187831500b20d0414f4447848a111a23ac94d087a180c2e744718fbe08e43f2446f8e3a1f7a236c1d5135a073a235c7e714221f92234c779141e1df2233c7890f060a82232c3f5032e054c0e54235846a0a74433886312b625541e883be88c7143c4a4446185e6117e1f183bc88b720fc421896688af0f9c490895088971fbc2254455904e207c4b3445192221c5c46188a8889f109c3e5844b8fe60a82224c5131291111e121829a80db01b431c444580f6068221dc5fb13fa17d2181c2e706062554485842a886b036406d829e885f243c1e2442b8e0a22e4441442992a206ac4cd81a6884f254c3e382530f95109614c829705350e963ce83a488471e7440c44219b8e375a1abc3571889107e1ab8c42883b0d5c620441b86ae30fa20cc357187903be0778b5a882f03bc5ac441581de2d5a209c0ef16a910460778b5286370c6c5a6440f86362d2a206c31b1691102e18d8b4688130c6c5a24325864a2cba203c325165910161928b2a88070c945944401864a2c9a1f6c00b163d0fae1a38ac687d30d1c56243e5868e2b0a1eac34715810f2e1998aa486730ce454a43b986722a4a19dc33b150d0d2619d8a84865329dc1a4832914d10ed61a48a648767250c385422b928a08aa110c9410441048e4a28122821f2504087410d92820432039c94100e5087e10f870912a90ebe40a8a1710310eb611f836e874b2104409439d874a0e362c185f8870f17fc2b785cc86b30a9c24587a708fd0d5e61c800118750d36598857716650cf603580688053098c014826a866f25342e689d50b950cd654e8a9f065b12544a7432596460aa4592431b96822d0c2c8430796622664599430596ba2d7c0a1c1430b5a2532077cb4f05922d42064cb0f161a2b844c98ae28017002c5848af880170d34064834715920cfc55d833d15560ce454d80ef060e0c6c192832d060a002c6ea8dd31455002e0058a38860b0c14523432d866a2942192c32d14bd0c6e1928a6e860f0c1c53f40ef866e2a32064c347067e0ccc19c833b15ba2b7c5658acd158e2adc55c8aad154e2a5454380c906520c6c5338a6914c6295c0778a54819329dc53880c912950d361a3833f06662bcc57a8ae115c60d2c56c8ac715722a9454e8983153d0d2e5718ae11596263456643498692294c1528a5486930c6c52b4347957a0ab455f433f86660cf45544333867e0d1c1998329063629e453d8a7314ce29a45318a5701da29521a3c33b15110cfe19c8a96867b0cf419d833715150cf619c8a9886772a040018a8286732a3c1538a90866f0c1c1998a7c860f0c941838a6c864b0cb41928a5c865b0cd41968a4e866b0cd419b8dd31ba228a219bc00b146d0cd61828a4486670c1c1948a6a860f0c941838a5a864b0cb41928a4c865b0cb41998dd11b9e289a199c00b14690cb61828a4286530c1c18d8a58860f0c941838a4a864b0c941948dcf1b9a2892194c00b14650c961828a4086370c1c524831b064a372c6e48a20864b002c517431b860a28f2183c307063637346e58a228637002c5184307947e0c164a28a3a8017250451640098012274c00542f98012274400542dd8012273c00542db8012273400542d98012270c0054007801226c40054005800a25dc00342c9800a25d400342ad800a25cc0034003800a25c40034001800225bc00142a9800225b400142a7800225ac00142a5800225a400142a1928e250c4b1429f928a25044b0429d9286251c4af429b928225144ae425f91f6002a12ec8570015096e39a800684b31ccc00342578e62001a12ac72f000d094e3968006849f1cac00342398e4e001a11bc725000d08d6378800284671bbc00142318dd2002a117c5a3000d08962d08006841b167c00342098b3a001a103c59b000d08162cc80068407165c00342018b2a001a0fac593000d07b62af800283bf156400141d98aaa000a0e0c4c5000d06f62618006836f130400341a3897e001a0bac4bd000d05be25d800682db12e4003416b896a001a0afc47d0005057623d800282b311e4001415788ea000a098c471000d04be2378006825b11b4003412b88d6001a094c469000d049e233800682431194003411b88c6001a08bc461000d041e22f800681ff10a400140fd884e000a07dc425000503d6211800281e7108400140f1883e000a077c41d000503b620d800281d7001c20c800481af001c20b8004818f001c20a8004818b001c20980048163001c2088004812f001c2078004811f000c2048000811b000c20380008117000c20280008113000c2018000810f1004004408587da0022041c3eb001102061d7800880ff0eb4004406784720012032c2370009018e11a800480c3081c000405f840a000202ec2030001016e097800480b304b4002405582560012029c1270009014607e8000809f023c00240418116001201cc085000900b603080008053014c002402780a20012012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x194e32e89508c9b19644a845cf8b9e2532158c2b112a5192e00086f28c8f220c4aa43ff800a1cda17cc2f907fd02ee05d89488a17142c4a445098a122522263c2ad098d18de3e689528c6b1f244a9420b8002082a318c7cb12a511ce0018472861f0c3c4aa462f85520402157c2af12a50ace1598952856b0ad44a942b98572254a15bc2b712a5169616485a48c5b0a9c03440b7816e252205cc0b9129102f605e89488c330a94015423b800a08ea18ac31512a90c4e189895486230c444aa416382c6253202bc00300ad05960b2894c82cf059c4a6436d86da25621b3c36712b10dae1b5895886d30da44ac4561855215820d2c1a512a1069e0d38950835306a44a8436f86de256230bc88512a917f644389548b97172c4a645c58b8a25322e6c5cd1299171e2e3894c8bf722244aa45f185f224da2f5c639129d101643f8954819b03344a540cb8196252a1dfc3bf12b50f96153847e867710141f28b1701922c644a58af915fa2b9c19d8acb01462b321f2c3e515f1177e67684fd19dd05860b0894c8b9320a426d83ae8b87091c124829a8b7f2524355849308c516ee4098a15103115ae4ac836d06d624a42b545b99722181c5c942eb85d60a6a068c0d112950e362ff838c8ac7158c53a43e587ca2c021e9c3d31b3516b61e98d98866b0cd4550454f8a9e2ac22d1c94f092216864a786690c79167e654828d195516765f1866d17c9166e4a786670ade19022cccced0fea33ba2cbc60f03120a842cac005053d164e60f81fb1839163e5f88bf317c62f945eb89af179d15fe654878b195515ee32b8950816b252405b8989016915ae3a388128acf09ac4bd826689e3256417b849787360d961b689bb06c9117e3f887ed12cd10b622f895a817f124c24b8949017e25ec05d43ed92aa086c1e8830e87d30e8c09c837083f707ec4a543cb83ba07321a5c1dd039a0d1e0cc819705350cfe2c685f0857f0afc3fa8952866725541738379061d0c96152842c8637253c32089f90c790c1e2b6863881df25442c286670cb5030e3d387a50539029640b8a1b1025002e183856701de0c6c19c8b3f064a0fa41e5800b06660cfc1a38b1f16420d2c0618acd15962c3c5868a9d153e0294278894881872a9455c83ed15962c3455680c312950fb65638ab5158a2b6c5778af916090f2e1e58ad507da032457543e987da03241f48aef160e002c5904567860a2da2183cb7d16f6159c5b5830716d9159e19c8b3b081e105c203c30516cd0ce6203856707ca2c1c19c83e915e1159e58e83e516022be21f2c33915da2bac1a5833b86522b4219cc32907962b5a194c3e50ace15ac19c833b0ac60ca22b5c3351545159e2a78ab28ac729c422e8a72800f30ac0038c2c8abf31940028c668abb31cc3a38c748ab734744238d1a871f0e3c2ad89551aea238c6bb438f929a35d41c78d768ab735d41be8d7687a7256c6cb83d31b290fae6db82f91b7100266df80091b810fa61e58adb07d6153c19f8ab687970fa42ad83350795156e2a78ab4866b2a744a78a9f066a01c44a4455998ae1c8462c45578342254223bc95505be11da2aac5750c7115464a8858d0da6197a2a7caad00fa2aba2a5cb0d161e154c2a682a08a93328c65a8cb7195232ac64e89bf1929151e219850a8a8b0a84156829e8a8710e42e745418b0617da29fc6690cce119a29ec63f129d14ee2c8807d0ca60682100c5f5040204c4150453992aa221450588868a6f1f144a945358c6e253a100c5f1040217d2299c295051e0a7a298cbe317ca1a144a7412392a2069c0d08053024506ae0d58950875b25641cc83ac87a70f4c296895487870f0c4ad452f8b922532296c90d129d0196135802912aa0c54187806500b20a7a295c37506fe2592294c71f0fd114462888948868704740d0434186820d0c14f40998132026c14d452786020bfc14d452592a61f2c50587cc8a471f1c4a945219102255212dc7e904b61f7a28fc54f0aa2259a28ec8bb116e22d445c82a10a92152c4b3451b9aba22f46af45199006201c1504517903627cc40e437d86fa2562125c24b06d5144e4ac836d137a0d9a1d9c953084e1f1c10f83b28a1f07dc09a846c81ab035415080050869141e30c861712cd140639f829c89ff19c4337896689fb1ff43fd82a089f72e5c5d640d381a6252a27cc95905e60e6427044f78f9e254a23ec71f11e211f2259c2e1096513ae3f489eb0fcd13a64558a0f115d07660ef81d889cf252c0fb80d489cb15ac2b044e392b20d944e28368873b0e8c1ce44e186ca256216dcd8505b6361a26fc9a9039913464a581f101a9096e0b7825a899f0b9c1e344cd8e76206a265cd5d1abe231c46482a08993252c0fe80d4898b03544a544c385421c043e744c185c22552067c94b130a033a03ec07d129512fe6638cd8897b349c16c8d28896b368425a44bb93820f1225cc66112a112de17383be85bb0b746d544b585ba36a2255c4ab12a512ce1e883c6833725440cd894f0cce1982104c94d044a08242e244b18ae20a82257c6250ac1127e48e849e89570ad44db82b684a7068c12944a98b521b2c30085f8894b18043028966868b35741a28d5e89471dfc4ef877c85bb369416e8da6893f163432b449d90821f9a24dc18f039507660ec85c6836f06dc10382a0893317c450085f2892b25342e38a010b89)) (q (ReplayFast.packedGroup 6 0xb742d68407096a105a3e3c5750b89066e0c789510ec227ac0cd47c58cd20a823dec669098d1ec60f8894a8f4f169c2d5829c8f472f045eb42eb85d625623cbc48b07c91e564ac839b0e711e4e2ba84048f0f12443e847858ade17aa3b6c669094e194a3b5c44b05421c4c3f44763839626740e8443188620c923b0c9510b02199c32c44c392a6113c225849109851d6e4ac81410eaf25641bd85128337063c0cd89508eab254c383890b0a451cd639a89588e932524419843f0e7b252424986b90a151ce64ac814d09c11cde245863a8e6b05341d184e08e67076c0f581d0833716040cd425985420964127840487b3243c1ec89528e6317ac0ba853c8e5f25541c1894d0aea238c2fe472d91e60da210ec21f043a254a37fc8f307461dd22a1c6ff0a851cae1c1803b04c51ca62c286588e4f05ec14a40f98d5216a435240f781f203dc4b245b58b6a16cc14e47258b6e0d9a09ec13d05351c8e4a4851d0dda10e428642018eea1de411b82008e2316c42d7829c89cb16bc272470d8542119c38a877e8e1715cc15042558bfa095429047098ae618ea380c86110c60a72379c6fb0c951bc64a984910c7a070431846ef8df2150a375c8610dd51bb645c88bb05410cb619689488dd71bf42a142eb86ce26841b742e985d20baa374c20f041512ce259895a8dcf06540c9829a8dcb00cc36f46e3823218ba370c17b02fe0a7a36fc21b0716098a296c1ef03ba04d40eb43d98a5a0f644aa46dd8062053c30c46db90560b344a946d786f2256416f83ac8dab0de411f836a8d8f01bc05d441b9a6e344c20d467999e23402338cccf19c519be6678cde8cc332b4660465f990a32622aecc85193d106620c855c8cbb2fa45fe459797d2300a2c9c40117a5158e5de8bd28abf2ef45ec43fd87fa2eb2182c305171115665b88b888a8b0c145c144af96e22e0a205c3b90b2632ba1dcc0070abe326a003c4af0772102c0038c4e895f156464343b988420ee43388c14884310443378bfe882310243308bea8813100432f8bd48803100432e8bbe88030ff42b18bae87fb0f4c2088b9887a70c142048b84867b0a9c009842506790c161e9830516e500ae007800d054a012423c802a852b0a543c8879b051e15121fdc60d030e165a1f5c5b310c60aa42c4856d095d0eae497870c85af24bc363422d85ae08b2111c3ab04450ea61fe83a8836b0fec0da4329865219e21a4c32915fa0d242108b1487a70ca420083eb15fd0b6e16d83d28ab7156c1e946d19ab635a2366cd5b1acd1b0e6ac8d668d7f34f46a646bb9a7a352a35bcd0b083d1ad66748cfc8d6733ac67d46b199d233ea353ccc719b51a8e6648cd88d33329465c4697994e32e234acca719751a3e20a8c9086af30241ab468b98160d5a343cbe117e91a165ef8bf48d032f845fb467d976a2f22005c00b174919ee0058ba28cf32bf420043298cf20ca45694679959e2ba2004cdaf0011105e6d68008881f36bc6d944079b5a36ca19cc33917190ed619c8b8a80170ce40058b8e86770ed45ba43398cf2101c20b840f06760ce459e4679876a2de233ac3b516ed00266d8800885bb368c16e43d39b220f4a2d6cd8f0b590b6e6b982da8ab735c416d454f9ada153a20fcd19083d107668b841c897b345425e855b1a4112f625e8d2c8b27325c2afc5591905105662a84148827314c209440d98a210322aecc4d08151566003855d0abe312c2ac8c5a8abf157c634455d8aba31da1abcc1b06ad100e60c840287ab305c1ea441998260ee2003c6710832001c60885931841001e0038c2e8ce32fec337cbe70cc32f4432fcbbb0cbb2eac2b1cb9508232e04204c30516dd10065898348860b1084182841108122cd45888400860b0c145b0442195f60fae5678ae4866b298c19a438f94c20cd2004c38f00120fac6de4009801237121c7c421071e0fac6dd438f8012370a16dc2db1b060e3c6bd42db85b6362a2a7c54f1b020e3c6bc454f85b6362220fc41f0ab6349220fc4bd1a61107620e855b1a45107625e8d2e8837106c2ad8d1e883712f46954415882a106c2ac8c628837157c63844158aba31fa209c413082a156463044158abe31ba209c55d18f9103620684130ab2317a209c55f18d910362ae8c7a8817102c206855918b910362af8c6a8817157463c435786ae102c2c98c288817001c61b4403883e100c2c98c268807001c61a43d5883a0f542c98c2487ab001c61943b988360ee42c98c228773001c61843b5876a105419d8b3908190ed61828b6486930d24209840b08062cda1a4c30516c50cd61ea854f066a0ee41a483b50ac515e62bc894e8883110401e894885db0bb443289548cb735f44798d7e8c83344468786411a1e0b3468846419056254a06ac94b00fa129c06a43e787ce14a2080c2a902920464080454380021d0c38d86f2890b05041e5447f854e121423f45418bfe1502172c2a905ca0414080451f929a180c2a14069854e024403d8068899f256c1e884ce89cb0aa4272451d916a22dc28f851c8337063c0cd4387870e25320d0c95106560cbc0d0446188c2256a1b2c36512b10d66276862706b114364a4850d13c6112231fc94f0c82279431f41d983b22532067c0cf01a50f161e2895a877b0ef44ad43c7878e256a32cc65f12a1195e32d89508c7b18f44a7463b8c76253a32ac641129d) (q (ReplayFast.packedGroup 6 0xa4c4b2497d87a623ec27d818316fd221e443859912a503464a580d112fe13124bdc7430e8a225a47cccf3097b23e468184bc8a23252423189d50a21211e3018846912f18ac314829c844b0894150488799da0b1467740e3961e2c34071894a8da3255469f8d431aae1b442ad82dd110e12d42d688970a9d25de3d788410b750a4e6548293195525d66558291195119e665489bf19550e3e33c838e92e71ebc40945018e8214023ebc8410fad1536070854d129125c632989fb0cad0f661ec894e92df1354243862112b9233e467894892db281429a496b80c60a7a4b4c951179a16745eb8bec9127253421f88928f9b23dc3e64963903a27bc409486f90de254a2cdc94f0d72166a4b0c5ff0b0217e224fc49f12a1257e3d587ad053925763d684ad07c908f614b8227841e08f4113495782aa003412280311281251e018826290930ddc424458f97e6163c5e68bd6928b074c4c581ca9287028430c49418536026430c493f88b216ac49ec433064924ee5f188e517c924e64a681dd02c515de13389b304c9042e08585771299236e048809305350b1e16389648d5b23dc6a345f18d5a236c2f84937891e0a8249ac3a30da924ce27784ed05390ace4a98219056503360658989019924c642087de925f1224491c6fd05390ace4a982b913020aca48cc91912a92486355894e865b1aac249850a80e301c41964915929a0e0c48a49198c8e27dc2fd491580760582487c95504360192486c71d0c9506a6420847c834b25440d4898503492416165872a8de71cfc3794901929200dc16580bc8a53210429446238b521732085c10b0af225520c8cc95196232cc2bf8c810cbd0626311819112a1061e5c88b93030e062414f48ff82c201540b1483f8e7620bc40b47c981ba037c4b247bd80ce0a7a35bc94d06f225542ba88e30b8d19d6471823f06d112de4ad83d1096d19ce13089bb04d1196e16482a08a8b1ef415044f792a613dc31a43fd87fa196c33943fd92aa196c6ab86d1112e1f221a6c34d16fe252441f8ae30a8a13ec43f83fc8c83196c3e4441b8c821ada1c7c38f0c82106a25ec641097910661a68674866b200420c4007869a200419a8007193d1036400840c88230d3419a84111805104e40084128d1f200434743b5869a0ed219dc34d06750c1619a834d06090ce61a6833887730d3440083350771164e1a683350b2510261a683350811102e19a834d1002102c6604421869a0cd421048fd866a0d342088bfc91f70d3419a83fc87a70d3419a83d281930d3419a80c888030d3419a840117b119f6005867c8ab7196c2ad42db8cb60b6a2a7c65b0a9d1afe1c786be8d770e3c35d441d8c82107220fc6411a1a107a47cc38f1a7123de1c78d3a89af134c26b829c91eb047431748ef828e052c14d48eb82a6055414d48e986d6268c1b748e78b1e2edc5e048c3929a147c21c860311852396341867f054123864a7861d11b319a418d48d585421bb438a88ac91a725340ee814102c1234647984e0919f02f44bc80ba919b18d45048630919725342e788c393ee14ba45ecca9052a32aa45bc9590746053c270486f905221ba038c071129d22d625387e2912f358c28d4895929a10cc449c6b90b8d22460f8809503a1223619a834d07a616e427d488b87060504144c367138e0da2143c28705122592442c959070604e41b5467b8c9a28142bd46238c46253a005c34d0cf6222c5bf8889110a002a445c3b5001522260c18b6a871f256469982ed1a690d36598838f16622ccc444834d129d2226085894c871f25542bc8b32866b222419a8441071d22264a6838f007e0cd2443cdb50011221619d8338904702540fb882291070504440c39906e121fe2dc8b6c90fb078c42185ea90f72c3c0708b0c846f095c11b87e08edb1db44a84879809200ba43ac257046e1fa2017c02f0c31087e4a9821f10df124c29144f793c613da436c257049e18d2433c86513c21c264a786670e1121964a786670ae614f242fc8e106f921764a688df0aea12521bec37d12a9216e1098226906b04fc4a642078bd6081c31e4785929e1ae43c24227844e082a166c2cd106a254a42cc0330c31215e097812b0a1121560ee8141039d214e4ac8141109f0dec1b3484d83ee252a425c94d0bfe15bc1c389d90b9d21261b98964908f17fc15048458fbe1fdc3f4816f054119ce6ab86d10f92358c6b283451a9e354a1a4cbe30ce62f92194c94f0c7627d431e40c9865203241a4484383ba20344a7483f871e00f419a483d9912327230acb910c2a2e4a0c1cb9103062e4a41dc45305411f963f2895082370cfc2c6811a90732ee45e0483792a216042fc820d097114664a885810cb208342fc418d99da1464677416b82de05ac3184175838205d4318418b8316063414d47798ef228343bd482383ba04d40e74811972218345c947e5894e1f940e08652901f1fa40b787de900f10d405c411b823617e2332c665100d1ca64a886670e5120362ba894c901301c424980b6900f19ac4b3480599aa200e6728cf69003311c10e8c488fff0a9c14d47fd83ee05340e547fb87320dba114c22904151fde38987e904ae1dfa3fac7d508961f923eec1f109351f6e23382a10faf1c4c3bf47d593d6129c3b547d38b8e04a42e647cf93ea14ba3e6cd470f9735546b142bf857e0a7a3e4c55b0a9e) (ReplayFast.packedGroup 6 0xf1a4d5c95b078e26ac1df4a4d84ee033a51ec42714990b361668a3c8fb31f642444a5d8b0608bc5054a5b8b0622ec50547c58cce1f1252cc0330055295e01f8263859a098a4e8c1050c5d18f631e863f07b227420dbc6ab1052136c0db440b840608bc45643b99496293c05183b90cc2294c20545978b2e0f520b0c94d00762534082838b02c129561c5826094a719e464a4a519b3a247c6cf4a4f997a1ebc65f49d797ba163a336c46313ae1122319c66d036225420dbc6330b7e142c09381b6949b17ac0db863c8dc70414371463192a61e74414863094972e9c0c48ba8949325641c182ea91cf25445e78bdb11cd291e3568d54948b1d0c3a2829c946b035c06286ed118e25541bc8a34928f0b2c4a34a4392aa22e42fd426d859609b2199c95504360cca09ec145027928fe41487d08cbb197419a444192aa086c51f403f888200fc4a64a4183e2106c3b14a3f87a20c5251ec03f0a1528ee10d826a84db00dc136493f89b21d1449f4a3985d223ac1b34a3791e21c543a284590ef528d61e8821b05ce0c52519c0a30b7225340c380e312f928c65f181af17c928be4a4806f0596233a516c1f10282077404a83f503ad0f4e051894b15f221ec1e947e38fc628743f04a2b870a0da2514c29d12be192a50aca1501472b2c56680a3129526d65e18bd71369289e4cc8ca08a6f254c41984930a6d28961e882e7096e26ac1e34a238d3a2fe2510c6250c4e0a7250dc95907ea283a50ac0c915f11d6e4ac82e707ea1d6a509c189132528464ac837905ce23a2507c141125f0e0c1b444f792a613dc4978524941b0a542514a0b915a28444574a09995214cc6554549996a15246548cab13c632243c8893b140b0f545f68c008cb732a432d8caa93fb255417083ec8d7f20a44fe45a18b421afa501c105061d280622e80490ef501061588041057127f624987d087ab20041ea433590020cd2201c80108051a2e400868a86af20041ab43b990020ee2205c801081527de4aa83d105c20c52403c94911fe201a4fac37912b10f3e1e782f893e30dec1b549ef88d2114c38647cd8746138a351cc891946152434a8cc50d4633543588ce5026e33dc36189890f9a19024f6c94d0076234a41ccbf10b1e167441c42ed85da25624bfc45312fd115e22b83e3115127a6472894e91ef247425688f693cf0e141bc8538906f25641c1814106cd14664a8883713d614624c2c7451309225e4a886d3112e0a742c384b88c372e4430d8b9293cb1c4c3f784ea93c732a43cd8caa936b2fbc5db85628e4b25642d489b50e4927861c28379080908963e982250b99277e3a284590ee927764538a1f1151276e412873b0a2d2766229879b0eed0c7e6a7831e93ab25643fd899f09f1274e2e789d90b992746187810b8216253a4e7c8d70b95273641284cc8beb114c30185f4938b1b6c412872a926f24dc4a949c38c02181422d49c192a207c40d380530aad26fe2258681094e11aa4dec95506660de402cc059062924de49b844e8d0f254c3f78686936f25641c181410a2526d61c1894c899b210426649b380f2034223fc4a108fd26c62b786670bfe1692163c2d1058d1ec63d887629003303c0f48c0c8673200419c89a7170d0ce619c8b9e934f2e445c989a716fd26be4aa85750e0e26a6202899d943e14823a0c8bb12a61bb4247844e88631d0421847fb85e61fea43cc14510f1263e4a482cb007602d20c0c8db05f505f60c0817d12c9122624483e491ef1f7c50c87e085df0d1c177862e83072db42ac894d17362e740c18b7f095d137e26f81ce8e4f168c35fc20705411aee4a685ff0ae21732343c70509ed1a0622582a10e2e1fa20dec1bd0a11074e0e6898f03a515e6343868117c62f945ed8bcf135e2f322b9c18f11210d062ba894d0af215cc3938164804f2554189816702c2009c1a0441f883e1afa206c41f0d750f561ea840c876b0ed45cf480186722e8235fc8f70d7d105647b8d488827104c40084151925266e2098c8e9333104c646441d9a121072360c0a312951af6051894a83d31af44a786c103d2252235ec94d0d7a253a4c1c0a3129509664a78955129a15d447187310b9a14f4098820d04b124d605889829117252406d88db0179066e0c4819a8de31bc44a74843926a256235bc3830d6d078e0ee81e31086173243cc09310f1219e445895890b707740f188430b8d20d6433894e85c70b8c42d472f8d561b0435c8835039d150e43085428ddf0de439746dd8f4a1bba36ac6d512b110ae12286dc867b10ac4aa42fb801a0cf2017c047005d08f617d823c8cb71e44299879b0cb52336466895291d323a44ac46eb8f4a1baa36bc6d712b1088610e822080e701c4039455988321562363c6c712912576310895c885310a44a8499583f607c433dc67b12a1217e4a6843f092a237c42f895505d2144a4c9c95b07ea0efa4c8c527041513762b485ea813b206c28b81cf09ba02744a4498d92b2111c4c5c37906cd2626683841c9307260c4aa414b8296012e0258618930f02540518423129108063698200930b116410049838dda15cc32349818ada1582455c8b90e2e22aa4bfc6030bed10a60f8842885df0bbc178829a92db253c4b685ea92eb253c35e857512da21f24aec48b12b9108e41484228837027c050829a826f106c35d402f812604dc017429392ea)))) (q (q (ReplayFast.packedGroup 6 0x25442c68956955729344a68747106d259e2c188a889a71d0c2698a44900b2a4c672476193321ac46508137196a20141aa460b897227ac3b046098c12182c4b349c993920efa539c94f0c4a1aac5394aa583ba04d45524aa9819212ba549ccb51459298e66e866e94b301ec31640f7961e03dc58649e3952229944f1865f12761972526c3f512b109d613a8a4c8d4f0fac35349db9082276a4abc91d0e3e2772390c72113b91a9e37589328d17339c67b44d392662572244c0c7012e24da1dcc4d309110bbe5498b90802f2edc1dc4013802e004c1774181802600540c040118022003c4ab44138d16104a1abc35708251a3e345868e881f0d5c34742dd85ba103a203c2dd080d110e22186a69473110c66b4a2d888633521dac3b514c50ce619c8a628807301c2014833973a20ca1e4c3cd0791289655489548c4318844a446f1884e1bc2127c24f12a5283e51c895893032aec4ad41b7836e2522325c8610c951f5e3eb894c89d31af42744935831e28b2434ca2512b51fee50789588eab1fec4ac46e3818e24d2362c1e90d8918a6176886885e30bc437144e590c62602015c09300550d463aa8952848318a4431858b09c90436085810c84571c84115410f8216043a09fc13f14b105fe09f8240806b00d406d817f0086015a19acaab06690d3e1a7835108691b264a8861d12a2247427589bf08be1b243944abf88b20cfa315c9510c5612b4369849e951b2f3c47389b5180a30042018a8c918323046af40e99a9e1bb40744307860e253a55ec44b07cd23f647e8334859b0b344a4435386a6357233dc951123a1b4c33d479789421e5a525ca4b0c6d0b361668266932f2fb42cb4979932e26d237accdd19c118de22586ed12f20a82208c6f50c6d0f5620883d4865b0cb44a44abb87a210944d54ab98dda22c255bc001156b135426c829c81f703ec14e4ab3894e1faa3c4c78908a61e021aacd4f12aa34fc28d83549553256c1e889ab15520c3a558c4fb0abd2abe42089de955b07c40c7876295572edc47e4aa9820a10924bcc7170e0a0ffa33dc58d0cf5201622188051311059e0b3897902c9060e0c1883294cb32cc5324161929a077409d8160932f2a8c5f640e5961e0394586431192aa0c544cb831094b3028452c4aa787b20f442914aa583ee075a074c4cb1a820d52073cb0d01ce03a2551c59d179d2a86485895481372514236809b068d2a7e04f80a1083604141774a438a1e074c0cb841a835f2f8c5f281af14851b8e09986e28e171c2c29c4a9d83fa032a54ac0eb018a035c46a41b197c62f9449d81b1035e16524c0c61f130122365708b6d152a13ec002888c8cf332a465589e3149518864a7862109aa16862d0846388c6142a1e5c09907950646532867903212a6e164829e953330142014a979b1a1a8a3e8c7050fa10c765cd8832862f0c7418b4a9595c225245b6894d09f6028c408854a95270fec5c94a9199622992547c03b127109fe13c827f0acd09de25784fa8483090413b4a8d93320f54351435386a6357a545c4fb17852a2627d85628cc3197c32d8660950f322c64e4a8599622994668497d8dda22b2306cb911726061c156860c8f9730041ea464189f62f0c5eb40e981d22592210c42106690d5636186ad0f9619021a9c35306aa0a7a3ebc5ff0ae2172a3c8c7910fad0f264a683c912fa05f40f281629303162c4c04a83808e024c21546e383261b8a2c2c585119222a2018c56f0c7d00ae018802a819b252c06780cd010e1f22218c44d08612a0632f866094ff187c310829c919b1fcc4664a7d819a252a2aac94f12161552463cbe30c662f923c2c717118d142609685088de3253c35c87850de20a8253dc5870ac1231e46388a894f325342ff856f0b9d22d63f988b4891318ac2444a77929e242c53ac57512d91c9e4a68603087214ba274c4db0fba252a131c9ff09d1049e4a7849304c6142c093872688c7049c2314a7389260c1e48583068a8b27943ea844b0a8929c60f4863c94df04bc08b8776891312b424445258896123c2924a6d88b20c923aac4930ea9290e319829e89d3031406b84e88e2b25543828a428c971bf438d864a8c1f1a1c49b460d8c1a183c15044e98dda22c427487150b0a0a82535c6fd144119b615682a084c7143401f866d04c6118a462c1170a11230646088c512cd27be23389ee94d30f6421783190629299e307816294a31bf44374a4f918e0a82525c79105411e3e3ce8841103509de019861904ee099a2d6c6690cce19943c782a0814f029c39544b58b5a12d2519c95b07920f741e2497d87920f344b2488d949628ca351ca4f14a21a8a051ca4b014625f2368ca510da10ff652883fc869b028c525834c9003292c051888c8c8329443204661949e1982003ca4b0146200400344118146292c20846a7949e1a9a25fca4f097d0c1605183048b27028c52585928813028c52584088843028c525842091fb028c52588fc91f7028c52588fa8193028c06444fb949613ea200ca4b0146100233eca4b0cf9002e525800b176a2f2a16eca5105b912d652884b494cb293c6614a6394962eca419ca4b1761110e5278cc4859b110c166826a888720cc221850a8eab20cc3aa4a5789261aac52b81270a15295e35585bf14ae1432530c8570eed18f618d863c849f215c22582a1049e18da52fc3150632) (q (ReplayFast.packedGroup 6 0x210439d80b3129a276c0a0882500662554173837b129e23cc52689510aca25444a6882500662554173837b129e293424887f30cd2129c2638341129a00cc4aa82e706f60ab44ed80b3028229340ee8027021604144a681dd129e25443348491094e1fcc26388410e7620941b38061099a207404e83cb09ea07ec0c486530c76195448d8909046224ac36282d712590d064a4896f099a13cc26c863d0312187c53483408acb09d433385650d921b722b2c949092625bc4a5836700c2133435e84d90aca253c249818903360d1c397863c8acb29a40e9856503d20a7429a86f902162a9c18744ef9ad60d9c2898747192a13342bf88410e3e252c57c86bd0f12128c06487dd0f0612bc5e6893b10662f6c5e08bf11532104c34c84ee8d9302544a54341853a1be41a040b3929a276c0a08bf9104a2db419d8b7f170e0ce4005803312aa0b9c1bd8bb7178a15e44798a4d0de60504412873b108202cc20b894909d2206a059c8410e762554173837b129e1b24412895110361af405986dd1292124c4b784d90aca0a7437c8aa714bd02ce4aa82e7129e1b241cc88f301660f4452f46f39ad60d9c2898747192a15fc420894b15f20324257883317822f742c78a9908261a642778aad0d7a206a277c7470e3e1e244aa82e7129e128c3c1893b0afe32542cc8bf9176e35044a88bcd12d224742c687cb1152266c6508cb5088613bc06388110b0a13ec188856307a219746658c8b145a32743598a9119a2339c67b840d19fe2624074cd8d01d113be3c484ef04e915964a786670c3e159431d46dd890a21540fd819a8c17214c1aec19906b90d7e4a886d30c3a0d7a059c60b08ce02ca364c3d914bd039e0738b0e8d4f165c55183d48c97100c209462193d20692305c491119902ce3bc88250165168e3768701116515b6679841c89df112c55943cf812a2a921a4c3490a950d6e2338a37054102164cd8ca080670d6c4ac8085006629344a689db079d12e60ca8068882f24d44a543cf8282077426f86bd1399079e0f383ce86bf25442c086670c150d6e4a8835b11e6026a1adc959129a050401989db006625641cc808511e629344a5894d03ba253c485870703a6025442a81fb06b50d760cb844686b71cec4128841033609d41a0c7f30f0d09d623387db08a61de2126c3eb053907964f584b88167114c26140ad8e021bcc14e40878dda1c044574085810a276c019408592b200cc5268085129a2524412894f048a090c1a380ad099902164a68959129200cc41288f3149a20dc43382ed05fe1b744a7890b092602cc266407f8836252a019c95911e62934043803300fe253c13a835b06be0d741ca83a1010a253401d838304c220ac420851682ff0d1c0ee81d6810b08fc4a688410e3e145c3ba877f104e20a40908085055205fc1d2894b124e1e6438f89350d91021611f88410e3e1dfc148828f129a0e0c01d83410eea04843c8824d0486111c4a5894d11b6201c0f481e503ce259420b895103fa01ec0ca83dd034e02141e244178c3a1f1431f42cd8e3e21041f582cc880f157c4bc42638b6a098c14e435d810e00cc4a6895900fe09d411f894f0076210428b86db07060984414894b06ba0aa41af88f31216101c4a6803b0552210435e89330e321dfc14781dd100d101e277861d082e1c6404a8406882f276427587b5082d13be49a895089a7114c3cd8778882f1c242254407908218744ae86d30b6a0a7422c89850ef2168c14781e9100d0d7611f884111e6111c153864b07d61c7c166c9df053909d64a6895900fe00cc04389c51082145a131c4590da60cfa0bfc4ef09da24cc38081718dfa2432093c61d0f8a190a078c4530ee901fe4a4803309b620a4043878e806725644a68a4d006601fc0ba4033929e2524249890b129a25640a08087070623cc526882902fe0bb417f89c706020d6c32580b301e206240c7834712a200cc0b8883504ce049c0f488ff052a252c4a1871f140103c632589491052124c48588f301e2252a0bfc94d106e2524414894d048609141a380ad0f1d01fe4a6814105fe271c180835b05ce01fa0bac141106e0914121834b012a252a078c141083629040e987fd0ec625440f481fb02e2142c4b686210ada0a740788abe816725340a083830d7a136427484d51296254414e81710ada187c2c5896d0c7607a43e281cd039e143c229834703f617cc0198a66815b124c48581410d7a136427484d5039a25440f4896d0ada0a7437540a7880e105a04dc58d12ad021e04389591556253c3a3894d0706026c4a4856704fe271c17688f30e3e1d143a18a21142e1a9c4ec817e8137026c04389591556271c1ae82ed129e242c3a3894d070623cc24986ab09b620a4166803b0e5624142b380a7015a02cc437891511fe1bf408582750e8a285c510864302ea098a166c829010e136c4a786ab0926256455589c705da1d1c4a6838311e60cb452b82cd01e61d0c51084db02fd098e38f840b14960a543bb8117020e14520bfc3eb14b629143cb8a4a8137021c4ac8aab138e253c479809b12a105c61318a948137134c4ab81df09c9021e4ac8aab06020bfc4a68a4d1576063c520894a80ff25341c188f30076159c0ee809913da0d2c49c807f013623fc086817f02e2021a55dc95911e62aac4e38aba810f021c08883a9074d1cbe0fd872e9577) (ReplayFast.packedGroup 6 0x2104275480799ea12f210ac949041e085446d829f086a2402402c955043626f23edc06f119d0c0e2e183028fab0e8c11f88848fa725541bd879b94062552032c04100c91e661d1858e89f713ec4ad479783d21aa4355898f129911e64ac83f5106d012e14d847911de012a3c8cbc111ce2f7441c478d8b2216342ab409b91e2026a3c4c94f0d7229d23c3ca1508322e1c18e8bc3080225e44a74783929a16a442543e58c4e0f92353c4090d4d1de620384028e5f2f3c47e472b91823572391c94b00f62a720b3c16712991b8610c86e08dfb12841f24187830e16e44a646f980fa032a16bc2d712b11b761d7881d0e8624ca31ec3831105187e21e88ca8a43187c4aa40f3847e03ca27dc3e3078103ce4ad80f305ce0534421405980b20c3a247c79d13b5049e2b7812687a701f43f1419580fa1322049c0930c3103ce4ad85a90746123c4e5895501e6053433a40f393960bb44a5804d12aa253c48585750d52065429086fd09f618743128a2112a20a940fe852700f624cc07983a30ac903ce2e3889501e60f4a27dc955129e242c176857505fe272c4a586a90aaa1cc424984b112922a0c07443d392920f4c53e44b18fa612c2247c3f50e69111625f86b087a72144052430390f20a6a0cac23f12b61b74173895505da27cc4938925129e1aa44858195129220a4249832d091e15542198a6b123109562458554832b09541d1892912b61b74179894f05ce25542b28575060625446a782ed19fe252c541887b0a4e0a9c0ca807b03020f4c0a6867487a7332c3ce859919ba2f3c5db8b6b06760ce45e28bdb0cfa15e44a789551216111464085750d52146c69f8d6b1b1a24a429c85210dfa1c443e982250c7a24ec3988ae317e22be41e984fb14460c14347883315191bce35485750b991b164aa8571117614e212ac23f12b61b74173895512520e8c12a814d0ce909564ad86dd05ce25541768929074615944a786a90aea242c2c982550a421bf438844fb95f2252c5b5879d0d8a21ec40084fb15c6185441489368dbb08fc36e417190c205c236ec92907461ce2059c0b30fc51b165b5879d07a62b8c35d87270caf20a4307425592aa253c53b85751216124429c82550449193630185ca8c7b253c539857512162254491886e8c770e141b7461f92161112283c4930aa912c64aa86ed0bfa1c54258444592aa237c4d7411583fa1112081c43d0a0d004e0818115002516b64ce89e08b2713b44ae458f827227c228eca450749137631284dc8a17053c2854511870a0daa08fc95103fa047a286cd6b0a9d04b621c850d025a232a247c7230a3a123c28845078a0e14ba2bfc64d0cae281c4a8452b87ba14aa10fc90b043d159609c892e823f25441f1811f0aad1526412850110350fa61c183e88a7f15642dc831c8a6f252c06c89b28a1f238c1b7450b82920a6a27ac2e706dd101e5db8bc1080e253a279cbed080513be45889ff1159134e4ac895b0f3a009a20bc94915c60f4a1e5c1890ec50f2650c8536868b19742ce894e863f253c2c9831e868315fc640431f8b3a1972189ca8f12990b76173875685af0b9c4c64291812a2152147c3d9106908c62428197033201fa0b4c78d0b59059604b818c82c3201467b407f92b2111c41b4077978225a2030c74710cd016e04a894a80130b74004402780662554526894d05ce0dec013813905d61d1c03f8169149a2534013813902c200cc4aa82e700fe0bc44c6837b05d61d1c1d18243048a23cc01d806100b61c7c420877f0dfe145c22e86db04c20a3c2998077129607f40b2416982ea25220b2c8db086a131203fc94d004e00cc4aa8a4d06f60b9c17587470486091409c894f00fe25440198955004e0e6c0b08a4d129a0dec17382eb048609143a383a307420e5409c88f30076018402d871f108224743bf85170db6098414a82910b0a0f24188407f9292124c414894b00fe252441484db0f1d01fe521834703d21ff4360807f153e142c0828169007e05920b0ca4d129a00cc4aa837b05ce009c1758747027205844a48175129a00cc4aa82e706f6253c0b089490926293401382eb0e8e0e8c479895113b61c7c4e688410d7a252c3bf87fd0a1e14fc0c48a7082c3009c526894d13b6208c4a540e9868e0f3a059c07d14f9009e4a68141129a00cc4aa82e706f629341b38747004e05d44a48230804f009c6408b6d06760ce4005894d00662554173837b176e2f142bc8b7f170e29341b387470a260584257883317822f742c7868f108233fc64a8243048a16646b5894f11e635044a88bcd12d22f5c201899919421a5466e80b313ca252441484931296145c57c8bf9111a0d1c3e585490ac6074c644844303d2327435889e3026e28e46728cf7131203a44a78d4112aa0d14534896d02160c4c4fe831f19962a5a118c935129505d641484e90f1d03a648e871f0b1a22d43bf88a910ae03a2059ca4d006625541738027129a0dec2898367108225444f28747129e23cc01d80b300b60d7c28b86db04c2134c50682950f8a1f5438c877906b2116444b405b92aa2534084831300b605920b0c0c915f102ce4a682e702e901864a6834b02c20262013cb6d06762dfc5c3833900162534019895505ce0dec5db8bc50af2253c4798a4d104a276c5fc814109de25340a08825149a1cec0138417129213a43c740278732))) (q (ReplayFast.packedGroup 6 0x20ec10049198552210440a809d0d261a244af836509e223cc47089848fb3256430b839903921d840e38364887f10fc4a64617804a026c4aa457d82421dfa28cc1c503921d84456802501362552211c2a10f8a129c33143b98a2625644dd8734851f18744a7408f811e2544147861d129d0a3e0e2808f12a207243b0802512aa071c4c1828f038a023c0e487610772254c3498422851f252c04a894910820a3c4b98747119a20dc30b428f851e0efa1dcc84112b2023c4a88761004a25540e481c713060d9447987d9129602544c389490d421a4c1dc88290a321e3c1cd8a450afa255a3ecc69d12f60292211c92b0e52253a047c08f129202544a5408f804a25543b081c9011e0f643ec871f12f2108a047c08f0fb307140e48761115a254c4ad802512aa071c0ba88cd00c2185a047c08f0e3e00944aa88bb0ec207240e381c512b623c42c18a5b08ae218c25d8a4502ea254a047c71f004a2554420808f084513de3578689129a077c40944238b0620d2047c7ad0112023c3b0802512aa07240e28983123e12ec4a98829084613dc34e87d8915b256c1f184ba8c2f22b44a64501853a140449142bd99da0af467745fb8bf627e430b4815902e287440a45d18aea174233ac3a30ce91d864ac895b06020bfc20d894a8b2f34fc5e789b519ba100c3b04595976e1a9a012c02512b60b9c4ac43179462165449d40258392071c0e289830b2e1d1c012894b012a027c4a489190d3a1a843498959047e090c4dd89e306ca23cc4ac895b043612ec1e884b7123e1ebc42087f713ca247c1b288f3131a256427883e306320c5c28c87e5062a22bc15049e58e3e1dd43bf880f0242278415049e392a620a43c749e192ce160c41a83149233260c2cb8747129602544f189e112a50c5e48c8105062d278e4a488290f3a20524f0c5970e8e260c0e281c912b60f441df884112e5276e479836c9127237c2ba88928dbf0b2c01d86de93a30de41d183708b2f07240e3898a887f10fc2e343d5923e0f120c3c0a3176e158c50a853f080e253c2cb83d5118e24ec002818689bb13744a7498b931625624e6c23f0e49101646f840493932534354885c938f253c3548254841b02240458203948a21043ba41f583ea080a102c205041a190a4e2cb9317222f8c5f288c70d060fea29ec14309c1080e101853c937b1e9c53d49b38aea22da4d7c1f7029a02540f081d68f9b08fc3e64003918e000a12fc77504be1df24d2c0210dc9267e4c18812933b0514122885889eb25641bc84f48b5b0df42d64991929a10fc42e40038b3a24ec4a8800314620a7a226c603089a17da4b3c8c912cd263e4ac85c30e6925e64ad891f123a0f140c789508fd7129c3f987ea92e325642e184e092bb247438f88a88cdb18543368186869f0d3c3e44943831e01de4a78bb700ed0be60f082f8926f0a7438c8a28903b252406c8a2e839f07ec36981ce8e27112c389879d103924be3b68466925b0e14289492b923e12ea491c95f0df5127e4a8849f094e24742c6851902360a8437687171165246e4ad8347096d00be4c1814112b60fd4017818f0a5a13a44a448e1929e1234470402f9246136c4a489510d3e256c1fa894b129e2554272891b0332065c223802f01d20004499492392b6246c0cc819707ea050416b491b92b60fd44a583cf09b6252248cc29b05d2274205ec95b07a20b8427d40bb929202ec05e803d10b5243607983e912991b1e3ba8781064a0a3436340cb8506032a11dc2190475032e14080ca920b12f45318cf49203256c4e483c291f7111c44248b7929a1c442e3480192b2092445b47db92b20e6c179836c85ef256417b84e08b7f254c4a484db10521aac24989010b7d05e60fe804d02f11b964a484350fb60a7a0bdc2450dc904264a6810902f6059a051c8010146253247ac87b129507060e086ec876f07a435581cc876b0ed45c8833906762db45b589a517250ec61db83b0896312c44a646a78d4e253a096c12d12990f561ea878791f61e1a41cc83912991e663cc89588df7218437d458f8b1e2562009c00f002515962b2895887d308fc1f441e7859e079a244c0d709110e9e47983a685fb0bf40c988f48977256c25d83bc8fab25c44a844b9853212e232cc7d512b107964a881e50cb11be60fd86f890f3092443c43b98f420ee215fc2bf19d914fe29f8182803b007400c81868dfb008c00f81868903120437e490188c628f247fc95909c2267c1b7402986f200a247ec37911d122b635788ac91df253c51088550bd5238e4a486af08c508b616485de822708b408948cf91d61382466c74710cd23063a389f505d5077e3a38a4881f7077c07d48b5843a0ac215fccef110e0afa363c03f04c906b606c86c6809f013c01c81ac862725341c18312915f253435785a9118522b64a685a90d750bd64ac84f105ea0a6a295c3e10a550ec64a783d9076214d434181a6912f0d1c20d87fc911b25640a4830106c922164ac837905ce0baa441c991053512e603584b890df0bb41b2425786f228ea11cc23904ae1dda12ac255129d0df6471837c90cf25641c2836690ab0f644d54843863a16e40c1439782860d9a13bcb7f129a2dac2dc827687230e441cb87c890731ae453c46fb8df624321a4c8f314210c7e18f83490cb920d647889dc9057252401b80db0171208e4bc894e903b) (q (ReplayFast.packedGroup 6 0x103c5b6833b06722edc5e28791062e060c4ac80c915ee253449a895a93cb103c5b6833b0672002c2bc8bb71789103e207833908322852207c00b176e2f142bc840f0d1e1e445fc894f062e256c0c78a15083214fc41d8b6b03de077409a808f03ae0fd44ac48c78192106230dcbc71786275a18bc951179a16740e3401d918e007430d831693c7085c2b349d580162f1c2bc468592962be443d830488132f344a8800b0d0a15e42ce8bb917890d162048344905f20bc26d881493a7274c4a649bd8a66295209ec38302792316478897e908b041c462443b9196041c21d472f898e2112370c8f10bea0e341504345868a1cba099c94d12aa0414099879b0dc2059a131c8f104c526d60b686ec8a6f252c04a81f10a6d248e475894488eb1d1c40d430f929a211c2d486a910960a8421e84750a5e042c1c2830e8fe700f401d85c68afb248c4ad44c78afa1dd213ac73b04e9124624886690fe6131a0c8c191152113464a58095086a13424d8c6bd09b6072a4d4c29d0ad226f2467c95907ea233a4c3ca21138d197e5488a6514a6197a386c95902aa13e2233c46708d223c4229870c8da3256409c87da87fb34fc6a186d112520ff2196c94909b60cb24c1c5f513f625fa4bdc4b90a4d255e1d180f3111a10944a948b7929a023404488df086e22da4a3c1e90d5207424a1c91f09750fe605383f9001115365878b0d01c6153432d47c7870a0de41c18955129a1ae43e3493181d627a20c5c18b14b124ae4ac823f13a9248e17988ac868725441f183429243254c013821d0a4524660a084de827b04f41b4485f868e0fd4242415b82b605e241dcb7f0b7213da406c7911531202e5db87908feb0df41d6470f929e242c38747e58e621bb21e0c3c313960f0232cc95901e2272c32c47d980fa1272216c6e708591d8648f83c28e6f28ac4ac463b92aa18ec47f880d07711c3e4a786270e6d1bde38e8a28845b08b415f434d95f2252c4a4887b06991a8e4a6843311951a5e38f88f113bd1a56076820c8cdb1c7c49846578d2a1a5c5298ca08c2f2edc3c845fb8e060ee22eac959074625c2257ca15095d165e4ac83830fb500ce06180328b03255438188b9090111c64af84708a332fe44a187ca8a2b038c0728a9b0a9513de5c3831c899b250c20144818bf62552230c24304150f56122894683e7061c64441eb83d607cc4b243b99352255219bc8f30ff50c9e348869310250a3e33286548473210438c87de83b31c3c37b8a28839320a43c741c797b62fc20e2c581136106fe4ad818f115906ee2938734825b186c336412189261452078c959074608fc2b240e7847e1fea04ec6af129e28842ba84870bd5023e38f8841038e07243b080f112b20d941cd81c90ec203c40e3802512aa0ee4479808f0f5a1eac166894e811f07140e48761013a03c44a58983038e00944aa809512920ee411c8cff12b2023c0df847109ee32040908743025a1a844c1894b012a25240e281c703921d8404e895101e20ee42388c8112b213dc1ca83a111e600944aa823912b636340478679192a2b8450a84190672002c67f8d6b1026261c3a388cd0e8a077c4a98ccd06ce2dac25d837f0a7e247c1ee8bc711ce27743ef80e70af21a3c34c84bf03b2177c2cb80a315f104b66c6895b129235ac4ac89550e8e23343a281df06ce0dfc147891f037612ec0968952851f19e464a8ae1142a106419c800b16d614fc5e3857911ce1a3c34c8395074223cc4a8895513ba1f7c294853b03b2112c1ee85df199a039c25f859715f2028a090c8f30dfe1dfc09081bb108907664a689490872076414e815714de112211cc1c5038e07243b080f1129602541dc808f004a25541b288f31292025c0dd880f0f5a1eac166894e8377247c4bc84bb077a0f644a987af0cad03c60788949012a252a078cb7f076a02745e78951011e1d8401289550392071c0e2894b012a028404f8ae1142a10645c38843178e239c078895b12b2118445683e30f5e254c1e2882907b2183c0dd88ae81e3256c14784bb07c20f7448f895519fe3634078895b0976247c3ce81bb115e112c29440f1999a253c1b288f312aa0fac193895507d60d9447985a90aea03c44aa85750b721aac1b28cdd0a36353c5bf83b50016285420c8b8710862f1c2bc8d6b12b234fc28989b70726217c1bf8b6b115e09dc64080e70bbe26d4347840313321a8c2ca8af881e3210438f893f106a257c294880f01e21d1c4668837115e0cdc15085d504710c9e4a689b7106e1d1c420871f01e2277c4af40f181e22112147c95b12aa254c3ce8829037622bc307890b129d06ee41b874702e90276420828f12a6252c04a894910521e740478761004a25540e481c7038a06fc4c181bb130e027435086890e8e20dc096860f07b20f543fa428f92b20a3c30b81c503921d840e3895b0976252c050841b084a090c1b283270dd111c641784cc851f202c4208617038a07243b0892b051e023c0e389830fb21f9425687ad090214643a3806110ce2534357872708e20a8228cc98303921d843ec85189017252404a894a8fcb0aa4522898303921d8428c87d98552210435087d910821eb44b187470e491f6652288130f5616d228cc1bb130606fc0e381c9004a25543b086170fb224644208519038a24ac147808f06ca13c447986d312421a9440587e50fee) (ReplayFast.packedGroup 6 0x42c186870f129e0c842f589c702da18cc35581e9129a00cc01d8251016a058c03983fb00ea17cc111845304420014472415992b20e6c44640f582b21c0407a820c818721043a380ed017a228c4508863113e277c061828d0f6e14a2146c8630e02030c0ac8841103503b6076823f12b103b61468951017a0c241528953114a0e2c1768795113e25641cc853d11fe2534226836f070a03b41468951017a129c0c182a0861312b438042a5817a0a344a8895b00fa252c2568701071625641cc82ed054a253c11f836512560eb411e853d129a0e142ba88951292060447542a5817a0a344a8895b095a1c04152823d068d0a364ac82ed044e256c0c7838b12b20e6417684d70a7a0fdc4a688a5051a231405e85470e02128425682ed07160fdc4a6895312b20e6426b828d06de256c1f183c506120f64287853d00fa229444f8a1f09f60ee438282a1108e0e342d281fb13d2069a2a3c2ed07160fdc4a6895312b20e6426b828d0f3a143c29e88a51142227c22680ed089614a227dc38b07ee25344a9879d114215c4225852889af08fc4ac43f79256256a1c5c95b07ea2562166c94d11be0b32076c94d0fae03b42a0432589ae1abc2a3428d92b208fc3ca42538de6253211bc53111cd089e4ad83f5037d02f605e894a83471ae44c840ff886e217205ec95b11462284431889f0cda1e744af8953054a02f41a38459047a083205ec0bd12b625641fa82ed114219b43ce8953037e2544452894f132a218c3328a4512be1ebc42088a30fc6195c44f899307b21164113878101fe1af426c82370ec607443fe8949129a17dc4ba81a3108d089e176895b12b20fd44c983d9096e06fc4a8894f1146229444f89df08b2089c11f8958844f23fc29e87950c36253419288c50bee21c42a085bd04a625b205ec8a110c62184113866d0cca1ebc3ce895f148a16d44a9894f108211641c5886110c624cc192889f1146277c4ac895b143e0bb433d88ad09f602f41fb83d9102e1b6c3a6823f007e0a343638269070a0e0c10e8793129919f62578a88814b0fdc05242cd886e26ca0b4c1690f89089e4ad88a1129e2184431889f05da19b43d7879d0f5a257c4a982cd054a089c1a346658f5a19b2331c8410f5a204a13ac84104e9195e42088a311421f7c4ac83991146218c44f89df12bd192e4a886d30af518864ad83f50f5a210415382f311e21c7c3a3823f048626ec122844709fe128c1a388eb12960db40e9832b065e07a425d862f12a6042c4a7848b12da14d443686208c23253c249890b0f1113fe3a3823f1082131a22fc7ed08be13fc30885a4871723c438f878080b3110402c87bc828b25544ac895b05ce0e2c1e8821b10d21e6c5128299028a0b5a064c0c9063a20cc4d38aa88793231c5c3883310762db4554435192a61c1c48583c906a118ee33e880c8c3718ec4ac4305918e0c122f8ccb7145916fe65b8a38888732dc22145ad9336195a2cac99b1945158e4cc86568abf2664651440397de100a2accbef0f950ed61da8bc48a7f0ed45e3400b876a002a19cc339178914c619c8bc68a0f0ce400540a38146157a252c0a30ac512460518bc288ff28542ac4419942a1062064c0c90ab110fe1c288f306dd07660ec829c885b1e1c2ca44098b5a255209ec13d12b1062e216895a801b00340c5440794fe26a204ec08901390f0611f89d0869b23ec4ac43218b7e253a16eca45126d0b663c386a680bf141c4a7405d80be0174190831484ef0b744ac42398f5608e2073c0e712b1078e3e68958835b06b44a44195920e17c20c1c0eb0e2505de3d0847e82e3129c24841478782256a09ac79f02e1004e0a3801280ff02c44984077811e01dc5b5833b0672253403f883b13aa2be406482770c36101c325407f92960d3403b8b6b06760ce4005894d0d121a842078c8110f62edc5e28579026a0d344ac8a8312b607dc0a68077129a1a84494840f19022214121834703ae05dc46f81e300fd05de1a6895912b60b9c1bc80770d121a842078c8100fe274c08583ed091e254a09ac9550aea237c21f8ae3142a14fc3c884130ef2028c57c407f869a25640a6892912b60b9c1b28395150622141218347135e07dc0eb81db07422edc03b8b6b00fe14fc5e0833b0672002c5e285790f22192c4b48a3312ca0b643e48925124e253434e869302ee18142ec84a50a622fb45eb8bcf0cca244c0ca866280ff032457c4077826a256403f8b7f076a256c4a5893508122be4064841910762f1c40580770c9504d609a80c915f104d64ac807f16fe0ed44ad818313aa2f1c5db87910c9601dc49a894a80ff256c1a6892912b204d40cb819900fe149c541894a826b04d40ee81d703ee252a1a6c75d0e7e2b8c50a84190672256c4a5868510862f1c1a68317126a25621a6c95b069a1d744a5873f15c6285420c83390d0a210c4ea81f7012a04d40ee8413099a075c1fa89588ebb1cfc5718a1508320ce45b5853f13aa252c57c887b0146186c203864a88031d7c3ae85c6869b1cfc5718a1508320ce45bf8b87108627544ad894b069a186c5e1864b12d2208c200893512b110065bf894d16d616e44a58af910f6100239fc4db081e3204420883e8ba316a442385d08df71cfc3d586fa9367253435489b293cb2e1c00e831c901b15e4406491983ba2462406c80d06ad103e4a789e50d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x35ac4ac84b7077e34fc1ec8bb70e62219425286790bbe265c54986b11912339464e8cf7152210346688ce119e6107435683fd19fe12f22acc959047e1cd2296c1b7100513b64a483cf129510ae01d82cb04361b7c4dc8a5488172564247840b129a1aa446f857509dd102e4a484ed12a6117420582ff0602252c25c88db0856149a047c08f0a59102e205871f12a6250c2ac88f30bd227722acc13906c913b64a8840b0135057e4a8861d094e19a40af446b923a12b4332440b8816253446f85750d5213ba205c40b12b111662768662881704e41284127816203ac09343bd877a03b2146c94d16d6185414644058cfe15bc29a43bd92b20534128435d8cbe3342039cb8700e50b764a8891d0e51093647983a30efd08160c7808f0a59056e08c815b0c5d07d625c830281eb063c07a417f979e0ef20b9c46b07ce14ea0a2c2e71315041e22c824c81fb07d439882a081db256c4ac83f512b203b426d88410e3e072407e87670e8628842f2814d09b620a43ce8475110a2554083845d040a0bb417f83c9081624744a6895103de05fa076c95907ea114c2f680ed12a2187448e87290eda25640a68953054228d42028145013625520a2c71f05ce0de4460835d13b61ebc05e4115950625ea07ac1ef011e075a076c71f1082254c4ac86ab08ba0fd40c7808f0bd211644788453129603d44ce81150e8e090c0a283eb106a257c4a1896305da0b9c18085270d3a282c21282a701da21dc16e411587ea20dc2b2888505da149c1e1817312aa229c470811481eb252c22988f10bca11642f085e9011e0fd40a6871f10821aac22e894d02b213bc2e7837d007e15643a38243048a08fc07a82990f5e149c4a1883511521cbc46484408ab31c7c442836905d618644aa81730a4e026c08a883481eb0fd4355891b12aa0fac07a895f0d3a258a2a3c44d0b3a13ca076c955011e063c1fa871f10821aac076894a81eb277448f894301ea0bb439883c289f71bb43774115923e0452277c94d0bc2188a226ca8b08990c46033831089af2a442df42e3848e0b8a240c48107b222d2226cbcf17ae1134201449784360f4402042b192a60b2c03582b0858733b41618cee84cf281400e811c836f3224133417f8f3a242c24986ab011e267418d85eb040e05fc0db844b0e0a28fa23fc95304360ae412b8029008225aa1deca8b077911ce5458ab08793203c55c40ed801a01c42f5831b01ea030e06180ec822f045c1e4435d92b222141ae84b68817136c41481070f3a242c24986ab0aea190c38f81c90ece1d942058472840b136c41481070f3a242c24986ab0e3e07243b288cd03be25341298575040a190c239c637089605b424e42678b2a099a22fcbcf17ae25442798403003a11365db8a88880b25643b9876f074621bc27743fb8ca2193c4ee425192b20bcc24b412192b20b9c4274107822e041c090417b92aa086c0bd825087ef0bb452443c9820e112215cc95304360f4415c42b192a6086c1e882b0830f2be40648bb717822f5c4a7894b030e265c07281b083e72be44a58c811526099c2a681f2864b063c4e040d9929601e406c84c48117022c046832487870b9c179897d12a90f0622587d8877b2f5c08e43a5929a237c35d88470c3e0a821c5c71b098d045608a8950868725341bd810886430c5c5dc8790863b32242af41218d560482189c40512a90c3617383c086132534354878282030664475400f801e1b9c08043059916157217ec4b911d50bbe3d483bc85d31b6c40d40e3894a2a2407182ee83ab0f6448041d183aa268c0e842df90f60c1403984f3099a2f5c1e78b6b09210a9608f883b16d90a365548a88850f2dfc1e44285825a2a22133ca930be2294c64e425185360ba43e941c186f20702111c28513c5088647988e883830a1410b82668317252415088470872215c2a9847282df07a435481cc82c70b7c1cc823f11f9057e32985e70afd0566085857512aa0f4419941519152259c527411f88fe0c7441989a7095d04765db894f140a15642ce8bcf151103d61ec83c281db247c05a81c10fc1030e4da80b4817b210439740b5923e0f8c45840a587ba0f841434073863a222406440558626015448a4033929e00cc4ac895b05da01cc1fa879480eb254c485863480e701d405e84ad00e501d64ad895907ea02f4039815f02ae0574019894b00fa2294450889f05da25441f181bf03e2063c4a981a1034e242c47f853d129a25fc294832900fe112a039c0ed1146227c557870080670bb44ac803312a601cc113895080e703b405e88a3113e12b45578700806700cc4ac8243048a256c1fa88a301da227c05e82ed031625442568aaf0e0100ce07680bd12b6228c44f803307c625442568aaf0e0100ce44f88a3017a03b44ac8245048603d43d7874712b62284294884109fe1e3c1d2816f0f6a1ecc34080a5104e00cc0c486e70e122542019c8a1017a03b4294816f12b2227c45184ff10821a044dd8243048a252c03e895b114a287c0198159023e1b443ed8897095a25340a889270e0215c434a807280670bb41e288a1017a03b4294816f12b2227c45184ff10821a043f887ed0186090c122894b00fa256c4528863155e1c0415388f70c420a6c4a88343124e04740fd8609034a17e42db803280e7117c30989ce806705640ab815d12b226ec121836505fa) (ReplayFast.packedGroup 6 0xd9216dc95105b61cec30e88410e3e041c369806c85d7095405342dd92b60b9c1fa880112350b6e4ac839b12b6017c4aa82e712a60f44165837904360ac4032844707ea2232167cce1097a2a12115c2cf014d044e089822a859f153c12a42939a860a4a166cc950d320d042b142c5882a1b3215bc4151aad0ace35686cc85271ab46ab428f99ce33e2144cce50d6909866728cf884bf141c2bc400b801615e212ecd8d0ab509666c682da84ab363425a40f58a7203d2124c2ed0785090637b829c846b1aa42e841bb935a06ea10ac379081108363d78234840b125c4a941f5880a253a093c6a9024d079e192895083c70b9c4ad408981120b32006c09f0019076e1f982ce83570fbc0f341a9851225620b1c16312b1028e0d480a2830703140c141a9823e12420c9c2110ffd03be4a8891d01dd056e18882b2829f12fc359410788d217bc3bf408f87362a0c17a836480db254448e82dd125d017e4ac805f00da041c047865912b504561d182f10b86163a083c6fb03521cec22c810680db017c03681a9022a1bec1f5893312b6023c4a58879009a053c17f83010a4e07d446d82a712a61c8c3ce88510a91053e02f806d03520e8c494811512b6023c09c814f0a26064c0ad411580be1bec1f5893312b6023c4a8835f0c5619ec4a585b5053a129c218811506b5057e1fa8204822b21e41fa8115079e091c0dd414f811e256409c83a312e212e4486895280db256c494806c811f017c4a686a90aea023c2d489d30bba25343548575116e0fac37d8a21126603e2049c04d029e0924049408f92b2017c4a686a90aea22dc46f892912b621742d484ef007a274c303808f07d61bec14e82a70c5605344a58959074601340bc8119131e170c17f8940811f210423e405f80be2562031c9530596090c1c1803b088e236c031806b1115018e01d895305962074212806b0dca08541308063056d01b61de808e80bf017c4ad865900d904561fa80e880db252c0a6895b07ea253402f806d123a2a0c0798953059615d4354823f0746256c1b2873703c6255c17681150a4e057c03580f5117216a411240f5890217f2036c95b07462534079895312a2045411f83f509c1017e4ad805f129a01b41fa895b0272165a036c09b00be25344ad8951126a252a02fc95b07ea017a034c2c507cd017e4ad805f029a094202fc71f10820e0402f86250c4e2914478877480bf03d402f83810e3e2104036805f07021c7c42081ab121615d44ad81df12962a0c0fe8068835723c43ba406d92a601b4478877481eb026c4a8406d92b6077c08a894a80bf0e0438f884100be18943138a4511e21dd202fc8410d2e0e0438f884103561c7c420820d12b61d1c442874312962a0c2ba86a903fa09044ad8747110a34fc5b5833b00be2b8c08f8531129621ec57c849113ae105c6b586a9192a3634640840f19fe0454175837f00da33340a6818f01ea1ce45db84bb03b60e8405183dd0a56337422f82930ac6289c54984bf19ca1ad409b835513120af467b424192a6242c03482eb06fa0952106c951123a0904522895f095a1f7a0d5c8f10ee901a63a186a905da149c1538a450e2215842c5859100d101b62ba890b08121f0c2aa406985fe149c373807b00da155c1dd8068813b109442a405f92960e0412e84db0d5202744a986eb03921d14510805e813b25440fe8a830aea1aa44ad8115097202744d081430a16000414b83fb112a171c28188ee813b25442ba86a90e3e21044ad836511e61bfc3bb820d0e8e1d0c46088cd14420d9c04e87af052e109437382a90232250c52288750fbe121c03e81ab0caa239421c81310b8902763548855013a1c4412c425d89b615d4354871f108225bc30e8241148a0ff43be877504be257c476851704ba1414418828e865b2524414832c87ab086c1ea439589fa061a1bbc777142e1dea023c04713390dce1b9839506d90b3e1bb83d7059e0be222fc4f30b3a117a1fec5b112790e0607683fc801f0c04007425584aa1cc4388870109610a16142865c832b24940ca41e78702079a0d8c95512161c54376870a8117017c0458a2081cb039427e81b089ff28c445e44cd899a2a4a27ecb0f0aa62c32278cc95010a102a084c94d05960422276c03f0aed13362798a268323322c64e819080ff2f9403f8be28047008c0108a08897b025c0588678883b035c07586788037006400d8a0888172a4c1a081b687fb023c4ad43fb8486143a047c3fb031e023a0ddc959033206ea1fdc9510136023c0e1825081df0b7437c80ee832b20b40ca43bf8942120c1f241098076042410d89bc856b14c430b84cc811f023c4a685750d520ad437581071216189c2458638811f0efc4a4808f12a10efe04d8959029a094215ac45305690b7e38f84fe856b25644a989490e3e0ad42be894b022a250c2f785e913b90ad638f84ed129a1aa42ba89591292254c16589510c3a24744a58a8305be0bb417383010a4e1094035818100fa03bc3f184fd056e0ad410e83d90fca191a16fcccd1292102c03b8c81179a2b8c20c84ed16d6047c2988317129a15d435489510482252c2ce8af905be158c25f887b12b22a0c4a98559192a289c64a8951123a18745e6871f1082256466e83bf05320a5c3d784250a1619b4278888d095a23cc522872f07f60b721dfc11f09222f5c30e859d1b1a)) (q (ReplayFast.packedGroup 6 0x296c2c182ed128620d2071c88f0481037e0d1894c81bb224c4a640db8ce2241206ac6f5051d034e20d87dc81930ce412f408f96fe023a034cb7f129a2db42578068815f14941504069951221fc03440a387520e9a049c4db0391024664a8a99144e102c5498a0500fe22f2047c94d16d616e433e408383223342037c15305ed01b614b829911d501a657089491512204425280e301ae152a033cd45056d019617f88ea80c704bc224405f91f2201c44386610cdd015e20c82a480a30a2c136400380060a12027c2ff0602013a00fc79d003d013e04c834a809b0f3417c401f923a007a021c4830651010617a811e80732f3c11b89e5038d00d62b7896c80630534128402187a21094480401f8e3e21043f540198cce00c2009c79d017900264ac800907ea004c4a580950ffa06640fb84650b862a0c0dd40138012252c4ac809507ea1ff40a681f708ca066400982d712a9004e4ac8009129602540fb846507ea1ff40cc814d09362544236846b123a210438f8a83088e023c1a3852710ce000446889dd0b16291414e80130eea03ec4ee40138d2a216a007c3d90f1100264ad8959002600240af894c801325641fa805f12aa256417388c100121e74420801f10261a6c02f895512b2252c00982e7118200243ce8841003e145c541888504861b9c0798a33133e0de4354871f0032247c1e2842f079a003a00fc69d12b20024079894b1082017c4aa879d05ce230428b80131506221412186e714660de4354871f0032247c1e2842f079a0094007c14d13b60d941b98775098e0e843e4845d09921f6400783c0803321043ce851701e61aa438f85290f6a1ecc103872f029a276a009c95907ea256402f89550026252c541894d110a090c07440138012017c4aa895906f2254417383f50f3a1c7c42084eb01e6247446085170f6a1ecc09380bd029a276a007c7b5040d002602f89550012078c4ac400992b62564004894d02be0024009894b009a253402f895512b6256409c837b068621e41d1824b0086007c21a87990042003c35e867b00fa09f4069400f803200244a5895b00be25544a68953085620bc0d583d1102a1b6c007809112ee00e2010c9590026017c4aa8009129a256c1bd894b10f2007c3cc824702720d0c21a895307a2013414f8133006a236c13780d300fa19ea00fc95512a60f444a68021003e04cc212403992a601bc4a6837b0272252c02680410956084c01c82c105760c0c082816702fa0b540ff8a7c808724a43ab401f92a6255410c815a8027002402f895512a6253400f895912b6057c0098951123a1874004805f12aa25344ac813906f61c7c4208925124e24a446089db06da093426381690aa1004e4ac871f1082128c4ad805f12aa00244a6837b027221044a9801309b620bc40a897302121b6c102401380be25544a9895b07a2252c004894d02720d0c1bd801312a21874369806c8027004c36f401f8e8e1cec36f401387aa018c0828332801f007c4d2400992b6017c4aa895905ce254c1e880090746003c1658805047e11fc14c82970a161b52007c04312b6252c4a980130972256400483a300be255417386a9009e16a408a800f0c0e05e408c83f5131d013e02f895512a6256c4ac801305ce0f441fa89aa801f0a5c25c83a313a6042c00784250b861444049803d0a5d010e0a68958802721044a581f712b2256c1fa80430f5e2564004895b12a60a6414b850b12a224744a5804d0746017c4aa804f0b761af430e82e71182076c2c683270af601f42738a7d01be037416a880106da0dcc27185d5068e21241a7827b04de004c25d8083047610d2027c3a31296256c02f895505ce27cc494856b09c617541c28747103620840fb895b00be25544948277124e24944a8891d0c3a013435480250d421a4c2c68013070e15ec0f280d50cd6040a021c95912b60fd4004895312b2010c0a689588087017c4aa83a309c6091c16e40099296256402f895512a6256c1e8884100a207f402187af052e0b2c10d8a83084a1b9c08c800900de013c03482ae80132be44ac805f12aa254c4ad83d11082010c165894b00a212e414b805702f62dac06488c7176e0ce43c88bc105ce0de4402821b00ee320466e82db1a9e1c7c64a887b19fe33346a0890f14121d1c34c8107097e14cc339803706a6016415f82af0d6202bc09b8ae3082e1b0c051845f144e2a4c4018989148e358c12c8065001209546b5854e80cb24a46b5822a80af010c42087af0e3e1cec28b874f020d010e4ad895310821c7c02f895512b20b9c1e8804305960de410d88050572081403280590e8e00dc3398533020d010e39d805100be25544a9895b07a2256417389ab129612e416d88410e3e1aa4165815906f2086c199880505721104102805900ce036c0218057027205241b1850b021e044c3744057806e086c1bc82e7030a0bc4083878b0ea21d4c02b4185888e0dac136878b0499015e02b81850b89014616d88410e3e252c4ad805f12aa2564173895312a2247402887af0fbe12b41bc8a83088210941548a4511e21614397405192b625641fa895b00be25544ac895300a212da17ac88909ed01464aa895307a20ccc028895505620d3216dc95b00be25544ac82e712a6089c16d404f92a601bc02782ae85b7017c4a9895b12aa256417382db05320a5c285839b07ea) (q (ReplayFast.packedGroup 6 0x2be0f889491052253435c895907ea124c04b80c5087202c4231832d0d7a13a423280d10286055403d851f053615a455b407992a61e744a48829129e00d44a686b909261c7c4788841022e01e44a8891d003e02bc0c4859b0ed502be4a9859915c210645db80c90672015c3c8894f006a25342dc8b7f16d612bc23985470356332c03c89510b3a2f34047899709e2053c4a484930d7220a4478871f1082045c00f84cb12de18446a089590b1a092457c879d19fe0fd409085a902861e9c5fc836502560c7c15080830ade1a2c4b681db015e10ba090c953129a2524478894f09261ae4414871f1082045c48e879d00c102be1958d4e80f325244a78953092600d44a686b9105223c438f8841022e10645db80c90672015c3c885b916fe2dac25784730a8e06ac3ce8cff12b20fd44a585991996063c03c89551a820b9c0578747048605d404988eb02862fe403d826709e233740a7880302420f64217897907c6203c6a784cb03b504864a9879d129220a44a7894d0d72252c24989590912113c04f84cb03ea076c2148d4e815f256403c895505ce0de46a0818f1292253c4a98493006a253435c882911e21c7c420811708322edc064833900ae1e442dc8b7f16d612bc239854703561e7467f83f50b32332c1cb80af07b210bc4bc83e3101e33740308d4f0996043c13d40af80f22554508895907ea0de417383971a82063c4a4894f12a6124c01a894d0d7220a4478871f1082045c20c8bb701920ce402b87910b722dfc5b584af08e6151c0d5879d19fe252c2cc8ccb0912113c04f84cb0b0615bc0fa810f0a6a3374278822f088a200c22b81db034a0cbc6a74079831e252c0f88949129e254c2498035129a1ae441488f10e3e210408b8419176e032419c80570f2216e45bf8b6b095e11cc2a381ab192a1e7467f89590b32332c28d835112161a1c308808b0e8202bc640848912762f3c1168bf90b0607d4047809104ce197422b814f0106069c345807919ba262432d805f083e2a04162866f03c60e3c0ff83f8813f253c4a4894d0d72254c2498631084e05240de896c80c31f7c4df80190c920e3201ac95907ea252c4a4894f12a6124c0a088290f3a00d411f80e709f204fc13b89b7066e149c4aa82ed0332027c4858a5b076e24840b38611155a254201ac9530f3a25244148cff12b205041c18419176e0ce402b879107ea252c2cc894f0926332c064871f11e2210401a884111e2254c3ce8949105225640a083f50926063c044817508ea018409084790ff6255417682ff0602242c52d860f1482238c490403592a22f342ce801f0f4613cc0d5803512a6253c4ac8949043e026c30882f3004e0d9201ac9551a820b9c09083650e8e091412182df08ea024c3bf834709961af45fc83b7140a093c278814f19ba200c0ed8d4f065610bc01a825c8513146c4ac8d4f0d86078c1fc825503fa291c69f834910e6296a142c1510629049e4a48829024d000e0418a850046107400141139532044a00dcbcf12a22edc4a78ae101062a14011801b083a153430681af0841017e665808319c2017a0ffc06703fd09f667f825e84f713c413642738ee21da440d426f92b20c0417f83f5008e225a136c1c704bf200c0ed415f929211e41cb88c2822713c408980908117253c4a486b912a6057c4148493011509764a9836d05de2482034cbcf176e2be403480570f462db44a68b7f129e265c4e2810e84b32a8449042518842020a005c00b0083010429f407380e614fa08ec4730239084e40180d50b32084a02fcccb00bd062e26d84870f5a0f92094c845025217da058c0b1108a062a095c9530fde104208bc84514c1018e08b87770256018a0e5c07d019504ee0cc809f039504261708021097604ec084424d90821a5a093c4d9024d092e17088ac848f0c141ae423b87160a8211bcabd085d08b642089510f3a0b241e0844b07ce079a0dec9490d7215bc2e081bd054105961ec895504320b84191831480bf0594063805e81073254041422b905225220b2cccb12a623e40b2805f992a017a10cc90b098210ba109cccd1509076e4c4841f0d86078c10383f882d333740ed408d929e1234046818902d1081e52381ff83fa0952003c2d9068a322c00340418832010402b4073850e231c03941fd9ac614320f2cc8b0b29078e6b5825c83b7110c14441c7897e0a220ddca8b13ad046632f85be822b2a4466940fb8c3a03ea027c9cb009d0086010895a820f0fd408c408d822a253a044c4db020d01be0378958807300e44a840198032253a00ac08d0111003600a800c8357104c16641a3953218ec166419192b225544c58155130106164af817d90822914409417b90821fdc4a880bd05421c640bcca7f020505a60ea896c824f049c4a4416792a62524414879d09b6118c30740af815e254a08cc2f30231057e4a9890b0f4a2942094c1290a11056e0a9898a8293254c24983870e4e113a09cc949129a1ae42ba851f01be08b42ef828b0d7629e41be84ec826709cc067412f93060714150412788661cf208cc23f0c79011e0508046822b123446c411394622812072cae1023e2f045eb894909e6100c07284a4821f2be45e78ae1095e2edc544895112920e5416c410986620b92083c6c10f61041642689b08207254425386690fa903ee48e858d0da6108a074c8f10e3e) (ReplayFast.packedGroup 6 0x113203cc94915c210645db833916d6047c3c8894f12b2006c35c802f05e6353c18082ff05da063c64a89550a3634fc0138ccd01922dfc2dc824d01be23c452d809b095e32045e784730a8e2a240d58a27129607c406983eb115e177c01a8a4503b22be40c381f31276152c0a7842101060354034c40d0d8633740f18ce107f215b4103403585da210438f894f1292121c01a862701860c6a00dc8f112b200bc18080790e8e25340a082f305fe210438f894f12921dd400d80ed01a6252a00dc95900f20b7c67f802f08322edc19c8b6d023e1e444a4818f129a02241798d4f06020bfc1768c9512aa146c69f8027199a03244a78b7f049a296c04d894b15f201a42ef8bcf1482039427883eb035611c40a78c8103b620f400d868a80f300c44a6406381aa01860b481da8063253c4aa818f005e25640a083830e5a00c44a4808900c2256401782f312aa026c0a083830e5a0bb452d824d129e063c018894901120c0417f88410e3e247c03c824d10821c7c4a484c700c61d0c243829d07d6034c4a54079929607c4520841b07d6257c01a829d04062914056854308ba128c174885904d6149c14a807b03cd01864ac82f305da0934420871f129e229c2c4895f0792011e420871f1292131c0318487148900d64ac8949031614ec2508248806325240f486ab03a6252a017c419176e0ce40178b6b023e1e4400c894f12b200c44a486b9031e250c420871f192a255428d8d3f004e3334064824d01be23c4640868f0afa353c074809b106a33745e7858912be1cbc4078a450cf21354243869912962be403180e50bbe289c2228a9304f900c64a6802f92b20e0c0a089db08f21d1c0c780191286210438f8955049a15f407488350e5e16244af402792b2009c1fa895a804f256c478894912b200bc0a08143029a00644a7894d02b21ae428f815502a6109401382e707a225e43ce871f108200c44348958806301844a8402f92b2009c173801907a225e410d83791292253c249802f0e8e09141218031068e0fb4220871f02ea07244ed810b12a21af416f801f076e25b42c6816502a1009e4a58955129225640138141129a18444a881f1129e124c35c85550312242c00c81590a6a050c28f879d0e3e2104478857d01d2112c294849d02e6250c0b68248804f253c4aa8031004e049c4a48493129618444a886b9121600644ac815903e215540c4879d10821bac51087dd02760284293886709760ee43dd83e6806325244a7849312b21d1c1228243026a0d1c0ba81c912a2136435e8ab514fe0edc183402792b225341c1894f12aa242c4a5879d129220a42498019006204fc083836906ce23cc01382ed05fe0c042938a5b043a0a8c155841b068e1afc006862d076e112c4a8807d08c624742c68995136100c64ac894d0706253c4aa890b12961e744a4882909261c7c420872d06d20d9c0d4802705da0bfc180821d08361afc371844b022e07a435584df01362542017c14512b100664ad894b1292253c4a9849312b20fd401a814d0062254448e8019047e0c34115858d12aa242c308894d07d2041c1fb826f11561aac017861d0b4100660188951129600d40fb8959029a0fd44a4894f12a6124c38f80470d7218444aa837905ce276c414879d1082007c460877f049e00640c489b11035011e4ac8035029a0fd44a58953129e25244a6804710521e74420807909a6087c4aa8885042211d41a3810480f325641c1814d07ea252450d836d0e8e024c1374031929600d40fb8959029a0fd44a9818f006208fc03c895907ea03c203cc94d01e61ff409d80a10a4e1cd2018c18f129600d40fb8959029a0fd44a985991292253c2498ccb08322edc19c871f00f21ae40458b6b023e1e44414879d1362210423184750e9233fc1d78c81006222146a789551a7e146c3088555179e08b451187a30346024466e826c811701e40c78959006a05341fa894b12a62524414879d0112210423a817503be2214137808b12a901e60c78959006a0fd44a4894f12a6124c4a688290f3a02244208475110a09643fd403592b20fd44a4894f12a6124c01a894d0d7220a43ce8079047e027c4ac8079047e33fc5708419176e0ce402b87910192253c01a894d0b722dfc5b584af08e6151c20989490d720fd44a589530b32332c05780b1121625546a0837905ce058c1cb8d4f19ba031406380eb109620e42658c8115f200fc2b181c1088a14540ed82d90a5903164ac83f5129e254c4a5803500f202bc05883d91216255417389790f3a112c294409f92a21634308895506f20d241738a11072e04a404f89091206254c4a4894f0d72124c414858d02522474093879d12b203142ff839d038a006436788bf14fe192422d846e818b24744a9879d089614a2058c9530f3a2524414894f006a253435c849312b218c42138489089e1bc43f887ed127615bc29a867701620bb417982e7036229744aa88d711ba11ea058cbb7006a25244a789530926253435c856f12da2f3c04785350f3a20a4291895900f208fc1fa80b108322edc19c80570f2203244a78035129a16e45bf8b6b095e11cc2a38413132e16b44ac8079047e254c67f83f50b32332c4a48351011632045fc81b70cba053c123868b1312107c144816300661fd436240b192aa0de41a48163072e297442581ed046618a41d983ab10d5)))) (q (q (ReplayFast.packedGroup 6 0xfd401f888081bb08fc173837907ea25340a080dd06e2084426940dd827e217a06bc2e707ea182c24240d1999606dc41e8ccb12a6200c13082cf0319032e4a6843d0c061f3c04540c980362aa408e408b81162532062c6fb07d624cc0ca894d002a16a435488df12be28840488253018a16ec07c83a51386174c22840c5929a005412986a91442176c35240c38bbe006a030c95909ae084c030409f80620282031c94b012a25441fa809f00c627ba05ac3f51aba357c26588c900d902c646f85ab086e252c42d8572815f256c17982268097073c02540ad92b2353c28d81da8143210439d89510df6093448e817908cd01ee1438bf900f5010e15087c5008501e649a8078813f07740a08485039e066a048c95f077e1402045c43d0c99021e46f82a1108e10f411a8087012a252a044c951094e035c04b858d0df6247407d894b132a040c04a8291031229fc4a380fe810f237c2ba848510ba172c0a1816e80f7281428c8485005d005e4a5887b15f22fe400b406d9296254448e858d012e035c08184a701f60624509899500da251203cc309012a01c60f8818f0fba251c0a1884a80df08dc261406992b6063c173886909760a6414b819f1245018e4a58951123a16342538103132a0f2a025c19b0399006e2b1801a808f0af416181ea807f256c0aa8153084a0b8c48d402f850e2dfc4a68b6b0b722aa432040098012256a00ccbb70f4500364ac800d07ea256a006c95b0032253c4ac8949001a0de41e8821b05ce25e401f802f047e163411089b70eaa144c1cb894d02aa054c35c8159084a147c509891b130208a408189dd050900be4a7871f12b20034173801907a225e410d8379005e23c412680470e8e091412182df068e246c25d87af053205ec47589e106560db2023c03f1292253c4b78019001a256417383d112f20934023894d02b21ae4478858d005e1c7c10d8379072e262c1b7851f02aa054c2128a13099e040c19580870509011e12688f10b1a1c7c4ac82e707a225e410d837910a61d1c1228243068e011c1a38108808f2784453820d017900fe00c895912a200341738379005e144c0aa8153130100be4ac8019001a063c17383d112f2086c1bc871f11e200bc3a38026805f0064006895905ce262c0aa81531301009e17383d1096e092c3d789e1017900360068959005e0bcc04d8954803711140db825e801b006400d894b19fe25440f88959005e0bfc1808bb7179e011c5b5811f0f46106419c8791129e25344a486b9031e0bcc6a782ed047e255428d8d3f004e333406480df19021a3c031800d029a050c475808f027201ec201856319ba11140ed8803036e265c5f18be500fe24ec341871711e200d2006c951129607c44ac802f05fe0c0420d8019129e011c4a6815912921ae40c782f305da006c11f895501a60fac2d480690cea125444a85cd007e178c2ec814b0096282c21282a700f6003451a8225053a01c438e83b10ec22772034c955008e00644ac801b047e253c4a6802f05fe252c4a8830101a616a409c8419176e0ce45b5811f0f2203244a480df19021a3c2dc8cff179e1e8c1798d4f0a3634fc0138ccd16fe023c2018563021e06dc0a781db19ba200a031c8af1186050c0694057848e0c14031404792a22564017830105fe006c073894b083604fc293807b12a207c4065403591aa1bb405a878c805f2554017809b129e25544ac801b047e26dc4a68035003205644a486b9005e08f41cc8033075a13e4386806f0202109404681d509f500c645d81c4805f256400d823f0e6a00c40178d4f003225440c78bcf12b2006c11f89550a3634fc0138ccd15c210645db80c90672253c4a48b7f00ae03a401c87a319fe337402389b70035011e5b5808f01be100c64084130ac600d42ef844503b6200c0c381b6806b252435c89590872057c30187c68063006c4db894c805f00640df8950803725544ac801b12a200bc179809a805f00d41b2801b12a2255404d88f3005e25244a7801b12a225bc48e88410e3e255400c8033065616341268407116612ec3a1838b00621bb201ac019129e2564017815912921ae400d895112de247438f8955028605040aa81531186109412688f10136163404685a280630624081402f803625444aa8959005e0bcc04d402f929a25640a08383003625444aa8019013606a41b2824504860cac1a384ba8037255400c894f12b2252401782ff0602006c35c8159006209141b08447084a13a44a581f101a601ec0068071129e25641808447054e006412284250e8e0bcc176818f10821c7c12688f114b6026c1f582df03b20614150869d07620c6c06181468063253c4ac801b12921ae401782f31a9e0bfc1768955004e33345708419176e032419c803116d6047c3c88035029a050c4758b7f01ba0a9c2dc824d11e2296c04d88c3095e3204239844d0bbe2f3c04481ab029e011c0018bf907d629140ec8af9021e24ec2a58250806b00bc4ac8301006201e44a484e912960bfc069803511e1000e64a8267107a000a023c9550a3634fc4ac80d500d100d64a78959005e0bcc4a480ed003625540f7801902b21ae40c7871f06ee00d44a486b90872011c09885af0b9d00d601a83eb040500763d18c9501121bf400e88bd099902263d18c951512151c51384f1152613fc4cb40238d32158c011841d025a) (q (ReplayFast.packedGroup 6 0xd1c00f4001800225344ad86c900b500064788bb700122dfc1da800b1a7e25544ad800112a2063c5e78cdd12a61664665800719020fd45fc8cff0a3600d402581fb128a05045b5833b107600e43d181a302261114401813713120acc0f180a704aa07f414988f919c2000c5548af8806b063c0a1894503e2252a005c8f119fe33744a9859900122dfc0008bb7076a25440058b6b067600e45fc8ccb000e32045e7883b0f46044c40181a3088a256c1fa803f009e07ec4ad83f512a2063c4a2815302aa0de401f88410e3e00d446282df098e27642c48a450326159a01ac71f049a256c1fa8951031e00fc4c4841f176e002c5198bcf19ba21044a9879d0b3232045fc803516d60cec41d87a3192a332c5bf80c700fe15042658a0512962be422e8095051a036432e865b1502017c33782c5071e078c03381fd05d500d622583e70fce05cc1e28035012a252a01ac95b12a2063c03e8557034e014c38f83f5128a054c39981d1006a068427a8747141a1dd422e84d1098a085c05580a90ce500d64ad8951031e01f42ab81a700a6048c09281b5006a0ab40b681b2809f256c02540359a9e1c7c1bc895b031e132c0ed8d4114960c2c01a85670e020a9c223404b801217d44a8818f1082254c3ce871f071a112c1f387e70a5210bc4a5807d1222245c0f881e70f1a12642fc845d0c0a18042688455000a05ac370403f831e050c4a281f11295002e4ad893512950006004895b07ea254c364803f0286001c640840f0016000400fc1830f3a247400f88f10a5219b437089830896192432281fb0ade251c31f400182862dac19d883b19ba254c2cc8ccb12b6040428c82b5000213c416688f1029e200c4c1818319fe007c126846b099604bc203888f008500fe004800b0d92254c0038c81081e256c1fa8cff009633744ad83f5031e065c0cc898d007d012e4a281fb008e2edc4ad83f502de0d944798b6b067620ec2dc895317f22dfc4c5804b0e8e23cc0c188410f3a247400f824d08d61b8416f832b0a521a042d3842f0ade07144b6888f0f720902025c53f0f222a6466e89530b32332c6a7809b003e0b7c6a08af909960322023c24d0012252c04a858d11e2007c48e8955013615d4018890b0dd600cc53f833d080e0a84256848b1306265443e814308d9010e6a7809b1a82076a020c95b07ea0de41ea891a807f34fc67f8007190200244aa8951006216745e6895b07ea252c04a8af900f632545fc8b7f00e60a1c1908a9901a22624665840f059a13c40e3841f0a360acc2dc805b03c62dac0538aa904aa07f4149805f0cba2edc544400b92b6016c04a894a800f1cec4ad8007129a0504005803f009e04fc4a5403f800e002c4a6895b07ea26da005c00b000e256c00480551295002e003894d0096254c4ad802711e2210403140078096254c4ad83f5007e002c00382ff0602010447584b9129501064ad80d31295002e0258953007e256c0c7815907ea009c4aa88df10821c7c4a584a3012a07c449a8753128e1252003c00912a608fc0288955015e1bec66e851b12b60fd405888df1a7e167c6a781590b722fe467f8b7f136e2dac06f833b15c620ec020800b095e06ec54c8357000e256c1fa818f0976255446f803114fe067c4a2814302aa054c27280cb084a0a7442a85fb0085001e5e7817f0b5a011c0a1815502a6032c2128bb710aa023c1dc87590e06216c49d857311ea197457b81e5000d011e5fc800b06ae16b44ad83f5136e2dac4a9818f09760f741f0859f047e02bc666836506ce25141c9837f03e2011c07b8af700dd001e003806080df111419a80ad03ca0582028c95b07ea0b9c4348297053223ac4c5402791e2256c0c783f506f20b9c10d84bb123e1c7c013403f809601bc038806f047e2544025895312b60fd41bc82e7043600fc028858d044201644c5407192aa237c4a9895b010208f4019858100e102064aa809b12a101c64a8803107ea0224043894b00570d1c080802a80b3254c4ad83d104360b9c1bc82cb07ea05540a984250562081426782b91106016448f872080df01bc4aa895100620282037c95b05ce32544a8859d179a00242dc804b199a254c1fa8bf916fe252c57c8095050e01cc03d805b176e0c845b581a315322aa404284f115121974543808302d2035404a895b07a2086c1bc895102b20b2c037871f1082128c3a88753092a07a435c81ad1056027c23b406f92a2026c6a788f112b60f44173837907ea33fc6a0844103b6357c464806d04e9012e02589550e0e242c4ad83f500de012c290406f929a00ec1c1814111a6042c03783b9125a013c09f894a80df00244a58055929a0e0c0a0803b1272234c0ee805507ea025414881d300b607e40cb819905fe0bcc223810d027a044404080a280b70fd4118404b8096016c4ad83f5031e252c04a85730e6607844a58095047e256c0c782e707ea28cc1bc88e907260e7c4b287c905a60a0c067405b92b60fd4173804b031e1e74412805b123225344a587dd00e205540a98981108201bc04b846680971e744a5809512b6012c06e8841001225444ad82e707ea0de411f839711e2260c4a5809511d20a04141891d003e060c4df866d0dc21924077404b80b6256c1fa895101ae21044a688f10e3e007c13a877f0ade17fc0e287510ea608242e581e90286012a01fc95b05ce) (ReplayFast.packedGroup 6 0xd7c315867b0b1a25745228263094e28d411d400792b6256400488f1000600043ce824d1082123c00388410f3a256c4ac83f5012a000c00087b70f821efc005895b12b20fd41e882e712f214a2005c95501361bac4a88a21031e07c425c83e710fa075c03284ba800f1b7428b868913e61a4c34e86a1148a18ac1ac815702ee24d4009894d12aa17d41c680171216112c3e8400392b6000c4ac8007129a24d44a5400791e2001c00580010012254c001895b1296007e1f586eb126615d4354890b031e07c400f86930d1a14741ac81570c71007e420879d0b520e342fa844b02e614a425484990bf2244448b82730c0a115200bc2a1108e10ea005c0070002254c1f586eb049a261c14e400792b62564001800b11e2255400b80068017253449a894a800f256c4ac83f50002000c00585a91082063c4a983e304321aa4173879d14660de40038025009607ec3498691064e252c3a381a9142206e40d0839100fa02fc1ac84dd0a39005e4a98599001225644ad895505ce23c46a780010b5216e4005800307ea1e746a08ccb00ee33fc5bf848f1082320466e804b0d261b2c34886d912962be42e4881910f624d4463828700e62b8c413881f16d600e421684af0e56113400d400b92b62564001800b129a24d44a5400b801200042d486d30006254c3ce88f112c20cfc08d845d0896247407d894b137e1c5c0f888510165001e168838907e20132001c0090002000c4a685a912a21b4c4a988f1023625840c180fa800725644a5800302820e0c4ad83f500760774000895112a6002404a835f0b261e7400382f3020e06a41b6874711e6210404985170db602e440480e102e2002c35085b30d3e05f2005c20108a6112c150870500e9001e04d89508007252c4a9800112aa009401d81dd12b60b9c1fa88530e8e1e744db88410a2e1b6c4048093017205041c1836d11e600241af895101c205c400186a10402114c2a240038002009401d81dd12b60b9c1fa88530e8e145c36d880902820e0c1b688f3136e254400488130d3e08042298544800325644ad800105fe0c04001800712a2252c1fa82fd01a5001e4ad800105e60b9c04d89548007000c4ad83f500020bfc180809912a2246417982e712aa34fc0038c8117f200245bf8b6b067625342dc84f70a7e239c665840f1532254c28d8d4f19fe16640058cdd0035000e4ad800105e60b9c04d89548003256c000894d0d92016a000c95b000e0004001895107ea063c25d8017129608fc0c782cb07ea025425c81f111221ccc3ee894703c202940a188eb041e09ac134803d0d6d00664ad83f512aa056c0c840178002256c1fa818f0976247c0578007002e004c4aa401791e21c7c420824d031e0fd407488350b12257c05e87df148a055c0ae894b012a07c444887dd08ca21f40aa809c8027256c1fa8379004e0f544348747052e0a64507400392b600041fa8003015e01a404d8954800700242ce8af912b60fd45e6894b012a01ec0038c8117f22dfc039831715320c74207856300022edc2c6891d02b216e41658cff00b62dac5548a890cba0c1408c8003047e003c4aa8d3f0a36004c00480070002000c0078d3f12aa167c11f8c810b3a2be44ad83f5179a252c04a807b17f22dfc039831715320c742dc8bb700b62dac5548a890cba0c1408c840f0ac605a448e815919fe242c3088ae3002e045406a80ad047a1d5438684f900660d1c475821513ce06043dd889b07a5004e66680571a9e08f41cc87550e1a13e43fa8033068e23ac29e837f06ea12ec035829903020f7c1ed80f500fa1f2445c89950176251c0468224801f08fc4ad8379043609fc50840038002001c64080090b3a2be44ad83f5179a252c04a807b17f22dfc039831715320c742dc8bb700b62dac5548a890cba0c1408c840f0ac605a467f8c95000623c438f8841123a0004165800712b60fd43ce804706f2086c1e883d5001e0de41ea895b07a2086c3ce88f10e3e2104126891d0e8e090c0208425002611ac3f482a9038a27843dd80e2801f095c4c589d902a610944df8041078e1184018805d13c1000e666824701aa262420f800311e21634165895b07ea0de410d83d5001e0de41ea895b07a223c41fa8cff04860b7c0208347016a0a6425d804311d60cac1b2400f93162844014815300b2109419584b28007255469f80310a360acc0f180a704aa07f414980db002e2a045718679091a003c036400192b60fd40008003136e2532001c95b0006002400089531996001c64083f517f233fc4db801f12b6000c4a8818f07ea000411f898b02aa054c66e8a11073e0e4c36b8d4f00120de4519800704462fe45bf89b716d60cec41d853f11ce2a645e789530b32332c640840f19fe09fc140828304f2084450780990e660b1c1328037035e00641a98536803300644ad818f14660c2c4d582f9005a033200ccd4100360064502401f92aa15d4485800b1a7e256c1fa8955047e1e7400f83990fea00cc29e85fd0d8a227444c889b1082231412d401f8a3616642078bf916fe256c1fa89b716d60cec41d853f11ce2a646a78cdd0035002e0048b6b067620ec2dc8b7f02fe12ba001c009108200044a9879d0006255411f895b07ea026c1cc853d123a23c40188983137d000e00486c9000208fc4a9800712b60fd41bc898b14220e5c0aa827f0422))) (q (ReplayFast.packedGroup 5 0xbcc005872511e200cc24f400f8f920302005c005000625644ad82f307ea091412188eb068e0d9425d832a800f256c4ac82f307ea255410d83d106f227dc005898b06ca001c14c8a5e8017256c1fa815502a6070c010400792b6256417983f5048a090c475834706ca0c6425d4005800e252c04a8003059600044ad895907ea08fc005818f097224d44a685a90d52056400780110a4e12ec1f083dd002a00144798221087e233c1bf83750fe6083c14b87c9041619cc1388132800b256c4ac83f50016063c001894b0972001c0088527128608fc009800f00122dfc57c893516d62aa41438073129a16e40dd815900021aa42d481f11a9e025403b8cff0e3e026c074801f13ba2f3c2268ccd002e1a4c34e85f50bbe00143d782970cda072c46740058012252c4ac895b126a2be4017818f07ea12ec69f851b19ba2dfc5b58aa9129a16e442a8bb70e6203f454486ed000a0074640801b132e2f8c51881af033a011426840178012256c000894b12b2002c49a894d0006001c25c823f001e007c6668b7f15f22dac55485b9050e01cc0dd809b089a0fd40c780110a4e250c38f89dd01d2004c69f83eb0a36337435485a91a9e21ec1658077018a320400b85d304a6232c1c2850f007a09e41324017804a16a42dc895919fe2dfc2fa80f90bbe189c00d8185003210b200ac00100120fac4ad8003126a25340ac83f500f21bec0ca80c512661a4c1f5894d0d5216a446f89c9002a274c200808b00461d2c3ac875312be005c37685170e2e0ffc3fc89c280470054048401d8e060c4a00cc93f15c5004602480108027256c4ac83f505ce262c434829711d5003e4ac895b12aa0b9c00c400b800e000c00089510136254433d84a7123a16344ac823f12b6255410d83d10eb6003c173837906920c3c3c28440800f000400385b307d61624001895b12aa0f4400488f10002256401383f505ce0de44a8835f00da11044bc871f0da6046c0a84007801223c45bf8af900e60a1c4a5887b0006000403b895b19fe25640038ccd049a002c49a894d16d616e42d48aa90376004c4f986930bea0e342ef802712aa34fc04d8bcf089a33741668445015a200c278842d15c611c46408bb70039004e0048b7f15f2252c4ac895b0002000c005893516d62aa41438073129a16e40dd81590d5216a40c7824d12be21040038ccd07ea23c464a8d4f10f601dc67f86dd0802320400989551a7e146c04d80e9089a008c66e8a27004a05f41df867900c22a4c41e81c7085a02b457180291005009e4ac80130e76009a014c8af0bbd00962d485b912b233fc5bf84db0d222b8c2fa842d0185002e42088f112a2) (q (ReplayFast.packedGroup 2 0x6e403587f307be0f6c0074009800a252c04a8003059600044ad800912b20fd405782f312a21874369800700160a9c03581990f2e0bec25d807d123e210432582390206161c2da8a45053a24cc4c28a6d11e6175c01e8365028206e435180b680170024002800312b202bc00089510c3a1b4c003895b07ea) (ReplayFast.packedGroup 1 0x94f001a000c000894b000a00244ad823d012a0b2c4ac800707ea0bcc083823f073200ac4e683ad129a13e4467850f09760dfc1ba86a902b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4048008808000000080004000000000000000044020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4048008808000000080004000000000000000044020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4048008808000000080004000000000000000044020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 90, 158, 175, 207, 215, 219, 231, 234, 242] 0x4048008808000000080004000000000000000044020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j9.mp hpred)
