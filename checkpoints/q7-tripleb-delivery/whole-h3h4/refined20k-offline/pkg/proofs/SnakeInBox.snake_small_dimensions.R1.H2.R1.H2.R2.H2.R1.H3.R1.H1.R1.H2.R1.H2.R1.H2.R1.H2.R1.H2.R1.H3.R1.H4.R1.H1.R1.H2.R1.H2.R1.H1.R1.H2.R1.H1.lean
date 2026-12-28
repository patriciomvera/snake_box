import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e4748b9)) (.fork (leaf 0x16626c49883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x1ca1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744a81d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xce595242)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x79072)) (.fork (leaf 0x1b22644a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5789f)) (.fork (leaf 0xba1542681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c470881)) (.fork (leaf 0x13e2644b893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6565234)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd5da4246)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e31c61847)) (.fork (leaf 0xd619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc6d8623e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c62cc51883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11018f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043c841) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdf5b724c)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba56d236)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c27847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe3dc037e)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xc21742d84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a859)) (.fork (leaf 0x1da1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728e3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x122894)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x640a813024043084)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca12422843) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c48821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc217c2d857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635469893)) (.fork (leaf 0xde19c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x124898)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc8589310)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f636c5d89b)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe37a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742d81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb4561234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467851)) (.fork (leaf 0xd219c31847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239454869)) (.fork (leaf 0x14622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123896)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e324638c3)) (.fork (leaf 0xce19431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10a169) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de33c5788f)) (.fork (leaf 0x340380600a113826048020) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe05b924c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045e8a1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbd5732e4)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1962ac45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea19431845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da39462865)) (.fork (leaf 0xee19c2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1288a0)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13a2644a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235464859)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcf597242)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22844c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e638c59873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a81d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b806)) (leaf 0x1da2f4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0xee19c31847) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd65a5348)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232463889)) (.fork (leaf 0xe619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc758730c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb355f2bc)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234467891)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x20220430841) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd2d9e33a)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x18620c21803)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdfdb824c)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2d857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbc5712e0)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4e899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0x129822))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb155b2b4)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744a81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2022043f841) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd159b244)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e88c)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x134838))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12689c)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x4e01c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb956b236)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e635469893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd85a9248)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf37c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023f470881)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5563234)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd4da2246)) (leaf 0x1762cc49833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba24c)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x72064)) (.fork (leaf 0x1422644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de344678cb)) (.fork (leaf 0xea1a432845) (leaf 0x130830))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ee1dc33837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1b432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e434859) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xced96242)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c631c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2102202402803004)) (.fork (leaf 0x1722844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x14227c4c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744680d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ba1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x20238460881)) (.fork (leaf 0x1ae2644b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6d66234)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0xd219c23827) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc758723e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x14227c4e89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd259d338)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c821) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d439835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227448821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdf5b736c)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x5702e)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbbd702de)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63d479873)) (.fork (leaf 0x19623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc33857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb0d5a2b2)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744a88d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd0d9a244)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e80c)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10e615428))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12681c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4688b1)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd7da8248)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x17626c4581b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394568a5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x109159) (leaf 0xe35bf24e)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb4d62234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x15222414809)) (.fork (leaf 0x1762744d81b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101a1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe05b9370)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x202304588a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1121cb)) (.fork (leaf 0xda1a432845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x112a23)) (.fork (leaf 0x16625449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc6d8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1d432845) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122814)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc0d7a2f2)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e634c59873)) (.fork (leaf 0x10f18d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb7d68236)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce18c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x124818)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc7d8830e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee35c63857)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11a804)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234467851)) (.fork (leaf 0xee1a433863) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239464869)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123816)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1111c5)) (.fork (leaf 0xe619c32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc4581300)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8b1)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5d03a)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfa1742d855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x110a1f)) (.fork (leaf 0x1aa25449815) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb1d5c2b6)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x390360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744a81d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a472869)) (.fork (leaf 0x2022043e841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c244)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc2d7e23c)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdedb624c)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb9d6c236)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1942a845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd8daa248)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e470881)) (.fork (leaf 0x10f195) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5d64234)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc658523e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3646b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10c145) (leaf 0x1be35c4f897)) (.fork (leaf 0x1662ac51883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7506a)) (.fork (leaf 0x1722644a889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844f899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15a2744688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2844e895) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcdd94242)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda651981890a2e07921b3ca3513ee1efa1b2c9e513950d261e483c5038907a60f48a32868f29044e88b0713990cb6234856f0a710c36478830c863724c44968a4c862b10541fe831386f20dec0e0430d91ea0742185ca330eaa11a428c84e8861315c429c43078a720c161ba837303810c0e51a826b1526099a180c46312c628f20ccca3b1196066446742fd85fa10840e082cb063d0bfe1b1835f03810bf62108093812603ca17dc36906ce070217cc33d0686071217bced71dcd08be1178d3085c708bc69742dd845e34b216dc22f1a550b1e1178d28841f083c62242c1841e310a15fc20f18810af61078c3e8577083c61e418d831a30da15cc18d18690ade0c68c32856b063461842b3831a30ba114c22918310ac61148c16855f08a460a42ad8452304a154c22918210a9e0058c08854b09245d842a184922eba14fc24917590a761248baa8527046c5c7424384862dfa145c24316f909161228b7084b309145b7423596c2096411a8b52850b09645a74281944e187213eca2505b9017e514805e84f70b6c4298a3c84f310341fe425794661d6c56c8758848f0dbc0e042419472145411dc2f3066108de36286c7149908be69280011a4d07960f28a3280a70c7c0298326817318cc05c8a34845330340f08c0e831b30ac616818b83161bf40c68a348317062c519421398362a2c60e420f9872079c61d411d97f22fdc5428bcc8017002c5f98be0801709e408e8249176608e45d28247172a090c5c28229042608bc11b823b041e002c7728ee31629002e0058b22841f083c598423b84762cea11bc237169108be1178b588427084c5b4422984822dda08ec2490472046c1218245178e2f245db8bb117422e8c5cc8b9116fe2dc412b823504522d445a98b4d1682047459f425796c22d7412b4279849208e408d8bdd17be2f3412d8bc317622e8c5c78b8714de2e2212dcbcd176a29fc5db425984b22cf40eb8b3e84b308a45a042578d4a28ba124cba703c62ea211cc11b048e2e4a08dc24904ae08e411a822916c62d945ae8b5116a62d345a0811b167d095e1228b728493090c5c04247848e09141208b74848f090c5c1424596d6000c5b6424396f2077c5bd4241842608e45b34213845e084c5ab422f846e08bc5a34237847608dc59c423b847609047718ee1162509060058b208477083c5974239842608d45aa4213845e084c5a2422f846e08bc59b4237846e08e47708edf162108e60058b1e846f083c5964235842608a45a14213845e084c59a422f845e08d476f8edd161d08d60058b1c845f083c595422984262ccc114822f1db63b64585422f80162c62114c20f164d084e10982291dba3b6c586422980162c6a109cb29041f28a4592400b944a2c5a004c00915a2002a105c009159e002a102c009159a002a0fcc0091596002a0fac0091586002a003c0091552002a002c00514ba001a0f3c00514b6001a0f1c00514b2001a001c00514ae001a000c00114aa000a0f0c00114a6000a0efc00114a2000a0ebc001149e000a0e8ca2b144e29220e2ca29144a291a0e1ca27145629120e0ca251452290a0dfca15001506f64ff800a837727f400541b99356002a0dbc9a7001506a64ad800a834b255c00541a190e2001a0cfc86f000d06764368006833721ac003419990d2001a0cbc867000d065643280068327218c0034191908e000a0c7c845000505ee41f800282bf20ec005415d9072002a0adc703000d0566380800682af1bfc00341558dba000a0a9c645000d05063218006827f1904003413d8c76001a09dc639000d04e631b8006826f17fc00141358bfa000a099c5fb000504c62fa8006825f17cc003412d8be2001a095c5ed000d04a62f58006824f179c00341258bca001a091c5b7000504862da8002823f16cc001411d8b62000a08dc5af0005046600385ad0009045e00385ab0009045600385a90009044e00385a70009044600385a50009043e00385a30009043600185a10001042e001859f00010426001859d0001041e001859b0001041600185990001040e0018597000104062c4800881ff160c00440ef88a60022076c44d00110386184800481bf0c1c00240d7860a001206ac3030009034e180800481a30bfc00240cd85fa0012065c2fb0009032617c8004818f0bdc00240c585820002061c2bb0001030615c8000817f0adc00040bd8562002205dc2af001102de1568008816b068400240b1833e0012057c19d000902ae0cd80048153066400240a5832e0012051c195000902860c98004811f06440024089831e0012043c15d000102160ac80008107055c000408182a6000203fc0cd000901f6065800480f703240024079818e001203bc0c5000901d6061800480e703040024071817e0012037c0bd000901b605d800480d702240004069810e0002033c0830001018e040800080c301fc000405b80fa000202cc0790009015e03b800480a701cc002405180e20012026c06f0009012e0368004808b01ac002404380d20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x162a122c2af053e3004601811d17c22f9c5e88245176a03745db429f853e2f82302ca370fe22bcc3fa41c9839228c20c6c57903120632300cc7d0ece31fa2ffc35706920e6a2fec461038117ee47f8907149917e602b81c48bef139c51f45b58b6a2d7a14fc29f17d50f761ee8eaa8beb0f7475445b18b622e2a2d5c5ab173517ce0d581ad048d016601e80590641157e1398271038a0b4c2af83268be31d4c51945a784a22a3412a43459b2a0d146cb436383be0d8c2d345ef999a1f3466745ed9bce23dc6f445eb999a1f3c66745e99466175c4d084a081a30c7c06883208bcf28cc41385cb0eb517963b9821503a200140e245e39a16092468445e199b633746668ccf19822a9c65c45df920229322eec7bf1469176e1fd8a7d0809172641387ee8b8f19943f745c585e612d22e1c32714c20c8a2dec3130a8916ee51a8579015a09822dcc5db145d16de51f846d0ad7145c26f43f189662ad425841ed83da28ca1b3c35708010cd651e82d70aba122a153c8f311de293207dc0fb14c203da150c57904c10a4e51a826f04d1096e51a863106cd092651b882f145d08e631886a684530fc452042138bae1764107c33514710636291856a82ef075c2dd417582ea05dc518411b878e0f0c525400b842616dc107818d048630a411482a10526002c08d823904923024605825b054e2ed45fb8b8701c50a9e5c78ba3054e2edc5fc8b990d4228ba153cbb1173e2ebc5e28bd917c22fba149c293177e0a9c08e8bd485430a9c08e82a117b22fc40058c0a8b6f06bc629421398ce31942db8c550426315a2dbc243184a0ae416082b1835e3142121c2b10b6e0a7c5f8824305422f6a2dbcc07053e2fac5f0429f84862f5c5ea825b048b08d45dd4243846a0a4c5e04235853e16dc2dc8243048a16d411a45b98b622e322dbc5ab173916d62da8a2f16b6176c5ae45b5947216d45178b5d0bb22d6a2daca3316ba01745ad40079a2e001c68c45539aa200146a9454f945e386c20d8e1c8a1314242a78a3d1cf6267c73e4509946239ec2848e7c8a9f39ec2518e7c87bb0f7475385531d490f7651e83dd1d4e153c75243dd87ba29022d9cec704163b22152cecf00123b42150c293178a0a942d5823917410a4e15085b30b620a4a2d9c5ab173d16c65c3809f171106be62381af188e28dc38b8c48835f28c462481af147d16be6a282f51a8509861308a348b5b05fc0f981ec851333341448cce8b572e5c05c8b988b53363c6d18da51b2a365c6c48ab71afd169e04a808a8b4b07440f181c48b470bb416145a18a9e26c42a1459f80020b34161459d915a182c3014197947a28e44288987032e067c443459b831602e43dd8260826328cc3aa8157026207422ccca3b0b2e2c0c4684597919228ea0abca330942055c3aa459586aa0d3c0e24593946620c437d84a0898f28d42638591815a0712265ca350302132a2c7cde71bd20f2c4848a3a8b1b08540e345899482272458189d0848f0dac123426b84d628d22c2ca3f0a2a13a22a7c54f0b07154c51e4581945e19942bac8270d4d15ae17984aa8ad31cec51844d7947a00144cb84d68acb1c5c51b455393c6154c520455f84de09c413a81c50696148452545558432086c0e0453f89de13ec525453d947e13fc0d584e08a6329c4129452f9462069c295ca3102da07cc0e7452984e205b412a452781ee03f4405803f146114962ab827504a11486277834d064d144610d808a82cb09c410c816504a912ee25d84bd0389140e23b8475038113e651c8339083628ba276ca3b119e2bf446844dd945e1aac09c86a689ab0be419044d3919628ea268c97f1479132e1388268898f098413380a1098b09cc0e244c19016203c21084bf813a03ca254c905121607420d4c15f03522932252c24f14da094a251c4f9147d0e260b7838889431d44519449f896a2a44257449d83ce12f40b7820d03450f5e2b883d686030c04270449b8eee1dec5264499811e07121bec8bd06f9124e51b880b09250f767528ea707ba279c51d4497946e20943c887f4892b202c3f84493946e1c3c32688270799123e2ae839083d72a3c0f54333866628e2244cc83193112066668277199d11ce4a6892a88e32b5c3584467946e1c3c3fc40bb816e02ec1254465947e11a4231c515088d114e4698a3a88a328fc234844f8a2e111a226c7130dd21b8a225ca3f09be2b1427143e5947e14541f2444789be28fa222ce8f03f23a421e5cde7079637a2221c9cd15f6274a05cc0b9145d11066dc8dce83eb389c0fa8e28883f3ac420f443d86da0fea21dc4690a7110de55e85408863117429d442d9472147c1994205840a3aea20fc2051d71106e4aa844314710fc62a18aa10a710f9e3568ad50d5d0f9622a84de875725542eb83aa87c7192c30143e18ec21d9452643df9cc212fc73143dd9d4a157c75343db934a137a1ebc21d0a89081675a82051d6d0eae1d58a2e87a31e6c3cc81c2871f22e41c743cd8fe62bec3fc43ab8d4e2b8c35443a98f2e1e540e1439f957e0ff21c7c8b7038507be0f78a32871b1d4457787528713123c5578490834306840e8438586ae100a1c1c4b1156a12ca1c0c7250e5e095a1bfc8270fe50df645d81c286f728e419b8ab306650cde19b8a3886f31e44520417782ee1bd451e43758a7a29021b9ca3d0916124c05584bb0389) (ReplayFast.packedGroup 6 0xe423a9c2d70a0a0c7a288c0b3012214423a8c035036600ba3a6c8610a2e11b436e474b92be25840e14423926a108c51d47499bea37dc1e58ddb1b7a371a375ca370e1e200c31b46e3946e1c6c33482ae8dbf13d451f84550b091b762bc818709551b6e7218e5285bb38dc70982dc8daf37b46ff42b7856e377236acdc31bb91b4e6e18dd68da3366c6d846cf9ade36122d7cd6f1b150b1e16385ae8d8f334c67445a58b4a32f2362cca719791aee6538cc285770aec64c41af835e31d235ccc5b18e919ae0d78c6e8bcb316c63745e38aa61b7c6f74553856e1b746ec42b7856e1b5c6e242b7853a1b546d9429d800e1b4c6ce4007800e178c6c340078aa60a7415b80071a75154e2a98d70853b179414e86d11a0117962da86cf19d516d62d986c719a916ce2d286c5197d16962d286bb1951169615d86b919350aee15982bb19090ace0d782b318e10aa638d866b0b9228ba0d7c2a9035e31721aac3551126226c1a785a48a131db410685e4889b28dc38d88270cc21fba224c1e112c21e6422642ab941e1b6a032c2ab00c90fae22483ea846b08d43754285846a2f9c14285b317fd0aa611a82a90a122fa21eec5b507b9111622286e28e8716d437147419cbe39ba39fce5d1cdd1cf672f8e6c8e77397473647399c7a393a39bce3d1c991cd6705854e8e4b37946fd47239bc637ea38fcde51bf11c5e6f18df88e1736e46e847099b22369a383cd931b4d1c166c98da88e070b6c6bd422f99ea08ba380ccf7045d1bfe6658cde8dfb332466f46f599963382378cca11965002e0058c908ddb002c64746eb97ce0aa211ac6eb046a2ef2375cbb917a50a9675f82a485833af415242b99d7e3b0a158cebd1d85090e1218c788517090c63b400b8486002c63d42458516317a121c6eb05620b0415c82450486309a375c28b18c51b9e1458c60854b3b0415242059d6608121eecea307b91b8e75083dc8beb3a7c2fa46e19d3a17d2222ce79088916d673b84448b6339d42da45ab9ce616c22a7ce190b550b8e70b82e283eb38540fa854f1c4107d60fa8e2c8dbf375436ecdc10daf36bc36acd990da7360c2f1c5531ad90b6e6a082da857f34fc15f42bd9a7a0af22d7cd39056d154e00385e30aa634dc2d78d468aa7154c6aa45e39abe3582117cd07045d0ad668282b4855b340c15642c799fe0a72003c6d1058e001c67e85e31a19001e0038d1a8da3339c367ccd10d8f32ec362cca50d77325c35ccc81057731b4159c1af18b10aa65fe8284835f16cc0d782bb0566307c5fd82a8835f06bc62545b397ca14265dc8bce84b32d3412c42f796960962152c2f7054a16cc76642a5854a3b5217bc2f70a1216cc7654509854a3b4a222c4451d1a14247414445888a3a5a2dac5b51d16142474045b5888a3a522d8c5b11d12142473f45b1888a3a4a2d5c5ab0a9e38922d5c1f51c610b8e171854f1c450b8e0fa8e2e85bb0b742a78e1e85bb07d471542db85b60b742d78d4e85bb154c6ae42db9abe35a215fc2bf05b616bc6a642db8aa6356a15fcd5f1acd0af615e82bf0b5e352a15fc5531ab10af66af8d64856f0adc15e85af1a910af62a98d56856f357c6b1422f845e0adc2f18d14856f001c69142b585c60ad42f18d12856b001c69042ad85ba0ab42f18d10855b001c68f429d85b60a742f18d0e853b001c68e428b85160afc1228c23056d0a2e0d78c4e850b0a1415e82b5055a3082142c1af1899096614e85ab0b620a2c12c82850b691ade74285191d0d1ad670884171c1d106e20d8a2e860f29042b683068c0f29042b8830682c307840d8818302c1177e6f38de90b1e177a301c1df0c0e180a045c1df0122022a359ca37104e171a358c56d0b89168e00085a28c9728dc50685c68b3b077c325859c8a6309c40b685310a5114460ef8510871328f425e838885870004166845905851abe4a78a2e87c7077c1f143ab875628ba1bbca4106ee0c222c3ca4113c2257c4e5432d865a290226fc76d041a2fe45fb86c30bca051a105c4df147d0736209820b09f6161a0e5ca3103962a240e64009906600244d1895314350f361e68a36819f078c06746ad8eaa28ca355c75b146515062a08a408a7314e452045438a862902354c7c514691a9e3e08a348d4b1f0c51a46a18eae28ca34ec75914651a6e3a08a3087230e4451d46998002212234bc1f913591a564c08a3c8d230014439468f910a28e2345c20b0b0d1a163fa8a368cff1fc451b467b919a28ea33cc001058519d64678a3a8ce7221c51c4671911228e2245c48b147919be0f0816087270e4c51d4395872a28ea1ccc39914750e5e1cb8a3a8cdb077c045402f83ae00ba246c48d147912462488a3c8347079c0d1465b839628c20e3c1c71461073e0e78a3089cf139c51f44e189c228fa272c4e5147d138e2718a3e8cab0784371426584ca28d2133c2671469098e1318a3484d309a451a465389d228fa324c9851479191e39e8a308c8b1cdc51846438e7e28c2320c739146118fe4c38a3c86730ce451c4331866228e231ec9cd148118ee4e88a408c73272452046378fee28da31ac97d147918ce4e98a408c5f273c52046239396290229dc53b148118863568a2e8c3b077c301461b8d6228ba30cc6a7145d184e3578a2e8c231aa4517460f8ff228da304c6ab145d162e3f98a36855f1fbc51b429f8012))) (q (ReplayFast.packedGroup 6 0x9340548250927b0b44193493b831612ba49cc5d70c111e261ac82f10f111fce07081c48b73209c3f944319482152c218405d80ba16e451c4937947a13d419a493580f601d4125492f823a2f82053c54d014d24b617f864286ff19941bf48b183ce0742023ca3b008e19ea40fca370cb2283430247358c9a183a17bc2f7103d0f7617b83dc8d6b1ad439a42dd91621ad416e45ab85ee16aa0fac6b503e91b9e35b86e6858f20ac16342bd90560af215fc82b057d1c0e415870285171adc14542458d6e09120d7c2590d6e06ba121c6b70485001e35b882b04b2001a2d2c6b704b216922d9c6b704b216ca2a9c25910561adc2a9429d84b21adc415829d1b6119ae12c86b70cd516d612c86b70b6a33a215dc6b704b20aea159c6b704b20aca08ec6b704b20472378c00b0de10ade35b882b04b20ada3a1c2f70e85111617b84448b630bdc2d8473991621ce239bc8b10e6d0b8e35a82e28a9f1ad4706854e925322c471c4927916238ea490c1870cdd246e0e0824705e20ed2489ca3d038a12ec16a848c80a3072402881ce8b93172451b4909882a0132483c18904d123fe2408cda900310cc1fd469b915622b40e1456994621a6c575856886ab36541aa8d968f3b1e3c3ce880091fb28fc28f81b3088d23ee20a803501e5185e499861687ab33341438cce879f0f3c1ea8a4a91f30d0c47bc03b064923ce520879113ee18e2478c79114690d9e208836691df2fe435e8bf690b328ec6df83cb10b1239e0ba86f304a91fbe51b8791146e125c4128af10fdd239651988270d55237e3a586ed0385236e7358e511ca9236673084251cc5235612c86b70566122415d860118d5234e2708ac709c50d06190833f867e0d0452548d185f2233e1748338919b027404f84d281f303d453680f8919728fc27f81a709c9232604b827304a9231e01f8421097d21162ae8844918728dc2c586370cc20f42460ca39068a368a1c2c4110709219e17b8e5b10ce1d0422285b1117f0814370841f115d08d6412878f0469229620a839f873e0ffa376ca3d13be213c268400b8d6e1bb445f8c691172229400548bf8516002a45cc1fb18a922c651f8e3308de38d235bcc1b02ea307217bc6b7147d096612c804105ed22be76282a4914b0914121461d8cbe18ac30e48a38a2a13aa44fc60118ad227617988998a2a12aa44bca31006613dc44ac173039110964cc899703a1107620e84251495223e05c86310771223620d894b077d222e02a8a2f129a28e2331c65f0cc6070a444c033005d049e093812d0c21221e31081250c3122164fb857b077d1f2e51a86250f95185e30b84d2808f2b6c22940318062011c01748838a2e13aa1f1c62b07c5128e2518a3c90f70bbc33c4879806e00ba1c6c38d14651b0625d83828d7f1b0435f8a4c90e710cc2ed487194661d7c37c86aa90df12ac25982eb01620712436ca330ebe1be412b486b8a3219c2053c56f0a890236053808c90d31d7c0e8486787be39a2432c5590d15211604e8844841331f41048c7e90c705fc25e838290c333343e88cce90b7180463585e490b3371c142cddb1be108d631585dc823b08d408e828490af367c42acd731b111dd663e877518fd214e73089991cc5013607b804d01e507ee63e81fb18fd21366f383d91bd1212e2578ab3096521267228e54908f328c655484582e60932421c54d0a891f4e66687d3199d12a66f384a91bd121060b9849082b31a940ac85dc827f114c09f84d2907f0bc4255483d98fa1db463f481b8002070225cc4b9103517c62eb8a2e87b728cc3af86ab0be215941ed483b97f22fdc41cc147029a071241bc6550385127e178849e906b0744186885d11d920ce2b28a30905f377c6fa408d811a19b2415cd3304f634d2414c5150ca5190e20883fc82571904095864290433964734481f8e8616c410286e10562107c160481b896e292a40cccab19811e5e3cb8a3e8f971f2c3524817945e253c51786310bae186240ac61b15be1822409c5510a75160e316861c8ac315842c1425f9132225c526425d84ba097c0f248118f8e0ed2403c80308cd200629c857114690b6606c80db038109ee13d82d914751fee27f803f063d1fe61328a8f04cd1fde0e187d702ed1fd62b6857b0c711fce401870f0ff51fc651d82d5078a0e623f6c0b90c311fae0d3844e8fcf29042b88228829f05440a78a4a8fbf1c7415747dd855e2bc434247db946213fc0b987db035a07223edca3109fe05cc16687c903911f6651a827102fa07aa3ebc71b0e32070a3e7c79714661f3638e84e08f9306ac0e047c7817218623e2c84d10b21a623b2ca3313421d9435647c38d1e19c40c981308f83114451947bf8e2a1c4c0e1445b88b611640e047b7806612fa3dac249017218623d7c0d90eed14461b780d90a211eae1908aad06491e9e51a8273015a099209dc13b028218820cdc649033613423d2c4f50f2d080e14a8a4a83fb07f410183488f4711bc22a8469147a278431147a184921a123cfca3103ee00f40e541eb946a09a453c826a83d328cc0f581e88ea3036c3a8479789c22a6432945fd88be17f225fc28f097d1e2e40e87ff07991e2616586788f0f0bc433c477b904a28d2113c227044a07023bbc28f012203ca3b0c2cf0cf11d6e12482ae85330a643424759838e2a540e4475783e607dc0e24755813a) (q (ReplayFast.packedGroup 6 0xdce1e9890511610b5651e81c505aa0dca302ca37100a18122cacd950b2a365a540c2ad19ae33b2380cd95141e365a30bc617147507d649381f50d6e20ac12c85e31c090ab649382ac858f249c16342b5924e0ad2353c9270e0108be493822e800f249c003429d924e0a72327c64f0d4d22c645881c494ff13d451f486b8a2a21aa338c05d00aa222c3384a7b947225343e14a77946e1c643594a75947e11a42724a73947e115427b84e480e70efc03983b494e315b42bd863a8897147c22545a99b1e16a21b2ca41114e0d92248ca3d02e212f42484a6f8bda374a423ccdb0bc217bc423424d8aba0932536c56113c20932266c4cd099e0712237c46f147d274e519887713a51de663e877918fd29a651985d7104e055a44dcd951136365a4bac48119ad1e2e51f870f14ba1e2a418c4cf12e9205e40b8831145d20a62a4868a900f1df451b882312a62ba44034465947e20a454b846494cf1ffc4068a4c90ff173c3b186ac826321fc0984a6588461fea531c00503a116e650687850b7125d6266897494c3226428a8a5f814612d2524c62d0c311c3608281090e1a1ba437d8a4894bb13fc5184a5b831225ea52cc27504de292a4b4c18112d1295e0c5826894ab0dc431c4a5383d609c4263492799f60a5c67c4243924e090c5288c728487090c6454a5198fa31fc6358a9d18d1293e6d683711b5529263a58836948f0d843214a458f9a28da521c56113be0e52361c6c30d920742516c64d145d14b62b0852d0c75248610c846d124128ae54f824a945318c44434397946e208c38e82ae8197031c0658396944f038406a83968127070416c809285cb0b9433c4a2589ea0b3418f482988d220a2434c65d0cc2070a03ac92507f901c603a886900e2033a511c40d05ae014a510cc570d7228c46438c8903f631a42f24a1f937e28766f88df30bda374c369405d80ba28ba50dc09d049928662098a4a9427094c5388254840f229c50941ff83fe081c1a44a17999a0a0c667439994760e5c5388398942b106c1204a1393be1ce237fc825055d1bd637f86f5199a333c6628cb9154e32da408c41b129a0ed41768a388e7329043118af90c6514fe1b58800868314fc1a047378ae2204235ac6b50e71153e2a78738857b153c39b42ad855a0af2145c28b1915249e1218c8c8e73249c39c4a11924e392a16dc1f51bda381215fc2bf10560b6c6be4929857e35e23b8c2bf1aed07d60fa892885c73824171476f879628ec25487710ede177a46fc8df14791d5651d855d0ea925ce2b089728e6b28dc4138734934b28fc4d284550ca522d621984028f831c3c2b287c08fd71fac51f47cf900e28da3c5c7cf147d1d863c58a3688b3116417887608f4b1e9451f44e98a3213a23c4c46b0f11160e45a8582941f224c2ca889b116108d611a8a348b3f11641b582f10b3d1f763ee8a368193032406f84ac8dbf1b7c51f4281813e0a0213ec27b04f91ae637386b8940728f44ef819a940327dc31749ff88d611b40e049fd8f0a188a4fdca410a0614ea4fcc9df148127b63a5863c93d328fc27a84e093cf381c171457d8afa18ca4f1c5d70941274e2ea87c293a3228452049cf867e0c9a4e6c12d024a1aaa2ecc6b50e6d0aee15982bb091207ec634405d80ba1764519407180da01c412840fb812e03ea4e5c87510ee1e324e4cdf1137f24a470181f4931f263c731449b98fa126c63f47f98ff228d2434c07900fe094203ac07500f609423c7c76310d11e363c7878d0385236e010801f107522be71f8e451cb61d043a18205115e107c37088db0b6126f64128a2e86230c446ca49bb9b2a2adc6cb46d78dae0b724daca370e1e208c31b4541948214ec5608540936328e44a685d70ce124ce517894d0c311a9e4a68933125512e651b82af15ca18da0a5c6a515da1a9a0a2c4b9028a052c25d49ad81ae07124d5ca35196e17bc460ccc119ad16a62d488c08b5b16b4519461793ca185a262c271098926a601f828f01e1269e1b0899d8aa21512066c4ab019a12ca3dbc41101b61eda3eaca3d0dde13422f5cccd199e17ac3ea8a4c932700d418f4991946e28340e183d10cce0aba2f0ccdd0bc232dc660420f9472083c558833287cf0f9c517471188d61e1a194c2cb065116fe2ea87110b7e05da430c8610fa607424c6c29706ff0dfc51b432386462aac190498789ea13522afc4f50abd01660688059038926167038e5905c6260e4938e48930328c40d5896c92e7277c4b9497f95560e524bec425030e212a4bdc517095525e628b84b28cd319a433381c2820728dc334810289330eec55883b8839f073c028849892e728ec210809d0729125651b87bf0929040e083810312e628da4bbc8250bb91a5634a8a3c92db28c427f896c92eb109400181c492ab255451b455f8f5600ec2af497390061efc33f46958d2a2bac31f497180060f4c0e2496d807e07224b5c70f146106160c284aa92d302ac257496782ce0a3c126496588421fea4a3c03b0842251a4b1c56509c9257651b8785100618124adc2970499203e407880b01e200ea4acc70f06fd255e01d81c492a7254c51b495590461b8a4a9c8230dd5202640188090cb525466bf8da11ad61b3a2c1c65f0b052526079807501e9085663e8c7f041a08540e2494785ae13d418f49438392029432d493f945e182456e86128153) (ReplayFast.packedGroup 6 0x14041854a1588222c624e9c9d3147122a65298a348dff1bfc51b479d8f361e72293c2970a4d20864108a368b8f171c51b485995ea28da421cb0b1461204652a8a40886310c45204807843a2ada2dcc6650b71112e2258a3e8d8f253450a46b7879215e41ab8433015a0bcc1e04207840e2902306c94b1021141e454860c8827141c2094459900e28da1acc35908b1017e02e805e81c31adc42c407f80fe03822c8c8430b210b1e36382c685ef37d46f882f692ef2fe45fb8b35107519e651a863112ed0b8617086789683209444345b58b6a0b1a59fc09b019d0d2e1a584c4967b122435d4b3b8d8a1db42444b399c8a219a363c5a509021b1a59bc5d109410a1614282e29443288456e4ae19b422b8245fc8230971215e42b88be963b2fe45fb8b1d10751bfe43486fe965f2cbc1634b35800a1b0a599c17509a125d64ba8a348b8f20942e34b3194223962597cb110d8d226e6b58a391b020d1457f46e19b2a365c44d86e09377315c5188a3318d607ec58d495195c226ec4a84b2d9b122c824dec9bd165703741574b298b22120466b41c9946200fc0e44a4f948215b4527414982920512149ca3505360a4a1d5c3ab14712c9e67882b4964b39842668e6290431df440286848827104c4104b23807e2bf249ecc8715b9187619e893c8a13142463f460d8c1a1872590cd9f15c12c7e5fc8bf71076241458ec1e70d850d2e1a58a58963717942444b19813a17fa111c221044607023bfc36d10e518763bf861c962f2a7c1314b15891232b2589c82713c52c4624486c48beb0d5c1ddc34907750dce6f38de9109a0dca20fc5f5083d0fae36787010da10fa61f583e8961f35d46c4437392160dca564cac904c92b563628aa6939f376c4d5cd9f117f2b846e34861850e0014430476d98fa31fc10a81e30ed916466568cb71356330456a43bf9bb627221ddc3bf07760b9c2c842ad99da0ab2432c489195a33023f9c3bf00e61fca414c5b1117d10264e7840910c90bb6176867890430a4441442f7857a0b8c39d898310420bda586ca33104621b2212ce61084a398a585c75f0dde191a43fc87f14651ade6e48ddb143a1adc6f84b0790d2070c581c5d302ed168e2d181c0960300d40174427852a109c4144af5904e172457a858a883310643454aff8d9e1b4257ec415063d122e2458a3c81cf039c072831e95e728dc3c889b495df224c42e867284b309642a98dd30bda1b5a576c7d9098d2bae0b5866e95cb365412f8d968cab1e5437d865495c7106c4a585da86130db4184477398d21dcc51948579b0228e46b5834510ad1dce33587728bab17540bb4abd898a09924b8c84d038a0f4e6f383d31bd11dce244889f057505e66f38de9109a25c4254416382f2058a3b6c76d0ee60742490c16712412a262bf856f0c650a1e6668287199d293e1b68228824b049409686ac902729041b08812924f078c0e841a38302068a245c173091522be1ab827887f7091c1fd480186e2229c400482b9466175c2c946e19126074235bc3cb1b79168e18285a28bc71b8420f448b8ac2277c24542dd86da21ca15dcabd15120aea0faca4f157a2a240fa4259949e2a2455e892705ba20ac12c86b70bc637fa2f0c5e1115d219e2f0886691ab2af454488d485ef178417b46d1949e1b42385ca4f0e1511065278440835f2a240d745a595122af42d245b395122af42d94553949e2af454489270aa519ae544866a8b6b2a2455e85b485672a24159411d95120472244cabd09111bc655e86f080172af40058ca119690ade5278abd1512249c15b42058bc2081220fc5e1083d2b865278db495bf2af464f4add957a327256dca4f1b6d2b662048a4b0852101234ec18b0d3911c62388620954707cc0e945439482150c551853a939f10244e7429d882a1fea003cabd149e2a2400386d1157e0a7245fc5e1088a22fa3dac481196d1dee10e877b055d109626681e30849132e51a8181146a09c426587b504c92b5e520822904420c1256accd919461b12569c34914752b464ef809d14752b3e26684ac959b15e452d4acb8bae13743e1427f84fe292a564c18b094127f652089e113f92b1e20d894b076d072628281c8849b05ac1264a558c5e2c2452a4ac5945e253449c40e181c202d40e24ac380fa015c4d64ac189ba29ea0b1c1630cdd23c62b6857911e2290255fcd7f137636022f0cead0af63aba0ffccc70bc107f60fe81ff02350a1e143828303892af6649821f192923fe51f84ff0f2d1e4e51a8cb9198a23fa10fca370f26087c51a4abb807a0c8255cc41b0bb52ade2b88782956b209c5174ab3807a1352558c5fd09c12abe4c18e58955721d443b81c2932710844c947c9835a1f22554c53115412a9e36382c6930f071401d89868caf0b5c19345bf8cae21dc2df4aa58da61b5a550c4c5038a026c12a4a9d877a29e41df4a999946120465588c0952305cc546c28f11911b2e5fc8bf70d9a1b2c5264a878cb22a1a545c16b02c109ae262826a925f24bc544cbb501ba2eda421ccad198225d22a5c7711b1910c62a5845d08622a8c2a14841947a13dc420478388ba0db442147818f021e0c0e145979476165c580867a950f202c2c54a8589fe138a541c09f013a19ea50cc17502e61342215c1b103660c4a205c42b08160ffa458c1ad03560c4a30bc27b05ae185a204c4091431)))) (q (q (ReplayFast.packedGroup 6 0x31c4464ba58e3a13925d1c1a70fbe28ca5d0ca370fae1aca465c517119525fe14784c500e205b4252437586ea29021c9ca3b12fe0e4a5c6c6e7146631ac6398b8c908f32ac3c98cc7108d08063b3820114652e7614b821f0cfd2e6602e85d704810e6e16b839a96fb28dc24983171465068e0e284c503452dce21982f300e50b261648710967311b423582d8959b0bc42358acc923715e42888921123522fe3eb88be95cf290450688a70c452a8e288866c8b6b32e42da4841947a115425d8840912f19743ee466d8bfa2e7217bc2db1671085652a871f05ed025604a866c841331f463f8215146218045198209173122563c886388fb3225451845e194620a3c44b4565994628d465c848115a914ee72885e089e703741e644c7942e25da1bac56f06e912360b884bd0919112e52089df0ac90c5e0c68a2e85cf1f6417384c6854328d40c482a0831b0c5c22a818d08950a9627982950549112e22581f114822b9c3f78a34889728bc18b853b089515963a586228a7706c40d986650866091c2ed41f1862e112c0d881b3060a0c5c2b2854d043e117429d8791100e28d2051c0b1014607c22b2ca2f062e2b9c3bf85650b8e201c51a45c390162dca1a1cb7f09ea170c1a1833d00e122d610f8494862f0c5c5174419834e13fc01f828f02da2a8a18bc8b508de28f418b8ae7082a106451a846d08d62df220cc207083122d651e8317116a063451a48b5882a290457384190cca1fba20cca4108321fbc1b880dd11691ed614787b485cf0cf41734b9f88821c5a18bc31708ea11dc5cf4317862e10cc1b68415080e0bb406c8b82973f10cc1b68b908a7f004c00b84771705106652087ef0a7e198420c4b8b85b20ff2173c2e70671216e42d892e95cf2e7c5d080c517162904506846d15cd256e14b895a97432e7c28f88fd088e06c41234b9f97162904506887297172e7c5068b8a973f0db44394535883610121b2ca410f0a28341b24317862e14d40618a3508da2df229ac53514821e4418b846f08aa28f44ef8b9f0a6a290418b846d018628345734b9f96ee188a573c2d9114901c6262807103890c5e0c683169517086454546118c262b9c3084b9d838215545454b7d8a222df40e0453f8cba1fba18bc51f170a0c5a20cca4113be106218bca2f0a6a28d45208791104a192c29a8317146a29043c889bd10e614fc1b78b82862f14d4520851f141a23f42238653086606c4123831708092e6e2aa81ea940329043c88a008c9f2aac3274979831225e25ccc201038928ae06a8a2a930f09c413989869457031c25649cf937e273c6f8495b9456256a539c1a714e5100e16c8402972f13144734b958156092a5c9c80b0c9a0f325c8c2d9082a101a2b2c56508952e3e3be88250c1d22a60d988a8971b216c45c893c8b6339c42d8498f931e39825c5c469149d14d62348535149d10e621c83fe80e3025c0384a858ada227236cc14d0db1150602e820e847b017430c4183834e2a120b0ca35043a1504303818302c208f40f54b89852e202c0794907946a15bc483478190061e0433f48c199562304156442789f6109a42dc6b9127a216c5294239904a08e25c3c99f0ca52dfe1388b7e970b15942234b838a3e23f4454844697031cbc39484d0898f131c0278343041d22a60d881c08a6b105445480c30a6a11dc16c8433080d22a63bf8a0d16fa147c223865303620c3c51786650fde28d410e8571086614440e080bf058a0cec02781db03ba22a25bfc17109492df602a875096f711743294b798f0a200c5ba4b77914e0dc44394b758cfe2b9c31b4b738cb219fa5b8ccd705692dbe3c381c095b71dc456d4b6d8d7a03f25b2c92f16c92dae01f841501e92da631886a48a33146451f4b6780822c0a1d4cda30e15096e55385ef069505561d4815504b516961a585a50bde2a9a5b2c6b912792d8e518828f12d92d863e983d50a112ca6411829716522ba431b4b5f8f7218625aec10f09512d6e20a88b4965b28e46c083451659122e4ef848a912b0a3c44a4ab1914a036406d8ab08be3117c27045598be224ca20cc74b0e710a962ac8418840b08141524ad7946e201432c8ad696b3087c3c2853896af15844f2854296ab18ac30c4b53843a269a5a8c5d709b92d3e41387190fae21a45244b4d8f921382239c66508e52d2e6f882e2958328e45198a2f104e25345604b379466209c59b4b49925236325a3c03903952d1628185a2906f1f5c41b4b43832a0742490c1ab12410f5e2a8835b07ad2cd62b089df0a812ca614b8ad6963328c451f829c9617250c0e24af58cca28ba160c56113be14ea158c2b105812b5e51b877d1046183a183c56d15ae0c1a56fc12503a11dae5fc86c317ed1da63b4876b14991cd6402873495bb04742f24adb9b1a20a66d18a548f6b00fc20a80f28f2b2fe40a78bf685ef378436a82f68ef7328c65586bb16510d466f08df4842331f41088c7e8697328c2d98aa70f6a16d2144ca5906a20d2a13fcccd199e0a2413f45098a1231f23a0ce611062398a2f0ca110bc239641ef8e690e8220a221ec43308791c362e586ac8e07037410f877a8d4f04343ca870c857f1a9c15f422f845e0afa15cc22f0e05081610282b885630814158470b95b61c2a55bcadb1b99295656d8dca85170a2c56f424384862b7a15accf30569294e6448adc8617) (q (ReplayFast.packedGroup 6 0x2aac51c821f025a0cfc51a8a3f124a245c1fc891f07ee0fcc06e849316fa28cc51d851f0f2e23fc3d288fd088e140451e81b1009e018408f864105b203ac07488f905c22e5a030c21f148228fc51d8797147223f428f8447009e13ec3cd83d10e9600045c18061047a0e420c6cb39147d04b651b870f146628fc0968a3f167104b628b8b84825728dc3e08a3f01b6036428180dd146e07c419f891708120cfc51a821d03e2000c51f892501ba0dec185833f146a07c40018a37147e245c1fc83f301ba04ac14b87e1145e0b9c096818d147221d443b83d10fcd04ae185833f146a07c451b8a3f124a0fe41fb83f3145e0dfc519879711fe140409586e9049e1e74555424f843a28e40c68a3b0fce02744e284f50a0228ec4db8bc10aa209ec599824e86f71f741a98249146615bc28b818906f6241a204ca3d12f628cc517882702590dee06684c4825b28bc51985cb110e02e45178a35043a000c304812d11ca04940c585190ade033455e430b83e228dc51f892501ba200c517885914662edc3cb88ff147a1404379812a83e30cfc51a8a3f100e24440318a3f03e20c2c19f8a3507f2247c51e857116a608a427681531476277c09e837b02f604fa1bdca37124a245c48f80dd0c26048c1e88a3d147e0fe406e83530c0628cc3cb81c30dd2237a185c47508ee0b620f8c33f146a28dc49281f1147221d443b837b07a20d4c51980d906150dee19f8a35043a28fc1fc832c861728fc5668275915211420f8ca3f08d228fc51b81f1062e28ec19f83d7146907c60f8833f146a28fc031892507f2244448f8a3306a609d418589b7178e134a185c21f0a86158440984d283e309ec19f8a35147e018c1fc83f301ba036c06c8a2f0a0607c429f85a283e328cc13d8a37124a17241bf8859043e0a5c1bd81f10812209c281817b085a140c13d8911123e048c08f88f9053a1f9c4db830b03322144549430b83a21e3c185442d87a21f9a204ca3d0a9a0d0a1bdca3b013a2f02185c30b10850cfe51b8a3f00c6249448b83f91222247c06e833f146e249406e87c1146e29043c88bbd0fb90cfe06d80d9137a087c3c889cb15ee27ec5208a390ac215342a88199147a28ec26981f1109e28cc3c681230aea24fc26e88710f6227340e84319912a2902177ca1d05c50b9e5498a3a80c7018c52082e704ea28fa173c063149d09d623b847505b105863b98b1a82671e3c12b4063924a018c5198353026628dc1fc83f70f322aac51c81610b0a28dc51c8a3f0a2a036406d8a390f2228d417983390dba0c3c5b7426b94720c3c18c833906f603c417782e900860b64262808104a9077653683911476020416582d883b728fc27a85a70ca609bc13a89870a361434169840882c328fc59c4063947e2494031821f067e28dc28b8b8501b626f451a8555159a28d2031c33f147e058451d8813124a037403187ef145d018e06c8a3f067e1e5c27d8a3502c228ec06e892500c61f74124809f07f2247c1fb83f303b615842a8862f0afe296c28b81890196111c14f826911520a2426282cb11ed076e51f833f02c228ec04f83f907e60e4416588a90a2e111a031ca3f07f20cfc0998a3702c228ec4098799155628e428f8447036221ec16c404f836228e416582d1061e07042168063009e076c0ee826a847b28e428f8a35147615842ab86330afe08f4173435381ba29fa19fca3f16710a6e3058494847b28d451c8249151e0a6c151833f085a0cdc027823d019602e455e424f947628e41c8824f05a20c3c1a984c4866f28e419b8a6b067121ee165887a891f28ec16b848e94ff28dc55a87dc82c323fc5188a7f10ee21d4492816101b228dc1e88517088e2e144548a37137a2b3451a416187f2249406e80db146e28bc5e58a41049220940b04bcb8fba272c3f38a3494ff2f2c51c497b94fe1e5a46fca3707a228f44ef850111be1d2c0f0844913aa0b640c5857b12f602fc3884bcb8a3e111c51b81a7062e28c25e4c82716552a4e2a8821d0ded20de04e8803052e108440786f7947602741c883950152034c03846e58dee1b9441b44b1896a2a4c2584bc78ade2d4a100cbcd17c228bc24488d518fa31fc3ba820112ed0c9e51c885d0ce6224c1934575945e17443308574978b1e144f0863a829328ec16b8754828b0b2c1c84143828a05240a184ba978713fc1914bc1947615441b08390852728d410e8292808b07b402281e4952b28c414781730fb22a540e3409b81362efe1e48394977b209451748f391e629025ddc21f0f221e142948a3485870bc41614b8d85b223ec0e04a01971a2882135c26b14691e0651b8a0d0f0a040c3c048f394022c244794bb98e962902573c9df15cd2ede51f84f508ba1e5a32bc4f50cad14ee74c853a8fab28e421982408c7f28fc27f87df11a506760ca819d0ce506863ea81a10c7d2ed62b085510c75267e5178869127d128e4cf84a2976728fc28084e08c0b28dc3268604976324f43008a20975f1c7451b4b1b98d228cc5188c550c022c6a52fca5f09550e861d08de6975b0da40f6804510dd2986166834285cb0bcc53042c5858a0b92375ca370f0a1baa5d5c3d504112ea613d8596974f37cc4df4353809e10b21a6c04d06910a26138827305120d341a981c4956713fc00c801b15652e9651b8ba50d652d1e5a381c494370a3c50d488d81a6) (ReplayFast.packedGroup 6 0x1bf415c87e7164e1dc451983171afe36343828441147225343ee881d105a229c74c87bf03d227944ec8ca313ba08ac12f82ad1b2e35cc6d18d8914aa2c846e38de10e4a03846e985650bda18b43678df5039a1b4415e86cd0daa287424d82e31b2e2f8451c894d1afe338c51b853b0bda160c31682db118a07342a986cd163a293442e8673036e1a420fac591173a0b9c15688fb0d3a15946b9809f119a079c36785af0b5216645708a551b8e378439280e11ba60c3447086c9039905c622a85f681c327744ec825f1b2e2c846e38ddb1bee0af44f28bcd17c2179410085650d9e1b443698a1d05c6260c4338e4505b621341048cb913ca2764651856504be1b3c6cb8ae10da21d2436980e1057a0b8c4c188671c8a0b6c0b881f483d3188c237851712c505c66f38b1f1bd103a601b8a3d09ea0b5c4c9840d043628f427a8a230aba0b5c2fe8937046205c42ff4037806e086410d81c10c7e2b3451940378c7e28cc10d8219146e1994506801101d20dc445388bd117628ec01b87bf116a2e7404e8b8c81d31eac10e8a37141a087c31189df0c7e28cc3328a3b0ac218e42bd81b3153e145c0c480e914661994412825d0f7a0174445861881d303a401481e90fba0924131835713be28ec4b9840d074a101a0f4ca33004a28ec20681b3146213fc0f480d10afe1d5a074ca330ea100de51d81b3146213fc01b879f01d20d240f9ca3109fe07cc0e5423385a20c92115ca0115321dec3e98cb881d308cc074822d04560e4a119c23104660e4a3f3cc6b0516280465881ff0f2632b43e9c7ef1375191657886448f6304745f047ab8c7e28cc10d8a9f146e1994506821f08de15e4185818914621f743f7824904c61e7651981890a2e2b3405688a9175918fe51b8a0d043e1acc3878a310cca209c31f44b78a1612dc2584239945e253c11c46b18a2a11a4358443b8ada10ea3c6c1ad10f11dce5178665129a13723acc27b05391cd62fe87a4875710cc1d546f3947e13d45bd46298c5223d447641ef946607b453581ee8d831dd449382088d3b25242fc87aa878b0bac1e283b88cff05fc0e2466f9462069c5b146418e9627f21f8c86b07e1112e52088ab0895184652088a10895180e06e839f0821143e287851d14950d361a683948be307cc0b781d28bbb2904453844a8b87115436040478cf6011c04f80f28b4f02e431882648b4723440e24443831a0d520d0ca3d013e02745688a83088606822d0c06f0ff115fe51d83570135098658b82608aaf0f2c6f84475843e1e1423a453f815a2cfa29cc18b0312177228fc82308cd139e51f851708d2139a286c785100a1e82276ca3f08da111a268c297079912665208469149d123653b837c853f10d414f41e9839600940f44475851e211222fc2f30db9058649781608577235415d8a30889f007c00c8371114e2b4c24c42e1947a124455682e0888728ec0878115061a228433d4437822e04543b58a2e885b12043e98a3488131bbc4cc8988827b054c09e81cc87e7070c2e887f685170a2c63e8243048a315c62a8a9b18fd0ef65948a3686f7091c5b74353956228fa053c21d014d0d0e2348bc6867f22fc51b4333969e28ba098c87d02610c1e1838a408137026c51d430b919628fa176c51714e50b9e5bc8a3685c3123451e42d38b8628da11cc239145d0b065c98a3684d71cd451b4183830628fa127c5f1147d08f652084370a7107c6520863b160a188a0a5c14b146907762218a4083b7118454541cd8c2228ba0ddcb75146d06665d88a008323007400c8208831b008c00f820882f709244128260828b28ec16883c5073104b62b089e115a2259a095ca3b078a0e6406383bc82470d2454e404b8672012c198411f947a05cc282833481df28fc2238a970ca503a63ac8a3081cf15ec2d0408389ea014a040ca3f08be1e92031ca3f0c4611bc231404f947e249448f80dd146e0cfc51a812b148204b402783530cfe28cc40180db01b2018c492804f06a628cc19f8a35159a28fa031c2d9115219b451e80610ac22b4451f88a912b6020c28b844680c328fc311846f089d013e0958a41146e28fc1fc879b0f322aac51c818d01b205140278a2f031a04ac5208a370f321e6c5558a390f0a087c096833f146a28fc0318925122e0fe4488891f07ee0fcc06e837f131a0184040856114c228f44ef8ad101d50206176827b0596134a030ca2f104e036451c8a41146a28fc16c8b8300c228fc2b081cd010205ac1a184a505a6261a040ca3d13be2b444b98a3b0dee02042b082c103b902061288525106e00ec223826f01de146c1a0406180c228e451f817b032218cc26988cd0afe09340b28a3d17021a54073817501022ecc26840e791920be407380850a2a0ccc02e84dd1062212a073c4470cde146434e40618386048c08f85750c12137405c806109ea076c07480e680c314f45178a39146a28fc51e80610b0a145428084471086020446481bb010228e40028199013a059413588f9154106ee0e8878f0006191c4b784d3119a059417c88cf154101864068827146a18cc2bf81bb04f623e4030872f0f1e1ca40cd4061946a23940c5889900c209920ddca3d17021a5435681bb12fa06fc0db8236828b28cc18b8b8314760b2c17640eb828a28ea074c27b1199018617484c4809f28bc51b880b031a04ac52087990f36))) (q (ReplayFast.packedGroup 6 0x16ce2d985b48d9b2fe43668bf68c2f13fc30b45b584b616d2354c0b509490a0e14186a88eb31b5450e474984921f720a2ca3b06ae05121bbc8a706ed1c9e517886916811c9613d829c8e4328fc28b81828e0f290445089f703b91c1621983668e0328c416884ff161518de31b8ae90c1d1b9627b81a70bed1b462408aa68aaf36fc51d86d50aad1b3e5208a370c9a1fba364ca3503122b345cd46c183f628ca29fcb2d12a22c821e4c273079214fa029cacd00a505c628b81708a9b1c742fb43759482153422b821d06e91a8e009800d05fe09e2350c5510d3f11a42a2469d96422b8455f86ce81d703ac51d4691954e1a2e0c8877910c1052651d84210291197e51d80eb04451566517865f0c561562322c0910f69139e3228646881f28fc0d384e68523156c148840f0d1519ee2348a848cf327fc44e467581ba0aba13bc7d104ee28d224acde7120237a21e7c35b092908f6520821d047a11a451f4217842e0f3a075c42101d508ee51c8433047519c64fb8b688cb728ec4ef867083b328c40d3803f09fe060c0ec865a8b3328ec2cc867504f6122a338c75909a518fe01f84ff082a0342316ca3707a22e8230bc7c909c517f65198c690c020b222fac847164d128e25185848bcb29745d245a9962628ca26dc1c9147905860b086c48247048c51d403d807a28c225dc411171512de3828707157e3632258c939145d120e20d894d06da176a23fc92f0bc911f638c859288f719644104417947e13fc272430992ea0ab2164cc7312790a6e517886916aa070a129c415171508560828109021a1e64372420192b228da0dbc519036d073e2ae8b7e808f114c20b80468347011443781ec81eb03d4068869c83331fe456440e58a32145c519870f0d59033e4bc84b1095e062c2ff40838eb219ea029c921038101462bc845501b603645178a370bea28cc41383090286033c029870f0e3a28c427b892102e6091c0e0805105e20b2425d81cf095d014e0678a370bea28cc517882701b60c242fe814317c204743738243001631a4639819919621bd4651884719c62c9c15f88071d320a9453e857908aa0f7c72884f308fe08640c38aeb02d6248444e8a3118aa2c6c51c8d7f0c02124c14d877b0bae2f3451d8dbd055a24a46c687050882020c51b85f5146628bc06d83090bfa11fc10c80cf097605ac53e84f500a628dc517882709e60a9453e845508f611f44ad84a501ca0c8414485130ca5020e25784b305d6146428984db10fe29a43568e7109521d9c0d1801b10760d2c6ba85a91b1235ac041803b06aa1b3c19086d105122c846e482150402094a23fc0db01b2167c0e040cf946e17d45198a2f104e036c18485fd02860a9406c857908aa02b404b8273019e037410c818715d605ac12a871d09a1033e12381c105e21c4425b80cf031611fc519882708aa11f424184b10a32145451c87cd05a511fe125817308fe28c4258870f0bff146428a82d31471050e06e828f12d61342067c2f1012e115441f84af0a2611fc0a1847d0496033c14683ce8bfb28dc06e8a2f0bea28cc41380db06121e143e78a3101b224842cf81c0861328cc413857908aa2904184836d05e21c442a1848308fa1f3435884b1095e28e428c818b05a517d606c80db159a19b22f8ca37104e119a184ca41044e0c222e0c6ad0f661a822ceccc519b5164602587f28b07058456a402993fe00a4120457f86e20d6c40845658ef21b021ebc50307ad048e1ab81228a831c04590453b8f2218ea296c56115a20e42227c0ad089d10fe21f8a4a893728bc3048613017205ea0f1c1e309ba0be42a044958ada267221dc43b148107de165837a807b00f40fb865a891314c427f8ab30c3a0712243ca3f0a2a111a1d2ca35104a18c40ac4393829a03c211eca410ade08f2119c33d046503ae51d809d0aa203aa18fc815145d0c0621985f485ef15ec29641c9946205cc0e442ed94760d241c942e3947228cc2eb8ac085a7278c519429b900602741264263828e0264078425f884200fc3a9425d946a1e4433c423194760d5c3f8422b8f0e11ec24f4201890e39020faca6915bd07a605c81cd945e209c3328558836f03bc4198446825f28ec04c8bbe81d31374304812f03a1038645d88bd146e1efc3c04037946e1e2c359402f882a00dc51e863f01c2086410d802f038218fc5668a3281c328c41768a32809f18b4476402f8c7e28cc51b80e914760c5c5068665043e1f7440e882d114e00dc51e84f5043a06cc01a8321005e1d4402789d90602188a027c931122206cc51c825f0ce214640b8402f806e28f427a80e9147618fc5198a37062e28e401a831f04f603441908dbd1ad6338c2408c6b0516002c3328a0d0fde32e437e82b90f621f9c59387711afe36343828441140206cc4a6821f0fba207441688a71c82087474c892b009e21d401780311ce201740708a370cca28ec4538a0d129a24ac738887504f635ac67187e7164e1dc43ee881d105a1fbc6de8c6b05a6202c30b829b092a08ac269859d0b060ab44ee89d90d46374c6b9825f0d3e16a46c48d970b821c9c3908a5516420dcc62a8c7f1bbe371c38f85e5091237d46ed8565057a37c436782e30da2260c36982f681c303e407080f901a20a3c2f8869c81c331542f2820103ea31ac2f28201179a338c145800b146e199450687ef1972) (q (ReplayFast.packedGroup 6 0x11a42b682288c17182c55349599cc2398c42984cf12ed1de602e85d706d105c627a81708ed322a42db465f8eea1de432f458f821e0dca24ac58f092a1da24a9c98f11322932482c931058d1dbe4828b1d0b651da63b4876e8a1b28b42864505807e14141668afc8537209414d4951818620fa1c2c433070924e666087d112022c5229fc41b0c1105be6ba8d890a7d03d601f8415059a05bc16c80f48127105416580929263045c0118b1c84ef333c13b8ccc8047008c0108594821f043c08886e0822f045c08c86e0925f006400d859480c329045068060925735ac1ae4061948227843c280609253082c59c88a4924f1d2c383488389fe229459c88828dcb28fc28b84550dc9197e5318208844328ec11082fb0cbd24965538b1d0d89241e7308e63131e23644ca86be9197232c5174901831a25da368c47f16221b4247fca0d05cd23f628b846909d7069c275487b946231543ba887a91ef2cf40df48f58d3a371a422cc73108923ce3c28a40863732e418d8a3491db2c843f9435d9ae60d7218dcb150635238658a8b3c86bb1fc41ae4353947e13d41a945ab947e27fc185456b868a2b6a22bca3f08d215aa20fc41f1ce216aa206ca4108ae18bc45e874a865313fc206832888871b145538d6b15fe110c003439b8aba0e6a460c82709611f8e2c4808113a9179e51987630bcd1f8651a8cb909022cba2abc48111810c6e66081bf89022a020decca310dd06562ab89be805b00b451e802708ba293a016c027116a28f40168a37141a1e442e38a2e805b201c51a4027946e22d40138a41141a06cc519837f145d009e51b8a41035a28c40d9802d0056009c008800f03ae003445a88f3043e1e444768a4107a222ec4af88e11476277c0ee8297109e011c3f187e110161ffc4ef88bb109e257c5c688cd12221a640ca87d5121a06f451981bf146626843c341bf863606fc3c348ed947a28d44058297146613d447686df147923b651c81e9082a03d4138818111d923ce0d98a33116a28dc5208a0d0d6628ba476c57904c9238604e8411171112462f68dd31bb50b5624882d491bf28dc332885884cf092441182668c83190452048d58a2e170a2d0c3f91bf9085e03d85a0842331f463f8211042e0822468c8db0411233e3648ca3108d1f9e6b987e6902b283440a47558eaa28ea3acc70f16191a7e51b878504d516be6ba85ae8ac728dc3c287ce8aaf1d642ab45478ac6151c34f48cb904a28a2464c0b5172923163628b1111b6142245fc2d9114922d60da8baf14651e1e51785d70f0e12c2419c833146d1e7e51881a709fe1e7a44cce61132a398a275c4ff09d5225628a8652911729041c788f28dc31b841a28a3890ff0364496445b8d7217f462b4335947a070422d816b066921f6300887b95ba2c42409c28f007e141407a480598d2204a305c56516210d764148805157e362204ac0b306ba02522ccc60b0b31163651884f70b19157e144855e897f104425f46b98d7224f45298a5108fd032e51380cb095921e63be895290e32a9c1048b1090df2cf454082ad10cf1204410475588221d52422c93d11720472421cb1111721b1234bc99b0d2d20de3ee8a309067202c233483194661c6c59b47938fa61e4a350c56f043a1a82416c47f1621208665b8b10903b28fc27f8b4c902b28dc332849685c728bc33282e2823b047449e8a5314a22b72409c77b18e6294c2fe8c5715b920465188c550c022d92360c7d1162a315c30086c118a916d637885b483c7078c51c41af8ef606ba402cda514a91fce6d28ab68e17369438544b7925212da3f8c9291b1d1dc63b884b68fcf1dc46c742b599b20ad2156ccd905590a2e1458cae8fbf0a2c658400b8516002a121c243195d1f4e1218cb08d77090c00542bb85761aea362c2bb0d891f4615d8cac8d7324bc35c46e7925e1b9a08ec11d0d711ece28085190ca507660ec8a3e83ef00540fb479d81661e722d1c5a31471185e30b8a3e87e721a41f942a9855228da372c6e5147d05c60b88a3e88f711ec51b45ff8a2e17fa296cae71481113e459844e88af2f14520444b93be14b2085c10b0895029e22b80a688e311c451747b180ba092430447ab849202e430d421592c20852268c0dd09a1172e2e5831e8f0f13740fa42e385c628ba2facd6b09cd16d637a85f5045d139e2738ce30571139e2da8c57048a090c2738a21023a2f822dac5b504861b9c4974781946a32e424086fc8b6b002c2da8caf0dea338c15c477b823a1b9a0a4ca3b05fe05222dacce30572139c2da877b023a2f823bdca3719461df4500845910461f3c06e88a48e0728d465c84810b391b2651a8cb70bde16722daccb9146a002c24086fc89cf002c65886f48943139c5184081810228ba207c5190a2e128218ec0c914560c72040ca370102271c4e188a7081e0374452440f947e11a420788270fd628ca207ca3f08d216d451f84ff081d16d651987df09c213fc51f42a98e321722040c2a91462271c4e188a7115a22ac1b88a2f146e1efc51f81e1114a109c2ed80d901b62f2459589bd0e060b6421484350a0628cc1248a3501021e5c2b88a3d09de112452c8a56845715b451f879708a208ac45442a9914e28fc34d81d71462271c4e188ad11560dc451b87bf114a176c06c8b2b055226f421484350a0609245198a350f2e109c2778a590d91) (ReplayFast.packedGroup 6 0x1c5a493c6d51182249a433c82f118217b443343eb9b7a0faa438c9e7105e18dc438897a931f32e451a84810bc525ae6bf896b1ad621524c4cd7f161e1a724c3c51d0b29159665c8a3511da159434e479d954e2bfc3ce49838b5e23d24bec1ff14de1c2a1f5c97d022a0faa0b7cd7f02dd25f66de8a3b13922d741f5cd7f07d628e24bdc5af11ea376a4bcc00312e11a766b5869c92eb35ac4ab49739ad623d2433cdbf13550a26262828915751b0645a85c6890b2384433416999461b040ea40f582d2121407a45c7946e28342e3440d801a103239ec6e70e7a116a422c8050ef621122d8ce6b0b611116734844492df39a42d847f19c8e395231dcd750fe1147e738851e8aef39c42bb43dd9ce20f721d4c3a90c751c2e385863a8883110431d471787521c5a4b5c70b0e2d1c7e1d4871e83ff1c2c38f41af835e07fa3f9cb1503fd1a7634e87f292af1a746e4479d96423722360c6c10f39225644a8a2e925324a451f48c5882a2e2a416c8c5105906f636081bc916322c4520449d83021272070c0e1146d210e421816083ef00440fb46c183461b022c1c2bf0e450f5659385b50e45089e65188db07aa160a112c51901dd00b651f822508d228f44f4802d044e0c1416142679482275c4f786328333099c0cc40999afe026451c4953947e13fc3e482288f4b28fc22a87a48acb159416348b7948222dc4af81dc8133026440a41a38346116a49ec01f003605fc46a49378f3e07122c3ca41141a161a416ca3318d620b2175c1c505d612b2499cdd3079620ba0dec1bd03f60752416c1fb105923fe52088ff0c71249e1e58b4a877715e428a82f300960eea483ce3f155d23fe584862e8acb008c08b856487f70bcc025438f88660fea0aaca35116e05541c748f785e6148c25642859ba60f2c14248d387be38fa460c3cb06a10a6e14d8a2e8a3b006428e46919946315465b86c5146a28c4348834a8a3b28d401087a7151e2bb203bc51d00ed21be3d28455147d1d6651e8455126d197e6518a351972120432f46718ce228d232fc759154d10b645a82c0847728d42bc87a6846328e42918055047507566518c550d7232ac51881d505662a041ea8ca310de2a04216865e813728ec1ab855d013608c40e245c78f22171a313cddb125e26aa1cdc2ff07350a9e31383e6809f0a9c027488398d2220c5194871994621341e988c110e11e1e651845b195631a45198a3118ae11fc3c348d180462cea460c277142e05e224ec271093922e64138a2e90cf2dc443382b49163277c493489f8bbe12544d086ac912b22644a989450639220e5188c550c0220b2053c0a7147e13dc458822882df05bc6e3464f914e193a43fc74b0fc521e639c8a348deb391c37a479d8f0e1e7447b889f03a920566b58006901328cc51c8acb145d1f46728873e8f4311a41e7479d837e1e1a1f5c9c9174e21341f586d28f0f32dc6608a3515022d84437445b8dce116a2c3ca411176161a3baca4113ee2284317475b8a820ac207dc0f901f6255a11bc23703a11cf639e86b88eb32c44468884283f31e540fc86ca8e871464259473d91720b22087cddb021e26aa0d1c11d1172068a363ce450d8d1c8e6b5877085b737c416d46db8db6399a37eca110e791bd65088e5a8de3260c39e46c79306396a35dcde11bed18ee6ef87228c6f377c6fb45e38d761bf22ddc6f10df916b635d86f48017002c37a45779d321d0a222ce990889150674c85e28a3f3a6c3a1450d9d36178a24dca0d148111ee3c38a32869b0d3451d44578af62b3a227c907146d09d613a8a3e881b004c43f41f7802e07da1b4ca790f3901de2bb807686cb147c51b417182e228fa18ec8c1145d0aee5438a368543225451f4291902a28da136c7591465098631b8a368437098451a409584360252114c8d3147d085e43c8a3683ab06bc15d41b589fa0a42085c107021506be35c87d0834706bc49e417b88821c7a090c5411b8d01ee03d84c31075038633288250fb902663ba844280c30b5c4c9403d807a25bc51f8acd0452026451d8a2f024211b403081b3036a22a447f887e80c328fc4b7812108aa28f42368469007a08a456688bf01c20182090c96f147e2b3409085111151048651f8517041502664b78a3f159a0264237846908da0d9445f4099807a25bc51f8acd0a2e08a45c28a2f11fe082c0d888be807b28fc5188229007a28340d3888280f720ec264879480ef0a8c14f403d807a28c451f8972807b28c451f851704521e1427f8a2f007a113453b837d0f462e9201ec229147e25bc517802f0cca28c401f84ff12ea27840d381890af2145c3c2803d034e115a01ec0770cca28c401f84ff13c2069c0c485170f0a092428687a10eb60a64404896b007a250c0ea8a3b0d8e108418e81c50132098c078849b0c42085c09087bd081901de02283690b5a01dc02e846f0f4618ec2968a3b08420c740e280ad0b76113c0bd87bd126628e203bc665007e28fc0d3896f031215e428b82290f0a1e740d1817b054209b403d807708f60a6420a80f092eb28f43728a308f03002c3c049078fae172244cc98f113208dc48340e1924603824b7c96f100628fc28b8a35045228bc4128815114a24a40da84f292e7069c441496f947e28c428b818292d71e1445387a3082d259e05c81cc92c729dc1be8640845329041b68a3f1482))))) (q (q (q (ReplayFast.packedGroup 6 0xb451a88230efa1164332894d146200fc27f80e708421d4c5e18a3d0ee6156449f80f5141a08a4173843b116a06ac0d6806881eb108451f8a37007a28cc22c8a3109fe00fc4a686650bae208c3be8605089e0a641cb858710ea098c53a8a0f10d5039e51f8a37007a28cc0168a3508b228c427f8a390bae208c3be8a3b0a0e063451e845501ea28345038a0b134a1f345208b190d5a164c130827b15561ff44d88657037218543e585fb01ce165a034c06901fd03d651a8a37007a28cc22c8a310cca208c3be860505320e5c4b680f51631063651a8a3b0a0e28cc22c8a390bae28fc51b88230efa27ac0c68a0d140e282c1148a41116a11a413086530ffa14643568593155626c432b81b9163218542fd8ba8831b28dc332877d072e08a207fcad7077a0bf205fce6500f3107c158402d947e00b420a8a37007a28cc03c8a41017e28bc413823d146213fc1508b3907f902fe51b807914821e14728802d082a37f40ef85f5007a31a45198ce3147235fc07f8579145e2f8441385d7100a213411e8a3118ae00fc27f8b2315ba02fc016841501ba0ff205fc2cd07b210141fe82290836036459c8051116a186440e84e9147a38fc34f84d1017e29a41698bcd095e0d543dd818d0e1206bc5938120859b28c427f8a37174608a207fca39146e01e45208785005a105401e8a330d5e03fc1fe8b39145e1e2c41385d70f9e28c401f84ff064213a4577847a81ff00b420a80dd07f903b62ec882f0e76279c2bb8aaf13760ac203cc02d082a28dc01e8a3308d215bc20283fd0f162d64277841b01ba0364517882704d61f3c3078a31052e00fc27f8b230c7e11944a982e7064213a451c82cd017e03b42eb847b019e12bc30c819d112602e4339885d077203fc56184d701e2136403c83e8835f28dc01e8c6918ae2f8456e88051466338c0d7410394661c6c4e9402d947e00b40ef8a37007a28cc28a8579145e040c51b8785141a229c3d18094820729042348375146213fc3294095946e28343c285b90bc900b651f838b09fe040c5208469147202540ef8a37007a28cc51788270cca25342eb8ac50b8a10c41968b57005a194c3c585190cae07d448e890f10a206742294431946e00f40818a2f14662904234878b11bd0e2e51b803d146628c40818a4108d215bc5178375946e200c3328b590be10cd642a8dd30d7504866e98a391b7a35ac4108120820728dc01e8a3303be229c3c28a0d0f4600dc5174095947e02540ef8103148211a42a1838b12c9040e51b8785141a077c45387a3007a28cc01b8a2e812b28fc0818a3d012a0f642184095820628f41ba8a37007a28cc518895d01ba040c51e84f500c228f427a8789012a0cd2081ca3f02061a8452041039462077c51b803d14661e14506895d147e229c08186670d4219020d7ccb9035d08f651b803d14661c3c40184f307f9077e51f8a3b03be08f41ecca37007a28cc506827901b2037451788270ac6249c51841df947e28ec0ef86a114810b9e1ec896483bf28ec0ef8a3f05ae28dc01e8a33053a28c438782e7145d077e51d8a3d147e21643c48a370f0a00f45198a2f104e11343758a3112a6077c06c89630d45216651b803d146611a4517878b10b2237c3014927853a0f6616589528677010c19d43b7961e01be1a289aa80db0f641db806f00da03f2482c94300b123764bc86268e030a7401f87008caf28e451985d714f5173e24a86f90d5a173c254430d946628bc4138808824f0c3446e81268c6b195c31a46ed8d0e12c2321ca3d12be1bb21a3c63d068e0dc432148f597c228bc65c8a351356241447a44ef947e13bc28586528d7f28ec6df89ab124d12be0c08969095e02c40e342378d7e08da35dc83d0222189a153ca2f11320a9c46c41d19b7a28ec36a86bb13ce1ad450f88d282b728cc3c781d102b6095a410c853104123460208a2490fb18c44fb8834904335fc42a8dbd125628e451d8dd3024220f42208e611cc6279c2a784cf11a605e441047639462315443e470d94661d8c38646379356045c46846279ba636f451d882f0c6e189c1b949c38b623944424483d9b7a0d7442a810f9b7a28ec4178637021e12a221bcadd037d0c261e281c4835f24e4184418d8fe606bc0c6883d12ed05866348add02c210dc4164939927220f443245c5945e25345a844918a2a1712231c463147d0efe6e983cb077d111631b844486a30d4424886ba920319ac480487b97c2315456e887b120124e65f0811d127228ba480cbe1145e2c444808842888b2d2c15e8aaf0de211123adc3cb1ba623b449989e70a9e26ac3ad4907920e25ba438cd7f169225aa102c35d0882176439d8577040a15044b78871155d182e4d58023022e228430549bf93562284553475b9bb62724469444592de11143ad49bb92de1502468c16f13562344553499d9b7a05bc6ed86bb13ce1ad41f588d396621cfc2bb82b10a821c2e4b785b111a62122090cd7f0a962154495870b0bb21cec2bb82b10a8225bc557812113cd0fae6de816f1bb60faa36dce6511a61b6a345ca810d1606fa2dfc5bf07a2207a4cdc9e713272abc4b7400b8516002a485c7df0015238639e87de909b21143ef4121905e18dc6f38de9109a376c485812090430d544e741bf91c206fc41082ac9143008c49782868c532284314883492f7374c1e5896b068a) (q (ReplayFast.packedGroup 6 0x1c021c2c3851476277c5bb873887c30cdc02589ac87bb28f451f89f70af6002c51c84330a2a115417282f3096a16441ee87d4805300a45068a36805328fc0058a39086615ec439836f06d6229401482d9113a021424343dd87ca1154015889c87b328fc2bd89f7001628e4237849105ca227428a82f308661f542c884470057021401582468593090c423859d17560b221decb730cfe23da167ca3b059e1d521d0c1c30cc62c0a057c0af0495061628b846d03090e5e5f08a2f194606fc540866b04ef09dc263439382f20e8452f40c7996e031a047cca30ef6090c402884718d228cc5188c550c022b74242400b811e28cc0058a31147e145c0c1438b8a2219e219dc16705b203f213cc68703a5002e51f808f18d628cc6718a3704d627dc57c857b145e2f8441280e104f228ec18b833b147a38fc1c580db01b22ce401e8ca300160a2c4228847164e160c51d8dfd0a2e394410585ab0ca606c421688a918aa13ec12385db179a127c1628add086a01ec0de812087172be451780e1114900c60d980308677023c4378a3285fb25d41df4279945e0bf41ab8af904f2038651b8a0d01c10bf61ab8a2f011e28cc28b8a3701ba1fbc50689290f1206c412942e18d7220644328ca305fa11fa0e5c5e30b5a17bc6518242811f072c20a808f01ba0e7a0e8cb6b129217e2047c02d194635ac27381d1011e072c6fe8a3f146e208c671826b13ee374c72889f513e22be419d8a0507160ef45188c55145e2f843c5883308ce091442d85d70ec22f34121884715ca0acc0b48b27096e1f9c1c984f5147a38fc44a8397145e229406d841b128a176c533824705c21d921cbc6190f7a1eb465b8ccf0d8a2a9c2d7869d0752176439d8577056215044b78aaf13ce20bc49988dc872728bc2eb882309d21e5c2d485c10f720f844a2861886772be451b8823147e0e5c3ee8a3109fe08a2170c1b10b6d074e01c839283a3074c62a82451462216c3e98af906ea28dc3878a17011e072c6fe8a3f1046338c13589f71ba639444fa89f10af635ac01688a5077a139c65180dd028628bc5f0884710661d845938bcd15ca1dc415981d50fce0b841728d7f03a221541e5809d06ae1e244bd88ed105e094c4f381650a9e234c65b83bf10861e720e8ca3b1ad6139c3b8802d194639446bf812103a238fc49e8c6885c3006c7288a3d1c820b841ef893d06750e2e27f8229077a0e2c32941d3839628fc1ec8a3f039600fc27f816d051e28dc411838b16c6074c3b380e50bae28ba1ecc3bd01dd0ee638783b887a728dc25c89bd118d0ef659c88a48717105441188b50be60e7c20280dd145e106c2eb8b5f0bfd023e1c58a31051e28bc51f83bd12ee05b404784df038d023e1c58a31145e0ef44bb816d051e23bc2eb8a3f0af610545b1803f0cde071c45a81ad0f5e1704058808f13fe1d0a1deca2f071628c451f81190c7e2c721dcc71d16c5071e51884ff007e071a1c5ca2f0d9a175c5fc8bf7029a236c51f8a37104627d44f88af90e1e0dd436583e1134203943ae818b0df2170c3b58a3d1316224434b4375946e281440689b486771b9c121884707aa2c9c2eb860118d21d9407686cb0cd606fa170ca3d0aba0b5c1708a1485cf28c427b87d8839728dc57c8a0d12aa0b9c387871d067628ec1ba405994620a3c01f84ff128601640e5437594620a3c506882304d62be42ac85dd09b50cee51b8af910460cec32c881f0d0e2b1219dca3705ce1c3c518828f0e3a28fc517841106761994411828f007e098c562433b807e13fc48281ca865b28f42ae884085fb00f463442e7946e28344118af9055e2bd2169c03f0eee0632166ca3f0e0a145459c8416824b125409285de81db28ec6de889f12562e7c07641d18fce36f451d8dd310aa23b41d483351356279c6ed81d10a9e234c57f89c91bce37a41e9849518fe1dba135ca3f13722be42348a2f059a28dc41280dd137a1f743c5826a859b26e44528a2f059a2294517846913722be401b42cd946628dc47e86650fde28c2135ca3111fa28ca128c73f15fe2a940dc423d80ae0cea0efc0ab0d5106e63f885b10db601e20d7c09d052a156c128403d807a28da073caaf01cd0636518828f007e1f6a092c2571342173a07fcb0f068a23b206ac3450e2d031e6348763146500b651f80c7005a17cc27f8228818328fc40e80c10ff5031e0638a41146e00f45198a310e1e200c06a8a2f146e00f4519882709e6229206aca37007a031c5208a31146616e451740c786da00b2034c0c701aa033a016c02d10e601a207aca3f08ee14f204ac933066900b60348a3f146e00b451a877d007a28cc28a80f5148228344aa8a2f14ee02541be87a281eb01a451b803d146600b451a845908ca28c205fcb31017d01e61ee807880d328dc01e8a33005a28d4411877d145e01a420a80ff1afe35ac671802d146e00f46348a3f145e01a45f0884d0d922c9c2a585f50ee2201420a8dfd147228cc2eb8e51146a208c3be85ef196e0ff420280dd01b22ce420d87cf102e24fc3c584dd1462315c6e9826b09fe254c1738add179a13a42828a3b1b7a24e423d8157024a38fc5408117107a12a446c885506ba0ea407a40ff947a0ff406e80d90f9e28c4282895281eb26ac4f382bd1bb62abc37880e7939202fe4b7884907ba02fa034ca39146e00f451985d7147e) (ReplayFast.packedGroup 6 0x18b2046ca2f1472175c4a689b10d1e064c07440838a3203ba038c7990551018e031849880db1464077406388d21c845198465002a1e2c02bca2f146628e42eb88270cca171432581350f322aac1128a7a80970a7431f84ff007e0b2c19185550382015c0b38aa8808f1e44315844e80671c845198a2f0066095424c40338e4228cc00a80b9026e12645178827123e248c48a8371114e22ec459879914760f441f98411013a1744020828f1776182434184bf04c6074c1fb812b038900563908a33002a29040258799006624542ba837c80670054520804b0f0a0a3c3c88a35043e1c845198a2f104e19940238bbb04e205b404884a50ac2018c00a8a4100961e1414780471776027c019816d043e1e4451a8271094a158404181e70f361c845198a2f104e1994392865b122224342ba88870c420f443a5815316861a62031ca3d00c6243453286190a0a11e402e87c902c60a0c0e04063919a09ec14e40478c7e0054520804b0066018c3908a33039a28e4506804680cf28e428a83fa808f29043c88a350f0a10cc147821f053a13fc20a803f04f62acc19084d500e202b42b0804703ae246a023ca410f0a087c3c88a35151a059c5488a3d0a2210cc147879b07a21d2c00086330f92070416c857b1112011c195806c80c70054520804b0f0a0a3c3c88a35043e1c8451981cd147228bc4138665129615d431083d109fe105401f800109aa025c5468147067500ce025801514821e143c88a35043e0a3c29887211466073451c8063009600545208475147a1e143c88a35043e0a3c208879b0e4228cc0e68a39145e209c3328a0d129615d431083d10e9600cc000812d05fe070416c808d0911018e21983570775012e3908a33145e005452082550e4200545208a33145e073451c82810cca209c5068ba300c6188c2b0857b0e4228cc0e68a39086604fc51788270cca00545208a0d05321b7c28a8b9905e628f42c0804b13c22b444ef88e300ce048a031c1cd1472290450689af00c50a065208a0d11fe1b7c51e413f8e4228cc0e68a39145e00545208a0d146a002c28a84331732160448a88ff063228f423784f71749005624c813f116a00542e38a2e827f1c8451981cd027e28e200ac721146600540e68a39027f11a42314015945e1c84519802d146a08740d581ad0a22140c30387c9000222d400a86b307a217443cd8799104e230c33285710f0628f41eb8a3b0e4a2cd41bb836d051e07342ba861b1472243448b860d12821a1c0ae8b4509a6233409f87f7015a0a0444685290252187c0e282ab0db10a0e0d680db111102be5198827015e1e2c0fa426b901616fa12fc0fd0d7a03ca018c0db0061095650688270dc61232125c28f034e14bc5a3403381b600cc147809d16da1eda103c28f034e081c0b6896c840f18fc49b420387ea0fb404580f301fa02e435e83e683df13fc20a803f06420cbc51e825f1476229c5178a370cca283428281730a32253422a89210a2e0b6451985d7104e0ee43b989d30d5a0b8c23d849d10ea24440ce88130b3218b20c2c9330c4d03ae51d82fb01d5034e52180d3089504b65208921025a21e20bfc9d71481034620a81c1006a03420baca410f22028c2bf8a42823710bc21f40d7948218cc311821f0af6002c28e4017807a328c5f0884510320e5c15681fb10f5005606b8a41002200542818017060d035e5068a3681770ab454082770d8902de519838d0d561ecc501878e816b2f8442288190ef6090c4238a2f16e20ad450b897701632f8448040af8a32111a055ca4100160c62051c0a31481029642383d48147002c29d40a19482277c34d89ec811302840448a1280ab01cc051846f147e283402a8a3310461e4400f801b01561c74157826112aa199c14b874b013a28f428a832d097a15745188459014a0e0a055c0a308de28fc28a844680530a5c147802881470154519802d013a28340058791176a2554055870f0e3228c4147816d14362324052837d014618e2055c791141a01545198955005a02740058bb51046098414b80a911920294051831906fa1bec32a81750496256c14140a58142022412540a38a6e14cc4254055945e0154039c35710e5015602a85230f22002c50680b50f2220945068665015e05fc291807308de0e0c05580b1147e03840e340738f2220945068665015e28fc3608055141a1e4417b8a7100e628f42b98567117a22ec1b8803d013a05fc05180e1174228c429581ef02da13f427880bb0236029205ac7f50ada11bc47f8863147902be14b8684814b107452140a3814a02ba039c93d147d0156179803d013a05fc29187910016297c256846f098613240398a0d147e104459c8469030a11ac21c892d08160d1c20688a900aa158405188c9016e080a039c46f013a20943c8800b176a232414b8685052203743824067919205b425680a10495016e08e8a3318d2180421b4029936a28c2005ca3f001628e44fb843305e600a45198523009600f419b8231145e15ec0c28247110a0ed403980d707c20ef417280ab016a2ce44ff805b00ce095414b8291071d00a65178a37104a00a40058a3915f2081c595871d147e145459c8446840f00a41ee800b14720f64135838500522be451783dd001628e44fb843307b20bcc135857b040e03843598291147628c451f88b5052e0d5c28a80730096))) (q (ReplayFast.packedGroup 6 0x283451c856f14fa0fe451781cd00d215144a6837f0fde02e428c831d04ca033411f84c5029a203a01bc077068628ec5198a37002a28c4387856f08d200dc16c804500d2062c28c883e806f28e403b8a33146e005451880a7043a0c4c04581c1000209ac234856f0b7a15242a3834314761c3c031841509de101c20d803710ee175402080f9039a011418e859b0202053a01bca37141a11a41e88037145d022e4b3808a814f01dc10e8a33147215bc234801101b60db42a285470a9200d400a8a31146e1c3c5068063082a2e4427788b9086a0aec562814f01f1004e6de8d7f07d62cc4128400d801a004c06c831480ef1444566827480d328dc5178a33104e28e4506866505c6192c038879b1555015e51880a708d228c43f580ef0a3228bc51c80ad08d228c43f58a330a02291402b8a3108d22ecc0d681ab0fd628cc2808a45008a03bc28c8b1900ee28dc51788271472175c289856f00d20c142ed841b082a0c5406e821d08260a243e38198815b02b420d894d06da176a056ca3d13be28e45178a330bae11a405681971382271401b8a37145e209c2348415073e1e2c59540ad946628dc234878b146e28bc51988271472015c23d80dd1149015e5198a39146e015c0e64077946e28bc51988271472175c3dd81cd06da176c20d861901ba2292022ca2f147228dc2348045145e28dc03b88250f2228e423487c101c217fc2238807015a06c42158acd118902b65178a37104a1e4407087c108d228cc12b85d706da176c452841b01ba26f427984dd138202ba022ca3101de1fac28c804480ef28bc51b846900ee06dc28c80ef146202b42f38a33104e28e42eb83db095239442498bcd0c0231a462a86530ade338c6b5802d09f61bcc6518e3f043a120406580d7882a37f45f0877b131e11a404d8793164e160c56e831b1afe21545a487e1131225f42778cb914720f3c6de88f506a20af4452836d13ce03742028547155e106c21a87d109961e541aa82590aa60adc16d81b8819728dc5178a330bae23944138469141a199432585c506fe2714057c729016d02b623480770a32111c0d981b1159a07042884077945e28e42b78a3708d2011428b807705460a7a03bca3900ee009204dc805023a1fac62a4077884e11a4277821d0ade11440c4842b0526151c56c404594661e2c2d44025945e027c51a8a37093200943cc879b1556087c50680770a22018c00a8a31129a011445384730846026c15281db0abe13d405783d10af200043fc866d01a200c43a88aed00ba09243f6409b8136075c056409b802a28c424c809f146a28dc50680ab004a1e643cd8aab008a229c5668a3d0136158428883d10e96213c06b86330d321a5417a874d0a2e062422b8031038102be51b81d70e2a174c0bb88d11545026e24c8045114e027c51a8a37004a1e643cd8aab0156283400a8a31013628f44ef80ad03ae00c41e8874b109e035c31986990d2a0bd428b818908ad02b604f8a350a222b34454851713fe111a04dc03d013e28d451b8499004a1e643cd8aab141a011445384730846087c03180151462076c5bf84f50136027c51a8025043e1444008803101a207142bc851c81372a8c0008a2507a21efc5b34045804a087c01e809f146a144451d841106ae01142ae82cf0cda2dfc018809a808b027c51a8025043e01142bc851c808b28f404f8a350a22011451a8acd0a2e27fc4548446808b28ec1ab8411129a027c51a8a37093200943cc879b1556087c055806303ae00c43a583d106fa01142b081dd0af600c451d809d082228d428b818901960714265805d0ea1011601e8a3b013a087c1ca83910dee0f1c1e1834904f60a54146850f03be05f434c82f511e212b2012c0ab0932027c51a8a37141a01dc2888063002a28c43ee8749159a145c0c48579115228bc10d8779129a209c05c80ad0c260da40f681e5008a23542378b3913fe009451e852d1476104404e835704be032c14a8aed03fa08b41ca40ab813e28d42888acd04e9027e51b8499145e0054518879101c102360998a3281070f445204063946e199451740338daa0bba017c9df10fd005651b84ff010600542378584802b00b431f8083082a2acc017821f00c629043c88a3512fe158449084c50f32145414e827b09fe28343908a33145e209c3328033002a02e45448265031606040e28a91012e2a3451e8a19011a153405581ad0b16027c16c87b3000220c44c840ab810614540468416813f00b414784ff082a00fc190863f03a203f4349868d0cb60d8c025408d8c7e020c20a8ab300c629040178791146a087c00a80b9098a09940c081c5012e0c0c4908515051e13fc01f83210e4228cc51788270cca2ce423584a704be03f45628ac3158e1ec4141833104060702017c083082a2acc01684ff0c7e018c5208a0d0e4228cc51788270cca00cc5d188a308de02ac3118a350ac200bc4bf408381062ce41478083053a030c13d803f082a00cc0318a41141a11bc0558a350e4228cc51788270cca28e4562808d0d7a1a2407e88cd01222b440f78616811b020c14e80c30c8a254a041ca2f002a020c3908a33104e018c5208a0d0cca04d45d184ff09c1020e3908a33145e209c3328a390b8a2534041810300c62904506808d010628bc3908a331472175c41386650b8a2b1408c8157116a02ba046c08d10ea) (q (ReplayFast.packedGroup 6 0x1a4234822a80d338fc6b58427062a0b142778855137a25f44e085d90ada0dec24f8429086a20fc13d830f081201ec13f818b1b2a0e4c3628aa704ba01a2073c0570a2e11a410540cb80ae145c23484ea80d3374c19a8068813f032c01b809f1469032e1b080af148e0364281809d0aa2032c20883950442176c1d1854481af28bc51a862502761a92065ca2f006e28d451b88250f22015c00587a10a6e14cc055851706b602bc111883f0e220bc429c8387111d015e02b8a36817f018c00a883681030d6416c4079916a1c3c0e4405780ae28f401b8a35146611743c58a2f0b8e229406d80d680af31a45198037146a002c65b80571462315c1228a3719c61e4441180bf1bfa35ac016863f053a0034651818d08260b2471f8b2705ba28e46bf854b06da22945178be10bb6036c06e85d7083610a421a8503010212c430c878b01ea207407789bd09e603ac00081f705e21464285840f0ada39445048a050d0e05746de893b111e032c13f8899179a227c03d8211022e01e2065ca2f1466175c06588230536267c38d81f4819711f451940bf80ae00545184057806e28d451b879100ae0384517405780ae28ec1ad80af08d215b411089a680af28dc4ef8a33006e28d43008c69001632dc3c888230e1e39442348ce306ea116c3ef890b119e2c9c065826d00ae1f741b288330ac6283450489c10ffe2f346518dfd10320b741b681251afe160c6b584ef114a109c2a585db145e205c1cb88950102036c20d8429086a175c6e9887110aa1b8413f88ed105e279c2a780bf0a32039423d80d70e5e065a05fc73b1afe21546e980ef0de6220c71f8aa7017e2bfc17e801281af0db42b682c304461e0a040ca2f146a189423881410295015e06e8037146a28cc41187910e1e015c13088a480af00dc51a8a330e1e1e444ef808100161f944ea8057145d032e519870f006e28d441187910d4e28e406589c112be013c33a86690879032e51c8037146a1e444ef800b0fc6283416e40b7946628bc413847a815f003c00884ba815b28bc4138ac480ff081c51840798ef6090c2d682b90e1231a440288191502215447681ff0bb21cec4d58351056e279c073407790b631a467181bf08fd019e17c820e809f28dc3c88823055d00de10e8037009e1dfa02bc961146e035c4af8868809f28bc01b843306da00dc0338ae3002a28c44038a37141a1f041a18a3b062e28cc4c6806301ae209c02b8a3d08d215bc1798b990f8e13741e0867b0d62062c027807f016e025c4734067806e015c234856f16e610cc027889c80af00545188a37006e0d0c51d831714660204403846909461f0450680630a2a28bc413849301ae263402b803b082a000c47c827b0342242407883f705e608f202bc2f308662e64033894d0e6d013e00a8a31146e00dc1a18a3b062e1f0440385150316060406585a2808b05042384037900e28e403b8a33146e02b406e8a2f00ae1c3c06b80af1ca2268c28c882709e6338c5f0880518d221342b18ca3108e2c9c1ea880d09262f343b086010286175c1a18dbd1476087401b8dfd08d228f471f88950f66011413688171ba603bc44f8b9f18aa176402d873b125620bc4f38aaf12de01e473288491392376c0b7834b17ee25dc3b580e304e2239c501404588d2015c03b8a33146e02b406e8a2f0e1e035c0578a3d0f661d8451c89a3104e13cc40688951c7e394428c8ce317c22014634884d0ac6328c4238b2707aa124c30085d7068628ec6de8481043a00dc6fe856f19722064540892b008a08543748449090603a43a380ef0c1204a4250404599c601dc0568be1100a31a44268a3701ba28cc517882700ae158c6518847164e0d0c6de848119722064540892b1afe2d24234870f01ae02bc51e87b30ec228e44d184f3101a225471f80fb137226cc728851907aa124c5e685d70eca180451d8081043a00dc6fe856f01f235ac42a80ef008a25f462a818b0bb21b4447a84ab0e760d4417a89e7155e25bc03c8e6510920fac6e9894f009d03ee03b8a33146e02b406e8a2f00ae1c3c06b80af0a32209c279880d0ac6328c3b08493068628ec6de821d006e37f4671856f08d201c42e487ef136e1e6c37987b301f328cc51c89a30e1e28bc4138a3d112a03e4088811502321bbc0ad864881f338fc51e8be1100a31a44268847164e120465c8819150224ac51c8a331ca2268c28c83d50e1e28bc41385d70eca180407481130006179c0c584b3019a131413482650f5602e409482370c3226544408695109e2c1a074ccb9179a120451c84a901de05ec62a85d90da21cec0b7835113ce2abc4b780791cca21244e48ddb0daa374c40a894f099625da06bc9c1138a1722057ca3700ee28cc0568a2f104e015c38784f31472175c35687290e5e037401b80af00ae28dc03b8a33015a28bc413870f09e628e42eb86ad0e6231541a18a3b0e1a055c25480dd0ac6328c2498bcd0c02120410e803719c631a42b784690f22201c1b68e3f0a8a35ac2a48e5101ad02be59589b3100e0db40cd8ab908f5015e1a18057147502b601b88a4814f21a452481c28117062c046406993ce004a01bc0770ade018c10e8015146200dc0c38469011628cc51b870f141a28e451781cd00d225342eb898d0fde124c05c8519063a132c13280cd082a03ec0a684c4811728cc51b870f043a) (ReplayFast.packedGroup 6 0x58c0a6414b82c6052a09fc163027d04ee0b1813a826f058c09b413382c604ca096c16302590a7e0b18bb88533058c2c4412b82c604aa094c1630251020e0b180828247058c091411982c60462089c1630225040e0b181028203058c080429582c60de207ec16301f90a4e0b189d081f7058c07d417f82c605fa07cc16301f103d60b180f48523058c4fc428d82c618f2075c16301d503a60b180e880cb058c032428982c6126a140c1630c5d017e0b1805e84ff058c479427d92de09444c2427b92fa081a131c54f04c507d66518a35197212040fa4261947236041304275945e0a9c44c85ca84d70034728899284d32bfc0ca426396621cfc385800c844f089c28442619ad615aa0dbca310eae06da12fc6b9194620644998dd301762154047809b0046045c450892483e728c40d38a3b013a00fc0f9879f05d9097657f819504b31b1c3e889c30019095637a896e84a30d444608a3a816328d42408cb917c22a9c3f080b115ba2f344058c5684971dec12188470b3a09dc0d141cb98aa1ae4518847f039600f42f78a331502180443241cb9946072a062cca31086031442a89bf010909265178869102d02ae0558c6882c7058c51f423f996e328c43d823e8483037440b41b3836628c211fcbe1145e2a9c13b8690847b006c0218066846f126c452423182ce22fa107c8bf08c2083a0c9ca3500160de41d28192831b28d4412818c845b037432687b48457374c4b8882e82f70d740bd410f9ba624cc087422588660e7c01585da84470b64201825f0a7d08862208a6f02f5070e51886e5147904d6517870f039a04d435940f79afe21546e980f6812b374c6bf892b012a11040e140cf8af2033a10ec59f117d086e59c806c839f279c0e742178be608a20e7c6b5039d029e0538a2e813723b404d42159afe2624587809a842316941638a34841f13d432941cf9c8228f472883df039d06663788198840f36fc51d83cb02f5080e62a847e83fb28d465c855683eb20640ef41ef807a085c51941cb98aa28c435c847f039507b651d835f059d079637f8a2e83bf338c54041db831228e42bc82310715019e0338a3882eb002c0ba416794620a3c0b3898081ef2bfc17e83ea80d3157402680f7126a01a202cc7c900b1074614b85f0838717640e141cf8e76073a0e1c73b0385073e4c9800c8397206434541c3933600320dec02d147602741268148810f021c126419992de00320c9c9d1129e0662006c00d032615da092c1251465065e005819683731cf41cb407980f228fa0dbc24b146105f655583a082c30584441412791ae049a0a3c03d0cbd034e0a380d3148101c651b80711481035606a896a818b06f406240ff8ade15f2071c46f036d031e1b587108137219c499406f80de05ba047c0ff131102161db816e80d7072c4c7405b882a02741cd402b86d60d5c035836d05b228fc02d836d146e00ac51f405b80b622a428b84ec80b728dc1bc8a3f167228bc41280dd07de01ac519805b179a20cc0608a3080b728e406e8a33102e374c51785d718d22f843bd8a3706f228fc59c809b0fa620946718e511b7a28ec2d080850f1628c462a804f02ba05f40d08601025a09b43b280e91946023c44f85b500b61c8c5cf892b105e279c35a88d31392376c0b785b317ee1b344bb80e30bd605940638aa68367315402d4169946e200c5c740c598d228cc3358168801b00341584085967201ac1b5881c80ef106c48c83fe805706cc0628a31062e28cc411837903720dac1bc81b3018a31541228a31062e17f43e98c69121628cc38788230c020d5c6de83450b42338c06e82d9137a068423f8a2f17c220cc3e7812d08da03a43f9808f179a328c15f8077096e02140d980c514620c5c51980dd06d60b6423683ad102e10cc44e82410056121a042cdd31ca21b7c150848709de28f471f84fb010a22741ce85670ae6379c3ca8b9f0696176431d8829105e279c4698aaf13921cfc6ed8577076e0ac46c0800d112a25ba0dcc8a50936018c3ee41b78a32194a0d9c357147503160d980c5002a11b445f41b386de0dac40e400d8a820034286405580aa2902027c04f148100be0178a408017002c52041a186ea2902070c0e11481066643e8a40832f18a45204193801a147a0aac155148106363388a4082fb158c5204177842a29020a1c1431481058e006849882bb1344520415b89e629020a9c2c11481053e2458a40829b2004520414b95e629020a3cad1148104fe3538a4082771a6c52041378fde2902099c8c3148104b63b08a408257124c5204129892e2902091c3cd1481046645d8a408227257c5204103915a2902080c9f3148103f63cd8a4081f722ac52040f993b6290207ac961148103ae5028a4081d32824520406595f6290202fc7991481004600880db0f1a09f402f806505bd039e4a78a2e81971b9c3c9870308b6090c055c03d1945027e0b28b8c80f7157416b81cf142901a62ae8912808b28d45178625008a1a92006c00d147d015e51a88250c561a9201bca3100722a52006c0570156003402b8037147a039c2158469045500de02b80e7085606c42ed8a2f146e027c51d80cb14620c5c4548ce3006e00f46518be10ef6090c62a811d119e2c9c6bf8cb7103228d4412842d179a02ec5a48dbd125606cc45a83d50a2e11a47288dfd0f22002c4ef8b870ca6)))) (q (q (ReplayFast.packedGroup 6 0xf7c0dc8dd301d9010651c88730056229201dca35052a002c4a783a50c62217c0cb4035946e28fc0028a3d116a0d4a019c035147e2ce40194035946e193451a8825052a28fc0a988b5106628cc28b820a806728d451b8163055d009e3bd8243146e211c1258845179a31ac3268832804b058c51b4021946e01cc002c025146628bc4138005051202fc51f401593920962002c005145d001e0c28111021d001651f8295146a009c1388273006a009403180fd00be0054518802114762aac1448a330e1e0dfc020818b18d20a543c0827f19460a2c3818a35090232e462a82450bfa20645b882bf1ad61dc46de81f506ba088471f82550b5e0b7415e898319c60ab45e68511082a175c013827304e228f42bc88270c022f843b98741000a20ec00380330de209aa01aca3905f20bcc28a8433067100163b98025146628fc002878f01ca28ac06480cd064a00d44ff40278512018c0108a3b004a28cc00a8a3100be03f401d818b004e2aac0208200804f09fc14a8a35090200946348ca305161c0c65c80151462315412285fd10322dc40108dbd04c2009c65c82450bfa20640ef402790ae094472880211476009463482950f0209fc651828b0e0628d42408cb9002a28c462a82450bfa20645b882bf1ad61dc46de82610442018c71f82bd007628e451f8515030228cc387818b0bce0a2451e88270cca009c6e9894b03c6236439d800d12de2abc01980711135009e0108a3b004a31a414a878104fe328c1458703146a120465c80151462315412285fd10322dc415f8d6b0ee236f4130822100c638fc01d8187147228fc28a818114661c3c0c585e7147a376c01380211476009463482950f0209fc651828b0e0628d42408cb9002a28c462a82450bfa20645b882bf1ad61dc46de82610442018c71f82bd0cca28cc38782890ba223943af81791696096416d86d300e2226a013c083000214440e0802706e6109416340419466209c387825707021ca439682c907e5009e51c8019004d00ee14a8a350af228fc012821f1466099405981e9147200ec237889c807728e451f851505e6087c14a8063147a28d40108a3b0af21e9c1488015146219e425681d70106213c34a84cf099a009e0248066804323c414a827f004a28cc00a8a310e1e0a244c6821f0042022451a827103d600ec04e8165015215840318a3d11ce06bc0f384210a4a28fc13280b9016607a451c8041147e009451988270cca018c51e800102260704013803500ba02f4361815103360d04280851b09c5017630d805d05b22c02020c08303ae19e201dc27f052a00545188025146a00841388a330e1e0a244c6821f011202b413f8295146a009400a8a3100420274519870f051226340b2805f01fa02e401d8041006a02cc0e0800101060fcc48b8574815b15e4132402181be28fc210802104660094519801514621c3c144898d007620e428a8665015a037c14a86b7146902b6056823d038900ee210809d025603c2010c0df147e145413f8295146a009400a8a3101e6087c519870f0512263401d80410842027429288270cca018c51e80ff00420014168833d05d218742d1852109f2084c28084fb09ba1e3c32388e704de046a07fc295038a1adc51a40f38076010407e805f15560a240128a33002a28c4387817d023211cc0318a3d02261f14332894d104e175c3b28295146a171405680b70f1e06944d1856914ce05fc13380ff0601037e0128a33002a28c43878289104e199414a8a3500be03f410f8063147a28e4555894d0bae1d9406f8041007605f408c81130f8a11cc0e685c5015a0c3405c808d0f1e06944d1818b0ad2299c0bf826701fe1e9c1ab830881bf00945198015146204ac0128a331472175c4a680fd00be2aac210809d002a28c43878289131a209c3328a3f01e603c42e280ad10720014168808d064a062c59c834f01be0fc200ac015147d018e51f801500c501c6518870f009e0952031c2890dbe28e40318a3f09ea00945198a310e1e28bc09a81cd015a209c038894d0bae04e455589a50f85095651886011946338c10187e080df01bc0ca86d30dfa1b5c12a800c83b7374c25b8b9f16922c3c15d40e185b22cac10f824c804b038451a8a3f004a076a070c2cf052a038451742cf947e00545184285850a0efc12c42379ca239046de8d6b0129008e6bf8ce3194605bc4d58237154e008c08b8add163a31ac3628827059e2f3216fc839101d0b4e1698a3085bb25cc4958250859f28dc405870f0245098e6df8085161e09440ca86bf04c509ee476827a846f328c305808482c7058c11b419382c6064a0c6c163031905d60b1817480ab058c02a40a382c6028a069c16301a5011e0b18a37008e2902038c16300e1013e0b1804e8143058c050402f82c600ba005c163001506860b181a081db058c076412182c6048451d40e182c60382164c1630c862902163c163088908160b182048583058c46942bb82c61d6a15cc1631339065e0b1819684cf058c13342b582c622da158c16311fd05560b18154855f058c36742ad82c6193c52042ab82c61dd2154c1631161009e0b18026854f058c44542a582c61c1a151c1630cb629020bbc16302ed050e0b1814282bb058c0ae42a182c61842085c163021507c60b181f083bb058c0ee415b82c6056a0a9c16302a5053e0b1814e829b) (q (ReplayFast.packedGroup 6 0xafc23f802d004a12dc51f8a31051e328c00c801b003a064441d8b1104b618ec0238017146200e451a8a37145e2094015828f006628e400184f702e6163401b82e7146622d42eb89a50d59000e71f8a3d125e00640018a35146e0014517882501ba37f414a800b147235fc4c48045161e1d040c9827b000e17644f386f1001a25bc7288aae808f28ec04e81d309fe00140db8a330bb6106c18e8873147100ce0028872804328dc0b18020804f0a440a681dd08de14540774021804228bc51a8a37104a0a540138a3b002e28c41e98a37000a28d414a800b056228fc0138a3b17c20f2c4128dbf19c6005c62b8245179a1ae43e988cf164e32dc03582bf08fe00b40128ca3146237f445a8047146a005c51b829500160ac41b88027147e22d451884ff0065011e51981610e3605540238a3b013a08b2023c04902260a7c728804700ae08d40ac874f0e8a186c63f814100761b840ed82cd1afd012651a8ce3002e315c12286b90fa6233c5938cb700d60afc25b8a3b079636fc51b829500160ac4412871b02aa374c5cf88b5000a0dc42088be1013a28c40da8dfd01462ed40ba817f01f2034c09783c7041200ec495893313ce153c0248209146a04a45f08a37104a005c518828f18ae00146fe829519c6002c65b841b086a10cc06b8a391afe1d04004831d161e01bc0fc8279050e2052024c3671672012428a84ff09c9012651d809d000a10446df8dfd02de0efc12c848f1c7d00ee5538277042100ce28b8a3b013a1044518828f0bee14bc2378b39176a0d32013ca3f004228d400b8a31146e0a54005829901ea0ac409d846f145e2094330844d174628cc28b84ff0bed0096651801718ae1ae45188ce30f0e07ec0df4021802e28c451e828f146e070c5198079147a28fc22a8017146200b40b984f7051e28dc51a8295137a009451b8a35002e070c14a8005137a338c62b82450d721f4c4678b27196e01ac15f802d0f0e12dc51e8a3f08aa0f7c5188dfd0016009c51b8a35002e0a544de8a3d147e115451884f70042053a013c2ab05020dc408f8b5b046d009651d8411071202740344021882a0b4a00bca2f196e00cc5e686e700d6338c51a8a37052a28fc00b8021005a328c412800506ae2f840138b27057e35fc51c83cb004a36fc6fe800b0f12180c2068253008a1da44a98a3318d209b40d98817047e1b8472881da804b28dc02480e901d6001400b8411196e00cc5e686e700d628d451f8825052a338c00580251ba60f2c1ab8021147235fc0168be11946009c59382bf0e46058c3c48603081a101412980450ed2254c20d8a3318d209b40d985d7047e1b845a4887100ba08543158034804b28dc0028017146a008451c894f0076012400b8a37146a041408481e1055228f404080248077015401d8603119501564a78293146a18c414a800b074a20944348727008a20d2026c55d176a0a7c51e404980e2338c01986e7146a07bc6518243146e28fc00b8049119e2c9c65b88190b6a027409b865d0cc20374208829500160a5c5c4852711f6013402d802f05620a7c1b88bb501460e54069807d050e35ac0e28a810ee20154031407199c600cc5e686e7146a07bc6518243146e28fc00b8049119e2c9c2da809d026e0014116865d0cc237f414a800b196e052c0dd8a3318d622d438981cb02e212dc51e8e3f005e0a9c6df8dd3079600845cf892b047e1764033c93302de0a1202dca3d0eb2157422a84f502d60b5403e805a80c735fc04e8005082237f414a800b005e0ac414f8dbf06e22ed44958401091e0e441ca82071c7e0c442ec8d6b10aa26ac12889e704b20e9c1df404988b61ae462a8517030500d672881e1013a20940028dfd052a002c4f381cf0a9e028408387150ba605744cf88990e7600344b78aaf1c7e021c1a94017996e00cc5e686e700d628dc51a8825000a37f414a8ce3001628ec6de8035002e28cc634845b03421c3c09f88e1119e2c9c15f803d026e05a409680e9194620640248063146e28d40058295147600d400b8a33027e00f465b8a37002e116c0168ca3103200cc5e686e700d6338c63488e1119e2c9c15f8723146a394451985d7104a0a5401a870f0342180451f80051bfa04dc09680e9102e06e444a8dd301da229402e8e3f00561ea416185ff041d018e7288ccf031a2a046e984b7024a2e7c6b58415114a0d7411280d90056048415c8e3f047e0b0c4a94049946e001451a8a39082a089201ec6610cba028200bca35146e28fc51d803500820c5c51c8017027e0a540058033026e03ac07485f100c618ac0508d6b09ce338c65b803d194620940028be1004e2c9c39181d7114a036439a8e3f0ffe225402486011b7a2f346fe872118aa0b8405d8e510129018e51d83171472175c51a8041104a001402ec415114a00ac29a8618809328d409f829100160ad4124401798d6338c0198bcd0dce00f465182430e7a233c5938a37147628fc18b80a51afe36f40028dfd196e145c45287a51252060c06c80db1672005c11f8e3f03620dec3cb892b010a2c3c16e830f0442279c6b58d950bb20972020c00501ba229201aca37146a00140208a35006a390451e8033179a1b9c51b8a3f104a00146fe829519c632dc45280dd01b2036c5958169025a1cd407580e9194628cc634826d08b6090c30085d7048202d405288191ca2) (ReplayFast.packedGroup 6 0x274208828f13521edc02540358006001451b870f005628ec518892108220d5c3c48b8a805700ac671803501962c9a01ac005004e28dc03280391b7a00f406e8a2f0bae209c0a1803506ae176c20d831d0f8e016c00280391b7a10343c4895280b728c42f88017800a00b40018a3706ae027420a85790f120f1445f816505be005a01ac005000628dc013800f007a28bc41381430bae037406d80391b7a103420a806501ce0c7c59c878b0c1e1a1c01a84ff007e16ac490806d01260c9c05b4035800a000c01e8b39007236f420680350a2e082c56688a8806b009c51b8005000628c40328035007a2ce406e8a2f104e1e2c30780e70bae00e46de805b0a320d5c3c485db117e0ec436e405b946e003c013841505221ab405b87290e5e214442e86731126067c31a403d82c628da01cc03d00aa009c0248a37005a003c02b802100060374075803501d200e45188ce3005632e42dd822f0e46315442d81fd125628bc387812d112a2f841108d6b10aa008c12889e70a9e394439d800d00a2241a01ec163146d00e65178a37000a13fc11481ad082a00e406e822d07fa02444ff80c08073015c02a8a37104e13fc114871d0056338c01c81fd197216ec11787230246001451b8003004e003c01088270bae13fc11481ad0e3a1c844908e51007e00d4392828f082a0a4407480eb0a22085c2bc821d117e27fc2ed8e3f0f120bc403682c508361ab425880b70e62057c44c8687033a12bc07688391ba603c41498a8280731c8422d4035800628dc51e805102c500ae0018a37005622d43878a31006a28dc015871b0e3204ec032800b05220a34237878a806b28f42f084f7049e144449081c0805700140018a37004e28bc2eb80350056208c07480eb082a058c06e8b390072017409e893f0f7616a412b85e900da06a45188903011900d600180050a222b3428b88a9125100ae0158005000614445668517115224a2015c005005628c41188005004e000c51b8a2f0bae208c000836b08d6176c077806d083617fc415829b0f7615d2015c06900060154010800f009228dc013802d000a208c4368c69051637a402d8dd30016019407480eb027e28bc5f085d7007a20147288847082a058c02e805100562ce401c86250f7618ac6718e3f0dc216a40528b2700da35ac0d9854b024221c442a81f7013600d425d4069946e000c51e805102c5016e013824102c628da02bc481000501560168ca28093003c6bf40279472003e002887306d6009c00788be804f001451f887306de14544ff8026808f0a44005829504720a9407a803c808b09f4006403b889a0a8201bc0fd112d00ce3f080ab0421009e001845f048d00964908002804337f4002c005146d00764f38014802f000c0e288390791001e38f81ff157e2152001ca35000628dc0038a3f002e28c4005801d146e00140398002803b28ec013802b0065000e51b8a35000e28fc00b8a31000a0a5400581670006005c3908a30800728cc001801d021a041c00080a105b2254c3518a3a800728d451b8005006e105401c80171462001c51f84ff02ce009451c8003052a28cc411801d0fae008411481ad00760dc417f82a30cee1a34307403b882a01d406e86ed02b500de01280070006005c51a8a37052a002c158818f006e28cc00e833e804b005c51880250e4228ca01cc41b00ee00ac2024037946e0a5400582b106e228c451f84ff034e006414c80a30ac207ca012c01714620a3c51c8a37146a001c51f8003000a0a540058823082a00fc0b3801d145e19342eb8025146e28d400b8a31000628fc0b3801d145e193427f8823051e00140b181d9117e00ac00085db0fae106c4048b3909d10096158833f06e203ec0008a3b013a088a00eca370006194451a88231472001414a8a2f003a18ac1b883ab0bb5008633e86930c1d007651785d707c618ac340861a803311bc28b85f6800f005c5188a3d051e072451e8a37002e28fc518800503560872001c017000631a451f8007002e000c6348a3f0a2e28c40d38b3909fe17da003ca3100fe025c3da400399c6005c62b8245179a1ae43e988cf164e28c451b8a35052a002c65b847f005a328c012802101ba28bc5f08825003228e46bf8045169220b4001808f007607ec01b4003979a00b46518a3f002e315c23f8025004203740018007003200746e98ce3048a1ae43e988cf164e35fc5a48cb700d60afc25b803901aa0ea42c7820680732f340168ca3147e005c62b847f004a28dc01080dd000a000c0038019003a37f401c8a39146a28dc5178825002e28c4147816d0a5e28cc2eb81c70772083410d86ac807308ac4b889e70a9e00e46e98017146228dc0028dfd1392376c3908a35146e0014517882501ba0a540058a39008a35fc5f0802b002e315c23f8025194628c46718cb7146600dc5878b391462059c45f82c50f120a1c6de8636807339441604037946611fc651882d044e00ea00eccb7002e315c23f8a3117c228d451b8a2f104a0a540058a39008a20b467182450d721f4c4678b271afe2d2403582bf096e0a3c0028dfd04720e9440b85cd0dc228cc430819303f614bc5538977161e262440a827b1ca2098a00cca35146e0014010802b10e5001e51f801709fe28c2001ca35146e00845f0802b14fa0374671801718ae09145e686b90fa6233c5938cb700d6))) (q (q (ReplayFast.packedGroup 6 0x28ec04e8a3f002a093471f80391ca2002200aca37004e28fc06e894f063a1a1c06d8a3b08220b6417f8149059638fc1cc8015000600b404e8411007e26a42948ac3065100567288008802728dc01680210092003c02b805517c21dec12185ad052a1c0c6718b270b0632e410f815d01ba036c6df8c6b108a07f44958207002628cc06d80d90b55004e5188c5502a62f346b581bd10f6215471f8aa70046176416e89e704b2065457f89310131002602a8027009228dc016800f00ae0084004894f17c21dec12185ad0e06338c5938583197203746df8a3118aa0054406892b04ea35ac10388550bb2008c39d8044801b28fc006800b0bda2f840168a37004e015c02a8049004228c462a860110b6338c0fe8d6b10aa09141218703164e2d24387882702a62f340528cb9147e175c28c851702ae31a41aa8977088609542b2827b12ae176412882b7003900365188a3f000e28fc27a84550ca5001e5178003146e01540248057001e00840138d6b001a315412282430e06002c2f6870f0c0232e400b88270af2338c42d8153006e2c9c05281fd179a00ec2a58855043e2f840098dbd0f12001c02a8003000a144444188a91251001e5538989000e176400c811706aa165408a851d011608ea00cc04915fe255c010805700aa0124001800517c2338c2888cb904a2279c12c8aaf139206644ac82b718d222a4494401580aa315408e8ce303f9004e0018055004e00b4010804910aa315412282430e062c9c2bc8cb906ba05ec2ec801300ae015462a824504861c0c5938cb905ba094455389ab130e220a009c9e704b22abc0cc885312b20d5415980c5006609a2004c02702020022006ca2f0006009c51b85790a221c94148870f082a005c2eb882702a600c400c88e5031600bc3fd89510f91002e0018027146e005c6e98511001a28ec2bc8029147a38fc1488e5100161c3c0098a2f0bae209c0a9801f0056005400180050a22145c56688a91251005663480150e4a00c407288e5031600bc3e48951018d00c6398872b0e660b24099402f800600fc14785790a22105420b846f167227fc34a8b6b12920a0c021802e8033000c2888acd1152145c0c48a3d052215e414784ff0e4a24840298019171a00c434a8097005f1334175402b946e000c00f8be100161c3c517882702a62f34288845b03462044566883b09fe2484068401f80ae01540098cb90b76338c0658b270b0600a40068dbd003e07f422d84191021007e00780210036007c5928e511c7e35ac04a401580aa015c0168049001e008451d8dbd197216ec67180cb164e160c0fe892b04421764101825500562c3c0b782dd10a6376c4f381790029004e51b800b0e1e00a451e800d1476005c14a813f02160792005ca37001a28ec0148a3d002e28bc02581030026002c14a844d005d004e51884ff0452000c02a800f0042009c51b80291c7e003451d8dbd19c6315c1228243147a28c45f0811d014a00d40fe892b044217645178017104e012c07d81030fae04cc1b88041007e13fc1478e510af214446e987c9034e031c17880c3058a31a425780cf107626644cb817906aa1db441780b113ce35ac009404b8006009c02a8a37001e00846718c57048a090c0068a3b005228f45188be1023a029401a8a2f0082209c01f84ff051e394471f85791b7a14446e98017009607f4495822904421c743e485f3034e176400080c705e2030c1628c69026612bc067883b1332265c0bc83550eda20bc05889e71ad6004a025ca3700160a54158404180aa28dc7318c57048a090c5188e51005238fc51e800d1476338c6e98017006a0474052804108de03d4089830b10d231a456e802b00160a5422781030561010651b8055001e00846718c57048a090c08e80a5006a398c51e8a3b052238fc6de80a303fa35ac04a402b80aa00b40108dbd147632e40fe8d6b040900a60028003082a01441cf400d80060084024802d146e3944015870f082a0d5c517882702a62f3400b803717c2027467185111ad600e462a80350a96012c51e8e3f00b60034001804900aa28dc6b58be10a2200ac3878a2f104e054c01c8c55006a152c671877b04862044052801712f607f4020804e801b079c0bb88530bb21cec006896f155e279c12f8cb900160a5401489bd089a0284026834c80b7015451b8003001e0084024802d009638fc51e8d6b17c21444015870f145e209c0a9803918aa00d42a58ce30ef6090c5e68811014a39443c48601079602746e9801700b621c402e80611972097c4f34061804e015400780210bb2096455781991cc2398c4ac84cf05660d543f080f68097000c288845509ea0b5c025806104320dea02eca37001e005c41380370e1e0a544de814b089a018c260405b80aa28dc0168003179a20440fe81d5052a00a404f89768097000c016894700f500ae0028027146e10541ab8a2f104e175c04e8a3102ce0a3c116803f0f12088a00bc005005628ec00b8789046100d602a877b048604744238ce3164d005e51b801701ba058a00bc005004e28dc0158a3b00960d5c51788270bae00d403281d10bb6048c20d87c7002e0c72025c027146e00140018a2f129e209c2eb802b1476027420883570c060e7c3c48579015e176c30c8b3905b2155421a8429074e13bc0c385a7072a156c52c403d915224a201cc003005a) (ReplayFast.packedGroup 4 0x32000ca3109fe1c94288801d1466002c517894f0bae0a4c413805f0042008c51b8a31007e0a3c20a80dd0c9a21a44a4800100b1008e30c88eb01c60772010c027146e004c00a800900be00fc1498415146628bc41385d700421fa4434822d14d21ab415a81271505008600780150026009c51b8a2f129e28cc41385d70c32137447488eb0d1e19cc15a832111260ccc098401f83e2042c22680f5014d001600180050af209c40c084cb04ca03741d783b30801007600180050a222b3428b803c8033001400180511149005600982910011004e51f8029147900260028009115e28ea004ca37000a0024009870f146628fc28b88b51251004e0018a3f1462248400982d8801328dc0018a2f0012209c00a8a3f159a28ca00ac009146e28fc06c8a2f104e28cc45485b705b1002651f8009002e28cc06c8015115216dc16c4015800628fc0048017159a28ca004c00905b2004e51f878914750026001802d146e01540078021147602740ae816517c21dec12185ad16560a543818ce3164e160c0098e3f147a28bc2088a3f1b7e00246e983cb173e1764005814502ce28cc635883b02a621145e681fd0cd624ac0a38066802700b40ae8a3b013a07b407040099656004c51b8b2b052a087c06e812302ba00b40138a3701ba253c18e868701b2)) (q (ReplayFast.packedGroup 2 0x28dc00a8001146e004c0048027003a28cc0058e51145e253c2eb8047082a209c00b80191c7e00dc01d821f000a000c01380130012003c51b801d1466005c0058a2f104e00dc01d805f043e04ac38785790a2239444a785d7008e006471f863f053a0094018803901ca001c00d84cb0022206c4344005800a) (ReplayFast.packedGroup 1 0xa3f004e00540048013146e28bc00e8a330016253c41385d7002e007c01380030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000000000000000000004000080088024000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000000000000000000004000080088024000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000000000000000000004000080088024000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 74, 77, 87, 91, 103, 122, 204, 230, 234] 0x44000001000000000000000000004000080088024000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j4.mp hpred)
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
