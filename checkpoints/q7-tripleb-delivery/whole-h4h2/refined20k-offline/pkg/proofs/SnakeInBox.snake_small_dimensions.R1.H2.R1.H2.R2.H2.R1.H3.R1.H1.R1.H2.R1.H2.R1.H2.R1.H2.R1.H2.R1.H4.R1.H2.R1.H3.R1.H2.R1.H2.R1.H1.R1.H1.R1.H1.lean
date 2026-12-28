import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718a3)) (.fork (leaf 0xe619c31823) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x11f80e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12781e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2744a81d) (leaf 0x63e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1358ba)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1328b4)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043f871) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeddd4254)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb4d62234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf21a433849) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x121892)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1341680d)) (.fork (leaf 0x16625c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1025fd3f8)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe6dc638a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8c5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10a16f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdc5b124a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba15426845)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10d613424)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19623445883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf55e3258)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13b8c6)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da394628a5)) (.fork (leaf 0xde19c23827) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x120810)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14620c11803)) (.fork (leaf 0x14224447889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xff5f73ec)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe45c124e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11562326a)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd85a9248)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ae0e264)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb8d6a236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13a8c4)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 2 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa25449815) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1318b2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e434839) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe9dcc252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11c63126e)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61d439833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdf5b724c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb215c2a853)) (.fork (leaf 0x17627c4d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110619268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x5702e)) (.fork (leaf 0x13a2344580d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf95eb25a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e80c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12be50278)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xde1a433847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xc758723e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4780f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe5f525e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d439855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe2dbe37a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de33c5788f)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11462126a)) (leaf 0x3a43686b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21bc3384f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd65a5348)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0x109e0c264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x18622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b826)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb6d66234)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12263d272)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 28 5 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xced96242)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1035ff3fc)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11a62d26e)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021c437831) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdd5b324a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xa213c2684b)) (.fork (leaf 0x13e2744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10e615428)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7)) (.fork (leaf 0x19626c45883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf75e725a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbfd782ee)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x129e4c276)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 23 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xcad8e240)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x130830)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3ac578ab)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x116e2626c)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23b4758e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1722d41c835)) (.fork (leaf 0x1422644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10c611266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19226444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12c8a8)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbbd702de)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x125e44274)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd2d9e33a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2744a815) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x106605262)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1478de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12a824)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e635270)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe05b924c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2844e88d) (leaf 0x2b9))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11161b268)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x6a054)) (.fork (leaf 0x19e2444788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc357f2fc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12de54278)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde1a433863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc658523e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2402803004003004)) (.fork (leaf 0x19e2bc4788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12f82e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17e2bc4f88f)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x113e2026a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac6586b)) (.fork (leaf 0xe21bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd5da4246)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10960b264)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x12622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee5d53a8)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12163b272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a472869)) (.fork (leaf 0x1d21a433849) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcdd94242)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x102dfe3fa)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe75c738c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac678cb)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021c43786d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdcdb224a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10de14426)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d88a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x128e4a276)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc9d8c240)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xffdf83ee)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x128820)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da394568a5)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13683c)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd95ab248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x133836)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19224444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb9d6c236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x125643274)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1d61ac2582b) (leaf 0x140850))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd1d9c244)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2744c895) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04262)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeadce252)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1388c0)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1e61cc31853) (leaf 0x144681286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdfdb824c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2844e895) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110e1a268)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6604c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xc2d7e23c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12ce52278)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 35 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3a4728a5)) (.fork (leaf 0xde19c31827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xc7d8830e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4780f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfedf63ea)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e634c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe35bf37c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2dc4f897)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x114e2226a)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x1418d2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x124898)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10a60d264)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x18624c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf05d9256)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb7d68236)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12363f272)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239464869)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122814)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x103e003fe)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b62f26e)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021c434831) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12689c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1348b8)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x4e01c)) (.fork (leaf 0x13a2444688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf85e925a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xc0d7a2f2)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13c848)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 4 6 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xcbd9031e)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x340580a012223846010) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x101dfc260)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11762744c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de1bc3382f) (leaf 0x142854))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdbdb024a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10ce12422)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x110a1f)) (.fork (leaf 0x11e23445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf45e1258)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbcd722e2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x126e46274)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x123896)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x107607262)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xecdd2254)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11f637270)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e440879)) (.fork (leaf 0x17a2844e81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x111e1c268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x73066)) (.fork (leaf 0x19e27c4888f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf03de)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc4581300)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13d8ca)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c61cc33863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11f88e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x610a212422843084)) (.fork (leaf 0x19e27c4788b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685286))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12789e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x17a2b44e88d)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11361f26a)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c17827)) (.fork (leaf 0x16e27c4b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x108e0a264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2022043c861) (leaf 0x148860))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee5d5254)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5563234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1398c2)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d21e434867) (leaf 0x13666527e))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xcd593242)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe260)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe75c7250)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x118e2a26c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10c16f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b1360)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22e44c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13623c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x128649276)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x120890)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18620c21803)) (.fork (leaf 0x1a224447889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xffdf825e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe45c1380)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17e2ec4f89b)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x115623444)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd8daa248)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ae0e41a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15224444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf1ddc256)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb956b236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x124e42274)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd159b244)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x151872))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105603262)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e42c839) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea5cd252)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb155b2b4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x138840)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x114a27)) (.fork (leaf 0x1e61dc39853) (leaf 0x1438d6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdf5b736c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110619430)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5b036)) (.fork (leaf 0x15a2744888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12e8ac)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11e88c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12c651278)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde19c31847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xc758730c)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4780f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xfedf625e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe35bf24e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x114621440)) (leaf 0x1141d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x141852))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x124818)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x109e0c416)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12b8a6)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x122e3e272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 28 5 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0x1d61b435863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcf597242)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba1540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e00260)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021c436869) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12681c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xba16c2684b)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x134838)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf7de825a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc05792f0)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a64d276)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xcb58f240)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19222424809)) (.fork (leaf 0x1a22c448889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1308b0)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee1cc33857) (leaf 0x1458da))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe65c5250)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f63ac5d8ab)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdb5af24a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644a889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ce12266)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1922a444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf3de0258)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbc5712e0)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x126645274)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123816)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x106e06262)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12a8a4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb355f2bc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11ee36270)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c440871)) (.fork (leaf 0x1422744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11161b434)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x72064)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xfbdf025c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xc3d802fe)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13d84a)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xd219c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xc6d8623e)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x640a813024043084)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12f8ae)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21d439835) (leaf 0x144858))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe2dbe24e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be33c4f88f)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x113e2043e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc3582f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd5da4346)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153876))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10960b414)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1101f7)) (.fork (leaf 0x14622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeedd63aa)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6565234)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121e3c272)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d21a433829) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xce595242)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a626c49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff260)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe7dc8250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1378be)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021c437851) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb2362)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xee19c2b847)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10e615266)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x85)) (.fork (leaf 0x15626c45883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbf57723a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12964b276)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xca58d240)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1005f93f0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1288a0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x17e2dc578a7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1368bc)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd9dac248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b22644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1338b6)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15226444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba56d236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x125643484)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214426849) (leaf 0x105e04406)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021f43a83d) (leaf 0x14785e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xeb5cf252)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb255d2b8)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11de34270)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1e61cc31833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdfdb836e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x1422744a81d) (leaf 0x2b7))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x110e1a432)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x6704e)) (.fork (leaf 0x10f18d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc357f23c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12d653278)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xee1bc33847) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xc8589310)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x12223c46889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xff5f725e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d439835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe3dc037e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4f897)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x114e22442)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd7da8248)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x114197) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10a60d418)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023e4748b9)) (.fork (leaf 0x18628c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb8569236)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a844)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239454869)) (.fork (leaf 0x1d61bc35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x122894)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x131832)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc758e3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11be3026e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61d439863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdedb624c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10fe18268)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x4f01e)) (.fork (leaf 0x15a2744688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf8dea25a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xc157b2f4)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13c8c8)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d21c434867) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x121812)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x16625449883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd260)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe6dc6250)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x117e2826c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdbdb035e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x20230440841)) (.fork (leaf 0x1722844c889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10d613266)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf4de2258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13b846)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21b42682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152874))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10760740c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xed5d3254)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11fe38270)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc79873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba372)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x111e1c436)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x79072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xc4d82302)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f65727a)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac44cf86a88987075412744c18b0e26442c244bf84760a02255c3430765106e25588f8883310644b3841a864f0c9c47b42e58cf623fa169c2d905a609ea043c0870a7623e2077c2e501dd12f647988bf0d4d12ee14a86730bae174225bc25f03aa094a25ac2950bae182c2e844b387360e5c13f41a3834623c2258c58b11d912a63e284a8895f0f0c1d684ad86ca0d9c13d44ab893a1e84254c7c905010b762c788ec81df0b7413d40ed81da03bc13f44a58ef21df413e44a388f60d861b1836104f512861e188ec893f1d9447b449d91f21e7411987a089330d441a6827a86af0b7c1c0435586ae0d5413d432d865a0ccc13f44799ae2360218ec31d179911ce18e8bca88db0c745e4446b863a2f1a234c31d17890af615e8ae288cf0af45704465857a2b7a229c2bd15b9111e15e8ada85930b2456a442185922b4a208c2c915a110361648ace88170b2456642cb85962ada204c2cb1569101e1658ab287eb0b2c55843f385962aba1f8c00b154d0c4e1898a5487df0c4c52943ed862629421f1c313149d0b1e1638a34859b0b3451243df859a288a167c2cf142d0b0e1678a14857f281c15f82c313f10f5615f89f480b323a402c43cb8e4e23ea1d3c8ad0a6e1a121c9c78307ba0eaa1c0c3bb07590db64788643131219021b5c35d04f50cee47b844f066f0ae418f43258b7616f4485431d978200045e1431b80f201ca18cc803100a09f218bca2d145e022629c808911f10b462a588f285972aac14a8aac85932b245658127824e17ac479412791e2049c47e42c5957224fc55d42c195ca053457342bd95ae0a6456c42b5952e2a54535893914d9002e52c800b06120c4c54882b5148a2954532800b06260b1c54882b5152629e453d8a6b14da2984529831714850ad65418a81147624d451e400b86320c6c1898a57061229241688a39059a28ac16582bd05820b1416482b5001635fc6be89ba8017002c4e442b5856a275a164c2c913c10b1616289ee85830b044ff42bd857a283a165c2cb14390c6e52c8a6886330c4c18482c714fa29fc5358a6d14b2299452a8a47062f28d4516892d145d0afe15f89e30516279215fc2bf13cd0c4e525829714990c2616382d1146d0b1e1848313058e0b0c15f8a091416280c4fb89f913e6279c09c89e486270b3c50c4309859a289a168c2d1059e0b2c50d42d1859a28a2167ca110006284a166ca1f051a2882165c2bd058e283215ec2c1057a27f2160c2c5058227b2162c2c9058a277a164c2c9059635f46bd89b88597002c4e342c9856a2752163c2bd058627ea15ec2c1057a27aa160c2c505822772162c2c5058e35ec6bc89b6858f002c4e242c5856a274a161c2bd057e27a215ec2c1057a276a160c2c1058635e46bb89b48587002c4e142c1856a274215fc2bd13b20afc1608d751ae626c2160c00b137d0afe15a89cc857b0af415f8d771aea26ca15fc00b13810af64e782b591d2272a005c8e513790026004898100150ab6004897f00150a86004897d00150a7e004897b00150a7600489770015001e004895f00150016002891b000d0a660028919000d0a5e0028917000d000e0028915000d0006000891300050a56000891100050a36000890f00050a2e000890d00050a0647588e7120d09fe47488e5120909f647388eb120509ee47288e9120109e6470800a84ef233c0054271919a002a137c8c9001508fe43a800a847b1fd4005423b8e8a001a11cc743000d08de3a08006846b1cfc00342338e7a001a118c73b000d08be39c8006845b1cdc003422b8e6a001a114c733000d089e38e8002844b1c6c00142238e32000a104c7170005081e38a8002840b1c4400542018bfe001a0ffc5f9000d07f62fb800683f717cc00341e78be2001a0f2c5cb0005078e2b1800683c3158400341df8abe001a0eec55d000d073e2ad8006839b156400341cb8aae001a0e4c555000d071e2a98006836f154400341a18a4e000a0cfc5230005065e28d8006832b146400341938a2e001a0c8c515000d060e289800682e31444003416f8a1e001a0b6c4e9000505ae272800282c3138c001415f89c2000a0aec4df000504e626e8002826f001c26d8004826b001c26c80048267001c26b80048263001c26a8004825f001c2698004825b001c26880048257000c26780008253000c2668000824b000c26580008247000c2648000823f000c2638000823b000c2628000823312f4004411789760022087c4ad0011042e23580088213119c004410788ca0022082c3ef0011040e167800481cb0b3400240d38596001205bc2c9000902ce163800481630b1400240af85820012056c2bf000902ae15e800481530a8400040a7853e0002052c2970011028e14a8008814304cc002409f8262001204dc12f000902660848000812b041c000409381660012047c0b10009022e057800480e302b4002406f81560012036c0a9000901ae053800480d30294002406781460012032c0a10009018e038800080c301a4002405f80ce001202ec0650009011603180048083017c002402780ba0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x415147618f4223e228ec0030a391d5e14e87f68e9b1da447b474b8ece23da3a2c76111ed1d0e3b188f68e830a54086436f86de23e21b9c37311f10dd61ba88f886f30de447c437786ee23e239fc28d00e5030606088ec817302e447640bb817623b205fc0bf11d90bfe17f88f48e7b0a2c01441a5834a23c217ec2fd11e91cee20a88fc8ba30a542e8429b800e0a6a190c32111ed0c1e18388f4860b0c1447a4301860223d239cc81911f51cde40d88fa8e6b207447d4329865223da18fc31f11ed1cce44988fe8e4f225c47f471d8012238a38dc88f11fd1c6644c88fe8b4f225447f45a5912223fa23ec47d11fd168e2d188ee8a530a3429445a18b4e23ba2cec59d11dd167e2d288ee898b167c47744078b4223ba1f6c8f30d6a1312167c40707da2a7c5508a97152a0ad438c83ed153e0ad454a8a97154216cc5418a8714e22964167471991da03d45408a8714e2296416743ed87da1c6438d83ed14b20b3c5398a5b07c618d418b83df05861a941ea89f1123e27ca38dc3ed14da29c452c82ce8e3329ac5388a59059d193e58c864f163503a607488ee8e2f1f4c3ed890a8d4b1a94502466d8cda351238ac66d1a850fb61f68a8c862f0c5c51846358c6a28fa388c1b50cbe23c2358c2df05c60b54358884a8c7718ec478470f83a61bda269c85910b6134a386cd1f1a42116c47e4709878623d2382cc35066a30da37bc28d06a218b235dcb6b0d762db2379cc870f963222058c8f505fe02c418046f18cba0714140800504fd1b6e5d3828917491b4e3ea890a8d4f1a9c47946d191fe20ec41e889086070c0c47a450b80a6142c47746cf90ba17e2364c35307611b1e1a183b08d8b0ec44b583aa8d8721b4360c05510951ac643688f68d531f1c3e1890a897b23cc2a484bc89ef182c308827c85130a24479870911dd13ae130824e87e30984127839983d607a413d43958a921672184c4f711fd0b2e0a5824e85931884311827c858f0a2c27542c58c3a185413e42bd87320e54484400b858a1aa415e82c9059a2b1c165800b14b20b1c53083f1056a29d2005c3f1056a0c2453c8a8f00162aa2354c2c115e10b165818b010d520b1457946a9859a2b0c210846708130b0457742cd88121aa41f68a8f059a0c2453d46a9954a0fb45458a8115062a8c54b893b15290fb61668a7714b20b3e15f8a5c859b0afc1638a62857f0fb435486b1059a0b3c35282be8d630c5c51946a98c6a2902352c6a90d4a23bc500850b14051aa647b86a90d4a23bc501850914011aa64788a0300ae2802352ca0100a6280a351cbb3000e2ed2350cbed000a2fba34dc8f517f60b8c5fe46978d2e23bc65c83e9196d1a5e65b83e719711a4e47a8d150886345a336c8fb1a82123c69f43ef9ac20ab46b143139ad200246b54309858e299c189863506122912163c3ef0cda0c5c163466d8c6a290a18bca2d062e23b40428a2e8cd32f8447e82bb17bd069e08d81ad034d068e47881b10086068a31bcb6b04922db231aca3b013a28f2319ca95152e17142e182808c6330bc6218c45186a30dc614896f183d18b603d80728c3723e41a282a506f117fe140829704fd17f647f88a90cd6225a2fbc76b0bed17ee469885f109917e642989a5109914ce29986848a4f23b41e283bb0a4e12c22fbc771050117d63fc85f390ba21422f8c55f0b9d17be2b484ef09d517b63c0852d0a5117ae477855d0baf159c2b4827c867f0cfc47a45d391e623bc29e859f03be1ab2103c8f90a6a15a43cf820704f9173e3a583ac8b9b33e420f8cfa845308b411485c88b9723c431e81e7032e0a022e4c8f90b76269c3d145c791f620644d0881a8b7b23bc0e581e10b3d16ee3cd88f883cf23c420e81e70c79166e1a0833904fd165647887070bd210722c7c8f111de1c1c20e84d70bce14f4140458d990e32241ce87dd11f1162e47f888f134e225a1b5c35906d5160e426899910a915f624788fa88ff11fc47f40af870e02bc1c64563829610f40bb45618ff61ff413e455f878623d2247c8ab091e23fa2aec8ef0b42071c2adc5ad050115661f083ae8aaf16344764555822606b40bd40558e8e1d2413e405380aa014c478455391f21e844d087a2838f23bc2d081c70b3915463ce88f88a9f205447d454d810602e22a5c4a9071214ee3ec87df0501143632b890a883b18e44784417883a250c20b405580aa143447b453985620e841c445318b8e172448545278a6a23e2191c32311ed149658f8b348a47261c2d340eb81d623ba290c7a511f1134e45b84d2835323c40d489430345147e2ec85d0853f34a414f8d2a8a37072c25f439d990e0e7464442d1875e25cc1d5409d813a0b44477451998b231ba28bccc3053a3312288cd4b0a21039e477828301cd14561ad83aa8a270fdc23d44dd89ba3552288c4dd1aa50f9e3f983e711ed143e38388f289ef120c4aa847a89eb09444a9824c89e30f6447b44e98fe6141c26b44e78ace14a2272c48d08fd138e42889af109d1386324864d1215137e3b489890ecd13766a782a11aa1135e26b88ee89ab23bc28384d489b71a0c340827c898f1e1c26344d991ae238a26bc59d1322167a26ac8ef0e0215ac2ce44d3917a242a268c1e30501133e33f867d04f9130626088ec899b25d41d644cb8c1e214a264c1a104f9131e3c2827c835306a447844c591e6) (ReplayFast.packedGroup 6 0x180e30186e284df09bc485480782b2056c1b546178a7a16ac2d446138c2e184c13e472d828e09ea390c7210e5a1c7a306c8f110ce193431e46098ebe1d0c11585ca83c31834304827c800f07840f180068807201c47f840311f9232e3fc8309093623f2464c11102421d02463c61910da212a11ac737046a153a462c60f0dc50ff61fe83f711f6230645485a48113022447648b5836222c601a8178915724bc1bb448f891a123c2d2454d91da09a42a648a5856e0a8a04ac099012a11ea450c8ff091a076c23f48998dfa23ca44bc8ed04d201dc05c489588020ffc13d417382e6251c0ba489382fa22460d681b104fd223e1ee83b6882f105c47e448f891e23ea367c60f0d9d21d6134811102e921ce47f88a70ff21692437c5710a51200617682ef04f51ffe3ff880104f921863ff885f8e621c7a41ecc93192a0e7463d883b98ba319a19ac33511e9030647680c1125602ea41cccdd19d911ae6698caf08d520ce6458c9c9063318c63e47bf98c631da3d8cc3b18a11eae6078c248d47303c615469b8d461a6a3d4cb7117091e9e5b88b8a8f4b17fc5ad47a3968a2d6a395cb4516c1111e2238b3485830b0458846db95ee2c42350c2c1161519a657b8b0a88d3103436d8c3c881b0f7c3508c2687bf19a41ef840d08d22f5a334c66918210f7e37883df0f622e72378c6930f562e1a349c66d0f522dca336c5ff0f4e2d722ffc5eb0f4a2d1a2f5c4470f462cda103c135026616f4477855d0ace17ac1118206888f102c2238b2088170b042058b0c86370a34009835506350b061f982c115f100a6007800d0516012c169802889cf0d043b78777067217fa23cc655037a1bc21f5c7870a560a3433a854509cd0a4e439872a85230a4c148405b87d6016a15fc2bf0f7d0c5e15f8a87062e1a4c54e43f3857e0fcc23c8a88853f0a7c33647bb853e1eea3dbc7b70f7520a667b8d06904f33d4683481d99ee341240dccf51a09206666c8ce8902f33646734815994e11ca409cc85193120466418c989017321464b48099906325a3fbcc5918e11fd662d8c6e8fe730c462347dd9866311a3edcc3118911f5e6198c488fa7119460d431d97220c723e8cb9306391f3e5b38b7c8f9b2da45bf47cb967a2d423e4cb3f16a5002e0058b2c8f87002c59547bf950e0fca15fc7bf057e297a3dfca5b14e50c4e6ac831288cf355c18944219ab23572204cd571ab90b361668b1487ab0b34589400b859a002c58b42cf87aa2bea166c7bf0812119c21082cf059a2b123dfc3d515fd1ef61ea8afc8627356c18944dd9a9a1372336cd3d0cd91eee69d866c8e2b34e438a47b99a6e1c5214fcd13053d1ede688829e8d4b343c35246979a1a1a9231acd0b0c6911ce65a847288db32cc23645179962145c34b8cbc8a2f145c66446db98461a863348c0c88cb2f74232445397b6114a208cbd908211a6e5ea840c8cd311a434d86a117a619a45f146a18d422fc234dc69b17fd0c765d1831c87eb2e841fa43e3973e0f8a351cb9b07bd11a63d884690d462e6436d8ba88d471a8c5db47b197061eae5b787a996b21e9e5a187a596661e8e58e84479612102e1608af487e72a6c18b42c18d260b04223840b157a2a641f942c185822ba2349ca8508f3296c53742c393e60b0a1f7c9f105850c4e23c831307de359a189c3131add11e623c869307de3592349c3131ad90a7e14f8d270d26347214fc29f1a611a963528d250d26346a352c29f1a5d18d631a8d230d26346231ac29f1a5911ce2398697198111ce28b8ccc88db11b434b8cbe88db145c665446b88d61a5c65d446b8a2e331a232c46508d619a45f5446b8d422fe2232c69b180d114e22984650cd22fa2232c6a117ed114e34d8c0488231044229866917cd114e3508bf488231a6c601440d881a10443348be488231a845f9440d8d36300218ec31d081a1b6c5d8440d8d462efa1fac47307ea1b6c5d743f58d462ef21f1c46d07c61b6c5d643e38d462eea1efc46b07be1b6c5d543df8d462ee21eac3d508ca0b3c560841087ab0b045764317862e114c20683f5157d0c5e1608aea85870f8c31a831707be0b0c1ea86a487fb0ff447e43e9995a0f1465543e787ce0fa447745ef89ee015413e85030bdd14363e387c30a1a12a2251c8ff0936128a369cc871912163436947a186be0f7436242ad855a234c46f4073851a01dc039463987761b1a2f6c5f910a6116c47b429d853a317462f87910fc21fda28fc28d0ace17b226cc28b0bdd0d2614a851e80f30a3403c834900e5013602488f10096013447b886d0c71043614a815102420432004c00909b11e7e1f385148f3b0a3427344e989d223ba147c289051d1e6e32a81bd152e2a542dc85b30de203fc4764783871a259c1c7462d851a025c1a481d30c591dc6033808f07151da61c8893307151626476858913160b7225cc24f1296094a21cc3c1055a10e425c417982ee24f40bc470b8e16002443787f111c5120624088fe89bf137c47b40b5852e02d231ec63d11e1190e32188f08e27120447f447b88f623fa241c48311fd104e20988fc8d5f1abc47946ab8d5623ca356c6ad11e5001e00387128c7f18fc47846418c8223c21b8c37111f11c7e000871e8ecf205c47d475f8ebe23da3b2c2ad097102f605e88ec8b0f161c47645858b0a23b22b2c2970ac91d8e3cf88f88547))) (q (ReplayFast.packedGroup 6 0x3c607880f31211142e081827e80af015c28588f6922700c40a4817492230ad41f980f5150122ee24c891e86df23e41b7897106e11d8e2468370834b23c408d81ad03490a6614c8280879723e445683ca8a4323e4290876287df0fbc679882913ca24421f4c3ef07d2244c6228c57187e22ea167c70d160e23c4579895b059e2c3c59141df87de0fa448981de94330fbc488481587d22052235c91307d211aa31ac3ef0c69145e1f485168f7b1c343de469b83221a6a1efc70d03220b0c1ef8c2a8823064420846938e1a0b0c3498b8a88a7064422947d383221f4a1eac70d07a9285e38682ce85830b0c38682c0859b1c34166440d8e1a0644161840c8f4b1c3416187a48cdb1c34161866c88d30b0c386819108d23142350c2c30e1a1a82378c70d05861bc250ac2c30e1a1a4c5c244478e1a0b0c223440b8e1a0b0c20543f38e1a0b0c1f942b58e1a0b0c15a45ff8e1a0b0c2ff8b608f97002c3e547c980161f223dbc3ef0f6d0a7e1f7829e8f770fbc3dd46a587de1a9234bc3ef0d2d20664898818902f244c40b446d87d211b2239c3e9195211ca509c91319a928464898cd6941f15b42b7827c941b15b42b78318941709ec1b582b7070d282637482ba940f05440a9827a82b715a430e82c682b305640ad827a940b187c3614a0390b2216c485455d91de04c427d855c923b0f641d542bb8e02186437140bf857623f205ec0bf123a02f2500c77f0f0209f24ffcc3509ce30da4fec8ed078600bc05c49fb96d6091c5b649f991b612e24fbc2db05c209ea4fac8ff0cf622fc38d49f38cf623ca480c8f111ee21b40c189008d8f0efc36349f184be12e24f7c14509d527b646d88c693d72a5c2d98a9493d323e462f839d062d279e3ff899904f927966818ceb19dd0cc667c882f19f50cbe197833112110abe19682af065124a647680bb125202fa2a6c8ed006e0f3c2a649e3984223dc6218c450e0a30a44f0cc09182512ae1df84aa93bf13743dc851113a1277612f84b893b7109c47e49d985be275e1e184cd899a0eba4eac1110441266647d88a70f871c8c2a7400b8e1a1f0c005895b1609002e1ea800a9227333c2018cd08e1b2ae408a8aba87df1c3447b88fd1a42244c4cc42c391ea0fbc01d82c28323064447a43e987d223d24e9c3d111d927466af8312939f150c2944941850625024e6c06700ca02f24e5c14b1393113c21b49c78c9e2bca4e2c8fd0572113c20949c3829205724e0c1a1033e1672417c82f105a0a024dfc3d3076d117622e845110a91da615883970ed103d654b80f5152915062a088f282bb00b439e413982ba04e42ce49bd8b4605c42ce49bb91fe22fc49d49b9917e129c1c848e991e614f447449b78b5e16c4485498b91de16ac29e85a0879723e41e585370aa114864c58520846308dc1188762936b23bc14084fd0ab926ce47b88f110da141c1628608936323bc2d5853d0b452696015803f0e79268e22884369343150c3ce499d87b223dc4368936933321b4478498f82aa262614184f48fcb23dc43685070ebd0f463f283d111e91f963f288f8930b23bc27e85b6930300c439e45b791de152426b45b58b6e16d4485497f85d225f61ec83aa923323c432385e70c850db647886470bce0db245dcc5503bf31b463f8918839307240ef84c4801322ec004497b8c8e0a020e6c6490c7906de0e681b7098925de5b586bd16d925ce3278b070cd10c5e63382bf98f6323a15ac2bf056a0c5a4acc25f12ee256448388f707620f9c25c824f11e2187c43688f5006e0f7449b88ef0306141c30488f3026a25cc477497792b20eb44b388f492e714f42c784c50b7202ea4b3c2e105b625124b2cc3f12c7304c61446619632198458d495f8dde0e9a420c847108216924aeccf9105e33ea02ec0bd00ba02e24adcb19036a2c6a1d2cc87074a32224acc3c311e9255e204846692ab2c6432e8b1a92a3129c24d893a8d7f2d045a443ed87da23ca29dcb6b0d7e2db20f1cc870a7632220e5c1cb036e1d820e7c1e3039e1d824a5c6ad03f61a9a004c8690011077629081dd0aa10fb62f383ec9293117447842e785d60b9c13d494784ea09424a2c1d103a609ea3a1c8f70e86268c24f494184c204f4128493f9632195458d44bd917e152425e81fb0d5924ee2d389af0e652466409883d102a328c40b846d123124e604e8386925b1acc4964931926223f249bc8f707ce0f743a1850711dd24d62598376820300cc13f4087810e14dc05c40ff952e2a5407f810104fd24ce2e8827c92630adc20b492d8d72242a2e5cc7f1925060e098812d0306172a0c8cbcf05522f420b7c19102de1312495c3c3075a0b8416d8398924b09f4282863c923f0efc1d6491b89ee2132481c90311ed246640d8cd71222245e671891599e23402489cd1f08ba3482488c7b70d2e13743dc84090a22119a487c6b7050124361428908920f0ec44b683ac920b2d245af490391d6268c480c8f709fe21b424f48eb91ee13fc436874291d31adc35645418d6e150435648e591de1fb447785490a0e1672471c3bf076107fe2a781ff0e690936126894904a5238647785ab0a7e168a46fc48d08f9237647685370dde161a468c61f09d51dd637586028a4f1dd43b9890a894312841e185ab0a4d0aa61e582a911f1233e431885910a9233647a843d006e0bfa433c8690e39) (q (ReplayFast.packedGroup 6 0x20642064469903211a257bc8f9115a154257ac89d136d2bc647c827f09660a9c1bb4299853209fa577c44311e92bb643682c510ad2bae1e788f895d31a7434f85a28bc723d41a783bb0b9d0126024873c83fb178c2e881fd0c891226244876494a321b45284ae7846a0804140406b872201ac1c34ae58936129c3934ae386d609ec40088a4922f0eec1a183b68feb304c61786310fae315c3fa8c6b101231fc40a8c9310362a1c48b8a188c6330bc3184ae18ad61ba43714adf825604944788507156129c63fe8a7095bb076c1b1809700e51afe5bc8a3f0d761afa10cc57d1152086256dca2d13b609fa491c8f109fe248a331cb190cc62c6a56cc8f10a0e1c040f34777986a1ddc61b4ad799b6337a29ac9db0a692396472870711dd2b562458764954b13fc325863c8837106c47c4a25800a0a0229aca2d1449106e29a841a8f8b23e43e28aa48c03047c09286010bb217a44994ad38ce619d413e4ad191ee1164028831e9207060c4814acf85920b14478825d09712b36562842910a52b2e22c88f6959305240144819972e09b45ca42cd90320b344a78b0e859b0b34593494f96322c6c583894f16092b1e626835f18952b1622d88fc92671ffc4994ac3869e247a560c57d114e0dd22dfc5b90b7e0a02247c48f157f1fe447d4899851213d444c49bd8a9226f2155c2ab054515ce2b8857304f906ce0d981af121114a62968528957b0b8c1d64abb82aa096254fc34307b22a7a55ccaf30db62c8c592895b160a19a255bc761156b0f1447a4a9f85aa2a7a559c25d128a093a0dec113037a05ea558c8f1058a1072557c6fd0ad6168a462c8db0dfa15ac4624aad91b60b2437e8aab8ad61b8a554cc8f19221bcc63987be80af097c127405380ae014c4774a7994f20b1a553c08304312a96392852089b3048c26c460580aa1812551c3c112112a8612f824e953f0eec1da45b791de1fb42db44d989ee1362497cb6b048a2db21bcc8f906ee24bc1bc4a79807623d2509c8a70e31246e42e891a8f9b1f345b18b549423097c13cc1d504b109be13c826e8567004400b836b05660f641c3471991fe16944cf8718902f2a0452c82b48a2f0d6448e447388e6145a208c473102d0f8e1f1841087ab0f545934819859a2ca228bca11103111965088ce488a7145c6458ca08323114c0c88465183925262298c1890e3114c60b45178a2e284a236cca508d9195e1ce88f903c6196c32b86d288b7116c47b8871129128e62b08a7892df04a44b74a0984be251412949e793ce23ea4b0c56b1411232e20188ca83771dec0dd455d825e157249bc3d905aa0eca25ec4bd11e523461ec893690c3186446846f58ad61bd42d784068cdf1e14430452f8cde14bc43748c98276232218dc00d06350576024815c91cf14044b044158ede166c3bb829881cb33e467d85cd147100263f58008815b23f405680e5082921ee2be887b08fd1ca615488e70e511b6e3de86da953b0a2437e8250871f0d0c1ec82b9071d2a6e1f383b0953323ec4538234952722fc2d34a9187f20fec13d4a8f8ce21692546c8a711fd2a2e37d867b0ee92a261fb88fc950f328c2364a8580aa23da53fc507083929f6027873c94f711043b24a7984fa0b142f4866714e129ce53988fe94ef1fe4453871894eb23c437d860894e71dec456866b137529c62ed85d082b714040ad4a4f865e0c1a514c8f111ee28a43f2479d8a5a1e7249dc93b11fd28a639889b29247192c31f41bb915a19ac51441b9949e23ea075c1bb03722422074c8ef01d2248c0754a6f8ac2160a40ac815102d29a66058c1282bb04fc0ae433d867a0cfc48445098816111c292895b1609015e02b850911e1019603280690439299e6478a659426327c28b4825904a33ea073c8ef00a2039a4c1c07101260872036c06d011608722abc8ed0962260c2ab497b8c9625ea531c60f0dd6297c3714a618dfa1b8a52fc6790cee09f207bc021003e2a5c54a80ff01ee23b44f588ee93a3336c66f8cf310521edc26e89d10a221ee44f2c9e50d2d297637e88ee867f30d419f8c3692df1584391871e867b30dc61a833d11e920ce61a896f186d11ae419846a94b705f4490817a94af0eec47c46ab8d5a265c3554a558a7a23ca529c145029209ea05ec0bd11d92946162884a949f178442e854e85c70b8c47a4a4d81a609fa525c8f316aa1aec5af8b74922323b4536891094931a5c48bca11122d18c631889e2834f069c4784a47836205fa522c34f148712342424a4191f617742a7464791e2191c2f38640947f2dec5aa8b5e947b1cf413d46058a0a181427782c6947725dc29d82809473108c48449618c0a1362180c26102ed070e47a830312c20c020dfc1bf0386242251bc0970e7d28d66498a339a02328c678846d146328446714a2f92c20dd229ac535050128b621288fc945719ec514c8bf1135289e296872304f90aa615488f4932b1bf43534089932a23ea042c08501112896417800304fd26563b389950e69288e00183a104fd288601b8174943f04842094a1d822209a410c4a1b81020dd2264c16d044e1322455cc1f1882302c3d546f9877e0d4c483461b817201b405d41cd91e21be40e641c596322c6c0de81c504fd0d161a282a51156186a2adc5ab0ab526360ba809b02ed25c64778407131a167a04fc219013e0872079c507080d) (ReplayFast.packedGroup 6 0x4540be4307860e248418246f18de21a6a5cdc81b1462245648a881895f709740ea8b9a95af097457d482f99f220bc67d4aa5954a23c2554cc6918f62aa456b8c8e973b009447689d911e9099e1338176972715cc13e8503058d2e2e1ad83c3076d2df6017873c95c709f4563c5450a5d2ade3828c0894531eac3d849c986b60f0c44749a191ea0f0c17f42d1875e0b4455b497587860eba462c8f111ee23bc28389910fda23142b38a28918b14fc262489f899e268241fcba312ea2e4a3f7c8ef0fda15242d14605913e24ea293cc350a4e30da2e8c4f30b5a1622273c4e704f914a633d88c489cf0a2c2f7444f8cfa10c62f485d0885f047430244298cf214a21c4cb050fde23c2012c42f085210c42198ac5173a23cc012835f0f021dfc1c988490756012c4d188fc80970f9c47b88ef11e20b14283870709d2165429e80551365009647d8b9d11e6113c4e488f708662e9c5d48947114e1fe4217842908622b1402284f5131e097438c8733108220fc4dd8289023223c412788d711a622dc47e81d103a6111425383dd16fa2b1c57182d105162e2c02980d1009a079c31e85e9144e00941ee88f506062a8c1d18389017e012c29384e70c9206f25d4c43111b62d44439444f973a23ec3fc88a711e623bc2198ba7089e272447b842f085210c4562804509ea097438c873310820a24127883711fa07440e9845115c623c4599828b1716141c0128595083a1a7c3ce850f93ce04543138174889f23bc2188ac511b615ac37e887311fa113c228835b11ee23c43cf86190a0e26c42878608974f075c33d825d049d0f5e1eb83b9075d259661088f711ea302c3828964974b23c40c188ea97470f441d64ba18c2a17a45384b9d91fe0d6c5ce4b9f80aa217a294c5470a512e765ce81d511fd2e76217847b11fe126c47e4b9b850609625ccc3e707ba26d217cc2f902f11fbe35087ee883713fc20d4b978cba05e25cac6770cf2015452f856117212e4e1e883ae90bf1c8c3fd885e97231c8c42f49df8d4a277a5c5c98111e909be3f4826e970f0e9413f83a1990e0e846444b8583b21d023f7c525138e142238ec7ef0e3926d64d889b4826304c44da4a23990e32241d28a2303c52e0e29689a088371f1420d45518e4615425bfc22f093d195632a865d050119be391866e826704d4099855b0b42261c4d8424596d609145b6474182221d020cac35b061105c60b881950c7929e602a8a7891bf23fc1a788de907f20fc42285a4939310bc21484310866272447e4b7d87a22b1a5a9c34306ad2cf61f389b2923b0dac1d5484986be247201ec30d075d00ae015803c8a1f23c42188ac510920eac5a888ef0a1e1654274854300a9127e47b849f130e1d32596c76f0501096e12d827304a1251e12d8946964f23d4018873d061e0c0a56bc39d18b91db635b86b5125a1db41404a798a0a29e23dcc7b90a21041647a810515460c1a082c1091546242408283b4958f0f741d74a85964e2a123facac7165a1fd21f7cb2d08ca2b5c1f74509964e296428449d1965a274250ccb2d07dd0fa65638b2d07d1077e59681de90332cb450c47b1958e1ec21efcb2714b220641ef469394b22c9c34947f7958e1fda28ccac70a310b0652c82c08f4b296459387a48cdb2964593866c88d329645638b2708d11a8652c86a08de3296459386f0942b29645938a14888f296459384468817296420542b594b20ad2292cb270a4917fe5938a590bfd1f2e59387ca80172c9c0058b3d16a5137659684dc8a232cb42884b7b958e315259dcb2716752ce65938b3896e72b1c62b4b71811a01d603a873e8b0f23d42c3830696df01544b74b698a46168a01ec03d0e7916462b5855b0b21161e1e8858696cf0f841d54a4f9546293a5b0c03105fd243e35a890e805300c40144b5d806201244774b5b806201225acc7ed0fc92d461ee851491c323bc2b587ed11c226d2466c8f507862332206cb27158e296420687b1165e11a24efcb2d0f76277a417cadb052e20ba5a3cb7716821e8a10ccb3f04312d1642e860f10992d0e5778176944323d4577885d14412cfe453808311f12cde28381c70c112cd61218908966723c4283886d0c791e9e3d383e2951f23fc4548a8e949b010402f81a880c3023c0308a4c9663028411049f3893627cc47f4b2f983e20cc6104b2d91fa351c2538d488f932c9c59d87c896572d9451f42478c261c043714245848e091413f4b2985c60eac1ec83dd11ee23bc2f8856b11d9050e30f814311e12c9e59781d716612c861e183ac8e87047c47b85050e852c7e1ee88ee8e5b28c4678414f829e1cb258ec7ab162f1ea434d45878076161a58ac7bf08d52a1652c81c501ee14223a1ca850e852c4e1b483aa94af0d7c3bd8a570765244652c88ef150227ac20543f394b20fcc4884b1190e230b21f9c3f3056a27ac5414b0d91fe093c0eb88f3117e1cca513c8f90a42289c2a94a1f91fa225415c8a1e821b22540864b0b8c421742584c1150a9d011612e81d50595009e022802706052a8e1dc8aa285330e843ec8298960730d42cd8c3696030f8c5ba8b8895ff30d457ec415186d2bee0ea824e95f327a4532476989661da41c6809104fd012e029804b093d179e2f386550c752bde47c853715ed0f8e40c83e28d37206434d43f590320fd23e8c8190fa10c7640c831c881b)))) (q (q (ReplayFast.packedGroup 6 0x2c6c0728a8103be2964161870d0bd516265a58a3489e3097412743619936302c47a8c7315e623dc61089650e0a2a7c5bd8c5d18ce31b463d8c7f192a204c2088a871462286466f8a651552323c3d883a507421eac0e287a886730f0c550831192ce13320efcc0b15e6285c1668b3b102e2ae459c8b4f16962cac5c683f510e21f243e6831d0fa62c144788c9b11ea31cc5aa846317120f8c6098631185e2dcc3eb87f703be2dec4b283391816304c3188b7318e6326c5798a17059a1f2459d881715722ce45a787cd063a1f4c61787d70fee077c5bd8965160a23c447a870505aa2a7c1888c5d0fb20d843fa4339983e0ce4614892f12ee27fc1f44361925e25dc511417b91e605ec01d88fd093623d447d8aef158a2f5c0a48145027a0d84465885105c62c84476818b061222245a8851517060f6447b87470095062e1718361164223b45f5874709e214520bdc14317ad057667c8adb19f500ee47d803b142623ca01dc15d11ea2b1447d817b08c2050c4d0815d13562b1447e88fb02f611840a1818b08b223dc4e786830ff62154467885b11e60f7447783d311ea15ac340835b08ae112c47d825d03aa1b5c3658259030e09cc0bc8909006e00ec1508bad0b1226dc45388bd1135273e47a835b0d8926864768037078615c443a884f912e27da341c3dd11de0b2457e88f28a4726d42ad852282f723f40c5815d135623d4171857102f623b2340c3c115a905ee22c88f706b61d243a382e308ae112c47d8ac504ba075409e88cb16522bec4778259099a1e7c479818704e62bf452f817b15460b245f3811505422eb442d88591266229c44d88bd136e2ba20c5c15d11f626ac56288f10c321184171857111da2b1434083d907ba23dc3a3818b11e51a0617185148ae323d401b89a0831723bc57e804a82bb26ac47e8ac515de23ec2b88ac502ba050c47e805915de214c201818a8ae323fc43980590ff21a0c340861910aa015456588f0831707540a481450945057647e88f513562c9c0c5815d11e5062e1ad88fb15de26ac562818b03aa23b456289ab11ea2c9c3a3874905c60d6c47e857105c61d1c47688f515de2b1420188530c320b24478828d112a2d6c4778afd11e515c64528bdf11e5062e465893c82bb09a41ad88fb12422bbc5628be111e215c45628be111e209a41ad88fb12422bbc3a3874905c62f9c52f828d139e22940ae81d9031515c649e884f08061fec31182c9051a15c40ec89f7114a062a2b8c35b119227dc452815c831709ec5ae873d13fa062c0f8817c82bb09a457788fb17ce297c4e7828d078624844648bdf04f602e40ae8570939f0a3420083ff112a2d740ae89fd0ae323bc0428571139d2f861ad861917c12f7e57788fb17ce2f7c47888c916b92f9e164856110a52d761468afd16ba09ea5efc35b0c322f82593c8fd13562b1447b845911e218641ad8be096472c8c59c430b86160bfa4d5c9ab11f6284c47949ab91ea2f7c01b8ac51356050c0a4814506c22f8447d846105c626824d5c1d515422f7a230c84f1356212a02dc955147501665778abf10a5009e47a8ac505c22c9c018873d0606009c02c810900b6118422f4bdf97be23b447a88f317da23cc47e8ac506b623ec4658be70286052409e814510961d1c1718beb114a2d44362827b07b20a340254bed942623ea5f5c35b112a0a345a88be98d8a0f640254be783aa09741274be593ee22925f1ca6b11da2bcc2928509127e18ca5efc8f317be23ec509c8ff0ff2284a5efc8f707b22f7c0a2814906c21b1447a4be195de214c46588fa97bf075412e824e97bb121c2424bdb944611aa5ecca2314cd0d8e1b18bcc8f531ea434d4bd783aa0974127447988f22c6a5eacc3f16f52f4e01b830093af0b544eb430b86160bf25e8c2e315de26825e7c6690a490b6647a82d9164d06fe6438c89170e0e8c1cf81be979b025c1c34afd8cf22e0a49ec851133621523efc3dd0d890a4661687d70a32302c6398c130fea30a46438c8907d21f7c61a8c2d0fae146460588f518e6304c3fa8c29074a2bf41f4420383da080c23f421d98e627fc5118c4310122dcc40a8c6b103631fc148421b843624f410e4bcb8a122d2a132c3b907822a8c0d9826514b52f262928b4a8bff23bc54089eb0bfd2f1e1ae8a52978b1c0453f4bc38a4a1e8a5e0c46316ea14944fd81c48533321c64483a505312efe1ee86c4826714f4099495792ae18d45dec7150a210a663ef8298976b0d0c1d94339983e30b46398af311ea302c609863118522dcc3fb81df07d22dec61a8c3711560ce43b78b4717791f663ee8c7315e623d460583070776304c62e8c2f0fea14641f486a3190e32241d0869b0fb22d1c5da41cb91de16ac0e585a0977b2ed434d4bbb84ba04f452d4bb9848a2ede0028a3a8f532d544798a6b11da23bc540832f13d628543d486bb16812ed619787a8968f2c6458d81c5052e195251acc7316c61afc5c683f510e22d7c5ba87dd185a2e2462183e316e6304c3fb8c2907d1118e5a58b46852328d440c428f851e0a442314bb387c62d2c5c48b4796aa292c5af8b46976331ec5334baf914e226a285cb8907c50e461c8806b0a150cbe53588ed11de2a044f587a4860f0c1c47a430591ea0b54551832f06092eb624b848708fd293e47a82d5149d2b561358ad4975725945bd4ba98b8e) (q (ReplayFast.packedGroup 6 0x3fe54b8a95133603fa483c34f077e241a4cac8f30a92265209fc2e1027d2d6e1ad87de942b04ec43a469b942a1a6a09fc13f16b50c0e18188ec96f72dac5b686370486293a17cc6fb0cca1b8a17bc2f705f1161e1ad88888607161c18143c596ea1e9a17fc8f5078a0bfc01884ad17452dbe1a783808d271f8448543e38d260f8a5aec187177528d66348a3510612cb66408a3518cd2c9e12e81d504a91e761df8499120d15162a2879c922b206c48a4b1f8a4a1caa2acc2d50ab10fc61b3836514a60fc2586c3e70d892bf616a83d90d8a145c5e38b0c95bf0d6c47a83d90d892b6e5188cdf19e233bc6808cfd0d2e11a215fc2bf08d90b3e1678b3895732ae459c4ad598822dea565c2d512f92b26476803704c202ea551c62316de0b22542c35b177d29d647f803b0e3129661a183bb076528d654f8c5c93fb27dc4c0495780aa138a4a0c5430095205e40b83f3128229aa38aca651a02337c34b8cef053e33f426e895686c323c438383608b8723bc38384e883bb042417e40a5814a077227dc4fb0b41144654b80f9152911a614f863509ba1c5421085110625105623487b1152e2a5407b8c35186e170c20a436387ca0d8a4e7c3d3121126ae14182588a5f150c29749a18d762d5a4cdc0050b7d25960be81150a9d22c6529824e915729ac4768af311de2a044f58508914b0f741d94317862e2992444c3dd076121564298bd108c1099e0d78266908711946784833830e09623fac3d905aa2e2a3ecc56b163e1b123e4c05508c11dce61a8773186d1c365358af317c614940028a848e13302c47a88f718421c145144683927e27fa2c4cc35186e1ddc59644f189fa25c2250c9ff1451117e678846d14610fa657988f1160e256c5e743a396f620cc455439f98522f5214dc46111f50906120829a86c317a456f42c387ba2f32147cc8719120e7c1d18908832b23fc24d819483bb0a3c22f419d960e0674582419984722dfa051c1d5049d00ee40184cf17060c62013c8f30076009c47e80a311e9062e27488f6822f0f0c26640a3958a028c0a4813d0315028e46d88ff06b6126c36283d3022e075423f848b175a1b34370825d13362b1412c81dd0d8a0f6447b83dd11de0f9c56282e113022c842668053033223b4250859515fa028a0eec18b089609cc484418b91b623fc24d835b061210044cd818a8147015453a402791e6009c09e81450292050c05188f511fa2b1411782c306d617ac24d818b0612077436242c38146009c0a2822f02920dac47a85eb027a050c56288ff0d8a07761ec81dc845f23d447680370786213c2b841dd91e223bc47b850707ce1c1c0ee81df89d214f4304418b91e217ac477870706d6062c44a86c507ce23441ec818311ee1f94283822b0b1e23b43848037112d06fe5c683f4804f23cc6058b8115e6285c16687c9167623d419c8a6b07e62ae459c8b4f0f9a0c743e98c9b0146097447e8d0917ae34cc1b080a311ea23f40df81d112ce08bc01388f5037e07444b3822f11fa2f5c69983391702101467c8ceb19b6302c53583f315722ce45798a17059a2cec5a78b5516c61afc5c683f510e223b44f587c90f9a0c743e98c9b11ea3424540850908c62e241f181df08b223dc60f829118ba0d0c1dd83ac804f13d408c82c31302014c0cc802686c323bc54183dd049e1b1431c84f5128e2d540e8896706d6317408c8b63099a0f5c16c89810d7e0f0407288f7183e336c0658b8d152a0fd4675850910e22ecc14842c383a225141b588a4845f17ac27a80df130106fe12e824e82f706fc4588b868147302c47a88fd0b1223cc0bd88ff11ea2bbc56280a3028605240a2813d09c60dac1718b2111da077447b83d90d89028e0bd88ff193623d46998cdb020e2bbc5c08c0b11fa2bcc50b82cd16761f245628d09067223b453589eb07e62ae459c8b4f0f9a0c743e980a309c60b8c3418b5519d62d8c35f8b8d07ea21c4117845908ae262447b8c1f150214242318b8907c60b0c67c8cfb084613c2161cc2d0fae302c609863116e61fdc61482e311ea31cc1f48291186a317417b8343075908be6058b8114d60fcc55c8b3915e6285c1668b3b169e2d545b186bf171a0fd44388aef09c60b8c3e487cd063a1f4c47689eb11ea336c4908d09160a077447b8c210e0a2a7c61687dd188631745b98519045e2a0416183608d070974127458991de2a0c2c48149028a17aa2c4c8f304ba16246998b8115e6285c16687c916760ad455c8b39169e1f3418e87d319b6248422081071a12326c1ee8339049e13d44a386c516aa29ac0e88967045e04641b584cd07ae307c675898105ee2a8c07280cb186a18dc54a8bcb146917ae1ee836b0d8916260ea824e89e3133412d8aa2858714245d9422f9592145c4a241dd91e21d1c3a48507099e16545c180548147302c5c08af3142e0b343e48b3b11ea05ec19c8a6b07e62ae459c8b4f0f9a0c743e988ed13d6326c6998cdb0882041c47e8d0909e2259c5aa8ceb09ea133408c83b905ee30d405184591312096c60f8a8101ca2a8c28486370b11028e47a803b02f623fc68488fd1a66210c19c88ed09e2259c26683b9077613d408c883f11f6075c6758b8313d629ac45389af19b61104577825d17022bcc4788b050c3a185416289e700021c8c4b78115128a1cd40ee822f14b6260432a80a301be) (ReplayFast.packedGroup 6 0x25246164147828e1d0207ccb5511e62d045828af314d60fcc33488ed01f223c2298ca970a622a5207cc70d0f4603e20cbc1970c7d13960ea84e481e32e74078454791ea0b7c46644678cca243c34244098812119a2a2cc2d0fae23d428c8291043a25dc3d3450d838a2c8a272c34709c913ee525850a88fb1944329890a82e323bc478817109f504e647785490fda04e45c943f191be25e41f842d992f211f20e3c7a3162e27ec5d040f9962e25dc4fd8ba1152e2a5431980f9000a0912078c8f501e2071c16d82e10731071e0e382d881e303c447941c791ea0f0c26640f191fa03c40e388f505b214342a2845911ee235446c83c3006e009c2a38897099a0b844fb88951191151e13488ef0fda1bf42a484290b6e2abc4c285030aee15fc2d885b30b5e15840618083027a154c50887c70d5212a40c38a0310462ea22a2c50d11ea0b641e181c7004e23c44778ac5007a23dc1b088e5099a15cc171853f8ff62dfa01ec8f505aa00f2286c8f505b20f0c2c3449584c204f44d541dd91ea10fc0ee445f920623c220ec2b50cd1071e47a82d9078600dc56280270616071c16c88f5083a07ac0f489f71391107616c830b11ee0984187824d051217c44ac41c7838e07ac0f489f70999071e47b88ef0fda0984275824d09720c3c0a1828911e217c45d2850716b2079c304872f095206dc0e381c90a7e23142b285bf0175103e6218b388547076c44a81db03b227dc13d84ad05450d9e1dd83ac85b3075416c88f2861f0d941b388b085b3009c18788ed05b223dc22188f111fa115c22588f501e2103c46d825d0d0204f412c827306b62e244e786c488370d6c5c8440f84ba12e21f8c34f09c9016e2318bc116ea1494002805a861f2a1447a430d99c233bc6818697053e10245cf846685ff107431e8ba30bd2196c2868a2685b323d416a8514853700dc1e180b881e3009c17f80f1114e1fe451588f281e323cc0138ac5053623d401b82ff061a23dc1f8811d05b223f45ca854701e10aae1cc825881e323d415581430c3223c42258457128603c2155c8f507862b1423082e309990a8e151840f061103c63408269051a0f0c01b80bb01720aac042886f11de03c409f8495090e12b444a81d90e250c3647a829b07860b54183830d075d0c2e47a83c3061d0bfe16c829b11ea00dc1e187d1112e05140a489f7095d0b6616c802708be0b6414d802711fa0bfc47a829b07860b6401b88fd08b20c2c4788aef0c3217b4201819485ff23dc47a8037158a151456282ff0835151647781950806215442f86d70a890fc642f889285b30a6c56281d507e2075447a829b07862a8416a8307028a052418682d887e323dc5508143028a052423084ad0be10c3e16a8307061a0c3c1db89c307e10b6625683b68537009c14d82d908bf229c3fc8a2b11e511263a3866e85b30a6c562802715be23dc47987f9114e22fc44d867d0cfe0154230814315ad0a6e5c788ed175a009c56288b908060a6c47e802711e61164478861911de1c0447688f50e0a302c5798a17059a002c53583f30db624445928b4f0f9a22ac5a58b65147e1f4c4f58a81088630843f98bb31682118c1fa8871185a310c3fb8b55184223d434084550892100c22c88f10c322aa45bd81d5160a1c142028cf919d6302c53586f31a121e8c3d38c1318522f5459d880b05b2117a14dc8f711e623bc3f6856b08520a6c37e85490e3a16dc3f7885f0eaa16bc2d8885314061f1c41848b9832a23f2418c8b90f81117e47a868116f6336c20089791a6a2bcc44a84ad114211fc62e848718ce293c6408b8519261bc42088709103620c440c8c8f08be34025e3c7fd0cee17542f28b0a976719945704b91893611ea5c7c1d5171e23b45d68027172223dc22188f2971f23c409e8b72888723bc28387070b6d0bfe47a8ac515f623c430c8461088623dc2f182ff11e5110e2008b8e8837075446f8afb11e223cc17fc61908c21d243a382e311ea10a437d8b9500aa2f9c2b082950bd22c2c2218ab10baa203c17f841a95f704f457d4bad950a23d25cfcbbd0c6a33fc66d883891873204649471d91861c725c2cb1903822c6a234ccfd08d124a65a08b550d35219e46188669127118442a87490ac112066808341868220ba155c8ed07860a3413480370c3602e4494808510de23bc078813f112a2e1424089f704f607c4155889289031254243848090bf18845cf82c88d171a2c34244298ada10a214dc29b0c42217c1648a0f08512cd65b58b6d0c6e2cd25d0caf3162e1a6c29d847988f22c6229accf90a6a33ea4e8c46513a12e4647a82d50a2b0f6428a4b8f80520f8425686c4807b00f41834b7384ba093a50fc013001e287a099c13311dd227e094811d113d04360f48013021914a637585288fa307545504601825619f430041918fa2064218ec31d03211f4e3e887d289bb0c743e9442189ba1082204c4dd08111fde5b987f696772dcc6364b3996e631aa1eac3d516750b361668b3a87eb2e3c1fa4b25964a2ce2253c4a711f9148e29188ee971b0d6c3ec4b89975a23fa2e8c5d111d92dfe3bc8b90885f047c2174b5996b223da3a1c11d0e852abe55788ee89b3047426c496f824625ba1a2c34511f11a062208680959b199c5d04aa995de2b3220cc41911f91bd637a88ee93372aa44f442d982920b62014c1490051))) (q (q (ReplayFast.packedGroup 6 0x2e1c4ff8ceb0f46146462187a710122ce4609881518fe30a422a42438bca1754499410596d62db431b824302090a8e02c88fd093604245a0803d12b62bcc09d8a6b07e61b6c59188f316aa285c1668b4f16c61afc00587cd03ba09541b488f718161f4c47a8c9b183e342469a81950802101466d8b5b19d633e445584630f460fd4438829118ba0fc41dd88a1054627dc5b042918a8a0a4449787a68213021409d88ed00b2095447b88f5171a00f447986e90a6e0fbc1718303021223f422b826487df2b1404281dd00b209541b488f5007a0a7447e849b027a09740ea847f04b2084c5ae42658936089c374866506d204f457d81d511de06745c4847f0b9e084c1324339825e177c233421d95f608741f386c4833b1e0455641758dbe1b8442541398efa1de425288ef0dfa04e209dc19d04c22b1404281dd007a016412a836911fa126c14e88f50ae200dc09d817513ed0676171857082eb04f40ce413b827602540ba40bb806e0f0c05d429d8f021dfc164848084ab016407888fa843b23bc37e89b483bb00f422888fc833b09845e981eb10650166562808511fe067446d81dd0f021dfc1648059007a23cc5628085033a23fc0ee89a711fa116460f88f719d61dfc3c082c906be236c684867b1a662d5447d8cdb0ff2118447a8c0b10a61c9c1718571177e2bcc50b82cd0016256c53583f30db62c8c5a787cd16c61afc3e988ed0cf61dfc3c082c906be1dec594825d117a22dc42d885900aa1d2464d88ef11561bf455689b708c604f409986e507ea155450188710ee61fa461687f3080e2ba4621874f09fa24cc3fb829d0662175410e41dd810a23fc46d88f3142623ea0cec03d08a223f2042c03d010a09740ea84b8810b23d401e813d131223bc47f825d11fa116447b88f311f6229c042877b089226ec0eb84cf09d6095428181dc810b2e0401e895b15e6205c36d8b2311e62d5450b82cd169e2d8c35f81bf11fa114447d845911ee302c438800b0f9a064460f8c2d0fae336c09e8989150223bc64d8d3304ba3424639833911da29ac45589eb08c6142c609863118521fdc1f78b81007a256c57988170db62c8c4798b55142e0b345a78b630d7e06fc47e845111f6116447b8c0b10e2002c3e68191183e30b43eb813d13120ce445584630a16304c31887f7185231cc66d8c9b1a66097468480850f5610cc583819d031e095c0fa8bba87df2d043d183ef160e06740c78257177607b45b58b1d01090fbe34d87ab15aa2cec63f8813107a20545438a311432337c532899b0f62105461a8c37125e27ec2cd408599d62b5459d8c7f102620f440a8a8707de28c45328cf1133620a404287b08903222c443884a88b7310c3fb4455903619ba219ca6b11da23bc540832f13d60c2e58b86bb1251077614485b711d9046649487a50d762c5a042cc35186e1ddc2408818807b00f447e405b925613aa01ec05b007a021408c88f4839314ec0e3c9fb08f104661b48aca819b1dac3b6405b91ee23d401e808506d223c4479845b0936033454288ef06c210cc1848401023223dc02d88f2823323b401b83c3109e045a066c0250a8e23b2052c80116a1021647a803d010a0b54424408591ea00f447f808511e623dc3c088f10efe184c1af845b014a2efc47788db06c2015423088fa814b276401288ec810b116c01e81c7010a0da447688f5006e0984495830b0786151c12686c503ba02ec08c80cd014902160e388ed04c200f447988ff0f020d7c3bf88f5053600dc1e1808501760f0c49b88f711e22efc36285f111de0f9c3838507136607242de85b8862b0f0c49b41c7838e0c540e3803d11ea016c479431591ee23d416a851480b70da402d83150a29016e22d8a8511de0d8447885070e0e1b141f389c100b60154111875e88671e043bf888b110e0b1436043058d7e14344aa8b2284eb0974051422f851209320e3c8f5007a23fc3bf835f0f02116c479805b977e2fa201ec8fd007a23fc07888fa807b00f407888fa807b08bc57788f30e3a10cc22d88f111f6229c4dd81d70cfe19f43a08c0b15e6285c166800b11e61c745398b41169a1f3411788f511f6284c46d8b8109ba229c4dd81d719b611044908b5516c634cc08384331a12326c3798b05161e23c432d88f7184211543828ceb0fe600f453583f30cd22c945a486bf16be06fc02d88710a1630b460989e3073e1fdc59d8b2d1016324c40a8a8707de28c45328cf1191e20a451a88190e1234043898cf919f627ac21181c7060a09d4126474191da00f4430895711ed14365bc8bb70a1900f647a83c3007908be11788ff01e223ea117c22f01e223ea117c74111da23d41178037028a21d23a0c8fb11e61c743a089bb0cf609743fc88f50cb62bf447b439f91ee3084382839e838f29ac58288f116aa23cc54088ab038d196e4788443174e05240a285ea8867196c012843311fe23b43a089bb03ae19ec550436789320d9a3aac3dd0d8d1d0645388fa8e3b2e740134057928a015a38ac25d128a093a389c8ef150603e2286cb790d7e27ec286470d8ffe1c6236bca3b000609122dcc53d084316e42b2431388420c4a0cbc8f711e223ac27f81968d530e6424a466f98e6288c4ff8c9317aa2a1c6338a3118f633c464787148cb703c447d465380722e4a2cec5430b3919463d389a107c517b60ea84948aa7) (ReplayFast.packedGroup 6 0xfdc0ca48258256049408a893311f5208e0a089a28f130dac3ef47798a7623ca333c3dd122d0f561ea8b19059a285c579894d16350d2e47c834b0f11047608e8a78833b19ec0ce40858cce02122d5c5ab07c501661b580588cdf19ec5564631859219ba223c4470c611b0622386c0867304dc19c476d8ce21de239bc76d11f10d5639b88fa83b7076c1aa40bb817623b20ccc19911dd0a6e14d88ec87e30fc447f44e589ca23fa20dc41b11fd206637e8bb28efb23fc39389a90b491aae35588f28897112c47744298efa10a240bc77d158d0436007810c8e1b1c3415141dd83ba2ae2409c08106e51f6e00e801903891f1e011801f03891ed630385f28f6700dc43a47b191f20a9c1cb83788f5b15f44548b3f14391e9e19188f28f4b1fe45474491892223e23ccc8a315e91e3e196878c894b129447f478d91ee0c9c49383288ef3236c4b0477799fa34cc4ef47038e0600223b9c8fb0ff21c4a3b7c67111521c9a069c0d306f112461528370834723c414181a285d30ba45b343a991f212441d48a1a8edb02043b5c39b06e90c8e19188fe8e8b00dc47a468b91ee1164028868b15a10c8e19189ad13e91d0645487328e6f178445487368e3b236c15d422d845a08dc3a244bf948212fc39a47138afa1234393470d9646193c55c46dd84be12340ea8aa68d8318c42854139903604e210dcc9114c9024e040809304351a9e1348aa680df01bc049431b91521ffc44d4097812e1cfa0c7c097063506360c7818d063d1a2e4b48320871b023c033838c85a709ec1698a0714f90dce47c8a2f06e5024e47c8093145e1a2a151c7bd11e22c1c58782a28d372d244798b650d7d1a2e049806f06e50cee0298507067519be02a8b928487047c121465b87b20ae4035416791da288447a81670786186a328c2d511e918de1c88abf15c918c61f987bd161e2c8c2314613887a23d22a7c6970a9d179642e884c897b23cc37e84bc8bbf33e467d895d084e288a2eac8ef136e2aba2dcc1b10066259213bc277136d16de1a188888b5719b4328459b96ae1a6a2b8c3db07a606ca2a7c7bb0f7210221e4c3c913a50d56006835500f61cfa292c3bf06860eb21f1c3f30f7a2c3c59186690a4a118c5a083e316a9151e21e89ca829f053c21e84368a8b23fc45387ff0b490aae14182aa8a1b1bf433d841e894b136c2d2448191da09a414d446d8a322022233c09d0e7d115e139890c88ab1e343c780888897167c4c984c4889323fc453870c883f1bac555432391fe19ec54940b782aa10da055c0b70155011e0238322882b23ec202c85d0ff2153a1f7c423083e2422055c0ab0e750e5653b88fe861309fc196804706550c0e2528ae283b3076446442a392b62c8a148c82519f109960ed807284ab014c4b8421d91fa126c4e241dd8db62c8c4b98b2483331bf41ca413b91fa126c50f413998e6266c41e8a6508da2b6a08bc15505062842084c7f91455041e1af897c820b307c47b87f30fb630d461b8777185a1dbc4388a3b01e32dd41fa40859166176c3458a7080b32f9413d403d8d6e14ca013c03d004e116447e4027804e00f402c81dd020a041c078877d0ef20da45778d09010a256c47988f7183e1d2402a88f51816297c47d87fd021217c447b410996b62bcc50b82cd001629ac1f986db16462d3c3e688f316aa2d8c35f87d311da336c47d8c9b0ef634d437988ef150222ac22186fd0fda15ac4f58463160e16dc4c2813307ea1d3c1988871186e30b43ee8c430fee042447d88b30bb61ba429b823508cd04265a083e3182630a45ea8b3b10162054675881b103234046788a31150e324c6408c670f6631744ca87990f2e07942a740f181e223ea083cac503ba04145778085127a01640838369119623ea083c05901e223ea013c03d004e116447e402780b200f457d81dd11ee04246058af3142e0b34005803d12b62a0415a86db16462d3c3e688f316aa2d8c35f87d3158a021402c8027020a23d447d8aef044e1d2409c8d3519b6326c1718c1f020e342447e8ceb08ae126c0ca8117080a23b44558cf908c60fd4438813b04ca23d209dcb410f460a442728c5c8273221c3c08be682132b1404281dd004e0414577893d00b20a741b4840311fa126c1844105807a041422c88fc820b077402c825506d223ec08487ad0f6a1ecc64d877b1a6a1de4379803d12b62bcc09d8a6b07e61b6c59188f316aa285c1668b4f16c61afc00587cd11da3424562808511ee307c47a8c0b0d021f4c09c82e30e9223f452f844b08ae126c0ca8105080a336c5ad8ceb19f223bc54088ab08862abc37e89eb0b56118c583894b0f4a16241fa87a70fe621c4609863118521fdc5ea8b3b1016205440d88191a0233c45188a871926320463384e518b904e6476836911961de43be82c9127a118442c885b11b223dc3d687b50f6623cc57d86dd0daa23bc09c8aaf0d4e252c2ad89b703ca1c940cc88af0ecd042601e810908b223f2084cac5010a077447d805904aa0da447b8c0b007a256c579813b14d60fcc36d8b2311e62d5450b82cd169e2d8c35f810916822d245af88f50d0223f4225845705460a74171810516ea0fd4438800b0f9a1f4c60f8c2d0fae19ec3c0877f00aa0b243a4824311da097464d8c731a1204f457d85e3116a1554181895d171a33e467d882d04390c0e4558cdb18ba)) (q (ReplayFast.packedGroup 6 0x19fc5c143bd895e23d2135c49304d60ef43b2486385be10da276c3e707650b1e27682c6843b2a2410e47d583aa0d1a3e4c5e9132e24923aecaa5132e248a366cac500a61d740ee46bd85aa145225dc5e909751ade35e88f28b03321c3ea8c88868f0d1c35b4559984223dc3eb87f3156e21c219bc2d511e9077647b83d9066d038e09e898881c300cc061406383ba285c1f98a6b00c623fc07082cf06b6038c0ca88fc81c721b436686cb0be2118447d40e18dd622bc40f406380c6077415a8a810f4223d2067c94500e5018e0ee806307e629ac4ec88f480c7218c0ee82b5150209b4070806303ba0fcc535886311ea0f0c4b380ce80c709b40ee82b515020fcc535886311ea0f0c03188db10c216042ac88f710da125447988fb113e0d843e440e191e20b3c37584b91312074c50340cf83ba0ad454083f314d60ebc07089c31289018e12980cf01c61b14275803700c6030a458c3dd06b20eaa431c86311e9181645b860490c707741f98a6b07860b6c43181dd056a0f74540486386b20eca410c7f90bf1207e4788b050c9e1e4a409c69b037d171e57385c68b3f16c43f4859e8fff097445841cf893a073c4bd444d978a23c2222c445089a24223f3c8a711f51f76259881304fd0e261c487a289472d5437843e393d60f8c40c88f28913005c00888ff07fe128a216c2e315de10b42c1426384c6110424441d9880207623ebc7d70fba2cbc61640f381e623ba334c3f30cd1185e47b88f10a0e1c1c30b86088b5315243f685a88fc31ba429b88b30671155e34085568adf15bc2b68a388f272c3c591459d91de15cc2ce827c8ed727dc1e183ac8c071bec301469d82962e9c479463f8c7a1a7431f413b91fa116409d464b8c961472193cb6316f10c8647b832706422b143b5445590da11523acc1e10a1913be1ec84ee826304b4098431f80a60b8c15c83d908b21d6418f4131825e04c2289cb0711e22bcc289478f8cf61c9a1b8c57d167e0dc2265c85d09951dae17182d708c11d9e4f98ae48d6f126c521416d82da23fa347c34306b60d7c47c88ff11b6284a339c8f906860eec3d84035806a06c40bb41e591f61ff40f287668bdf236c47f410991b60422196c6e90cdd0abe16d88f4808f23dc1968459008e0aba2dec023003e044c4488bba816b06c45dd406f91f2260c040806f0169168e577885d1169161647785b10fce168a183c2a7060d15a643188fe8aaf06cc52d451392b60f8a277c8f705aa1e3a268c60f083d132647c84b306e5115653f88f084ef0f645cc88f6847f00d4523423b950e299423989d083f723e403f876a820309a42aa8101060106661e180c282df23bc3f6819882db126c289415f91de141c2de408591ea0d7c22a85ef010a1dfc3c084f70ff22174428815f16422b2c17082db11ee21b4478894513e1057e22a877f0f021fe4042891b09ee217442888f502be0b544b388f710da23c412e89f882bf1dfc22a87810ff2021448d835f11da23d45df88ef0bc214dc44288a90dde257c27b885d02da0eb42eb899107920eec25d858503f613cc0af8725121e23ca0b6c77f08aa1e043fc8085123623b444285e112be235c27b885d10a217ec454816d0f261f8440f823f125a23ca0b6c77f08aa1e043fc808512360d7c47688f5177e23bc44285e112be14dc46b84f710ba21442fd88a911ba155c277893303f6156c392881f047e09da0afc81f0b9208ec26840858efe1e0422a84f710ba1fe41af82e3010a221456985f902da057c47b88f507b215a2042c2e306be231447987ff06be23b429b86ef11ea2efc47785e112be235c469885d0ff222a435b86b50d7220842f088ed12be1ad435b835f0a6e1bbc47a8bbf11de0b8c3bf878109ee21743fc88a9075a0eac2648991079219cc1dd83e7010a1614347816f05021c9440f823b0b7520862e882810e4a207c410892d136e22e2462cb2111e922e63f085568fff0b8c3bf878108aa13dc42e87f906be17842fc88f707b20ecc33988f30ffe23b44af86911626162a3ffc35f07b20ecc1e188f48ce70f243bf878109ee1fe42f08349126613240af88f5078623722f7c45511b61fe436788f707b22d14171835f075515a61d983c307922372260c945154111561af88f505be0eb447a89d911da178445c88ef0ad2257c29b86ef0f0222a41e483bb098213bc27987ff11e6243c39285bb047611520c5c3d9031515a64ec88ed05be1dfc1af878115a619cc145856909de237455a83b507b217bc47b48b986be2efc47a48af83aa2772455c67b14c1218e3fc886291470f7452c489385121bec128486f898e28aa434c3470b49151647f877f0a89218e454877c90bf218c434892c86330c6447f46e190de217c47c88fb11e61b84509835b1125053e16f814e9127224c57d88ee816f0b7c05b48938ad623b445088f490df21bc1b4889311da23d4450c2df1641224e437856b15f623ba437c85f11f2052c47f877f10de15ac50788ef052a0a0c1c9825d04b2074c400486f91da276447a485f96a623d2077c43d01de208a0c3c18704f1215647b83e505722b4227cc8fb0bc2217411a42af855e09fa275ca5309d50b1e27c82c6909f1f1c4ff473791f20d0c39b45fd91fe1fe42fe4833917e20ca29fc7470a7d0b6647f82d908fd20ce3bd87f9175d20c6029898084f3097413c419591fe) (ReplayFast.packedGroup 6 0x49c47d404b969a1f3426e87d317021a6c0258b8101fe059c05287bd01ea0ad2052c8f3103e029406d416791b623fa07fca81056a1ef440f80ff11fe276406d404b91e6059c47f804b0a5219ec3758a83056a1ef4151881f0c061b8409388fa822f1d2408b4167809605dc0b3804b11e62d545b18b7903aa2db40c3860f150615ac37e841f0cee19e43438055022e298c0c0800104be00bc1558add140d061e15a87bd092a207a0b3c8ef1502059c2b582b505c60a8c08b88c70e0223cc53187fb11f5060622a88f082ef012c16f89c902cf1bac4778a810ad61e7c15a82a311e62d5415d84d516c61a245b68b7881ff236c5c0404987861332017c02f02a60b84024404b94da0fcc3de870d103e098414d8a6d07e61ef402588f316aa2d8c5bc8b6b12ee24bc0f780ff05821254540414d856a1ef2056c9d901b602b209cc2b507e62a0c40c8a6c81b70f0c06d82b5054621b4266835b11f60b8c46587b481b70f0c5418a81050628440a98151095a12bc1d889f701b60992056c8f1103e1ef415a83f314da02b407a88fe824f236c3fc86ce822f140c26c40f5950a2a02056c8db0dce1994301860f141a15b425d86c2815723cc5aa86bb064d029608b88f1160a2c3c1828b5516c501d647b82d50786133202dcb4f16c61afa025c8ef150603d4160403996aa23cc00587cf0f9a1aec5a08b4c806b00d44778a8511e900d60a6888b111a221c3c0877f06be016c10f82c9006a28042b980550c62140c02582890dc6092c01c82890c6215cc16486c3030e04e4476403991e20a0c01c8289030e04e447640398bf20a7456280390af223d4586840680732bbc13688fd093623b401c8177131a06c40c088fb02ce23d4055827e8097087c01a8a010a060a2c02d877f0f0215cc164888b111a221c1af80750e02091c43686c3029609b402581d51575012e5588127043a09640f481eb100223cc05283bd0756012c476407591e200d402d877f0f0215cc164888703aa01d447940ab878602b405582fc830f140c2bc88f505be2a143cf84068273276447a4075827a22ac1368258806b016c3bf8781043e22344438249030e11dc0f2818711fa0d7c47d805b0efe1e04164888b110e087c1fb88f50fbe092444682890dc61af436283e7006a141c43681fd118e03cc2f885e30b9e23b41e4855b0aea1c9411685c8806b1dec47e818711f6016c3bf87810592222c443821f07ee17e447a835f111a092414486bd183e092c371826d029a2bcc50b82cd00160a543ef8a81056a2ae45a787cd18162bbc6848cdb08ee11bc67588f1160e0fa45a5846311e62d5459583f5178e2d7c3e98871020a30b401a895b0fbe2bcc64d8c730aaa288c4ff8c430fee202440a807510320704476407593fe1b145a0813913ee12045cc800504fe019403a41398d8a0f9c5408c9b18e62c845b788ed14d631744f583e302622ce46098bb918fe30a4378813883cb0794123886d04da096409e836111e50796478813d04f10706240876a82732f5409c418780b61dfc3c082c9043e222c443818715de184c2fc4187843e061c478886d06c223ca0c3c13d030d04e65148138830f016c3bf87810592222c44388fd11ea0cdc1508249029a220c44689a706be0704562829d05c6061c37e88f2830f1b8c1368027099a0bec0c38176838323cc37e88ab04da23ec47e849b03aa12144798bc707b60f4c47e849b08e2096413981c1024e1064209810f0706155c0f2829513ee083c39f41e5899a2c841e088ed07de09dc39281e483832c2c53886af022a07042ab43378282114443142a186be1b1447a424980b615ac476829506be23d4240876a843f0d7c47b83d90ca20eaa0e0c4870492087a02dc05b027a047202dc04511e2016c44588870f021dfc0e088f1054221b41b088f285430b8c28a88f68383294447b83370a2904e6639883d150e28c46788829133604e43df8a6519f233ec4ae830d13b62f6a08ec25d0985016e3bf88871116016c08e878100aa2944478813d04ba0754127411d91ee194428a88f680b728040a6888b110e1e043bf835f11fa070402d814b05122c9a02dc59b00b60f641d5405b8296016c2cd8b510a0623cc2eb898b0239016e476805b11e907062cc88f6823b175c28183f7029623ec47a843d10c6208c02a89b3158a23c455887f10fd213b4162811d15da1f241dc83c1113e216442d86590382242c15084448b370b7c47a41db84c20a6a0a6c88b110e1e043bf88f30cda23b40ed88f5029a1d6454288ee829b09740ea8045049e05342cd41db86be076c47b466d9116221c3c0877f06be076c47b88f5114213dc2cdc5f910ba23ea24bc49717b911d6336847483b70f6436288f48027004c0ed4491967e1eb4248827a88eb0c2c2cd40ed88ea0eb2070c6a704d2044c13f80ed01c123960418a1c8b330d6c4bf45978b32165c3af48a385c6228c47a48df91f20d0c3d848dd8b760f241da48cd98e627a23edcb1916361f6c417865d0747256c478439f873e0e8c5ea443583ae26ec479438d85da0bbc21a838d128a0974127438d91b6065447e40e9894e126c399409191de02441c680e8918b23fc1ad847e8703004c00684990701164637485370b211eae5ea8ad5165e1eaa248caeb092122e647f87870645227e12e856285a709ec01882d2890323b403b84808ecb))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3e68b5516be18140c888f3020a146440488fb19b61aec27e8c1f1a1208ec048834111ee0ac401d88f9073a31cc62f876d160e236c33885f309a20b3c151895b15e629ac3348bc91656002c3e68b5516be18140c888f3020a146440488fb19b61aec1a18ceb0ad6261c27e8c1f15c2055c68482ab0732036c4d8832f04b20cc41e2828504e6304c3018c2918fe324c208881b19362a1c5188cf11a021a5c14f8313177a18d467e8cef19be29944f48bd515fe0ea419e423b9a662a3c3d08c9b065e0f1411d403b8dd219c42f988db0ad62b84310853705e223d4171803b11e50bc641f84b10b26147c02a88f3007623d2158c8f702c20ac447c83bf09990ac647a8c0b01220d0433885f311b623dc4c3816111e61db42688ae10ad6055c47d8c9b160e0b3c15180ab16aa336c03a88f9077e0d0c1ce8c5f19d613f460f895b15e631cc2db8a81136210741988bc916be18140828b110a32202440a881b05e60ac46498c7f081e30d435485bd01060bc449a42f391f20efc1a188f90b920bcc2ba416182c20d0404888f505c600ec4794161899a0f0c47a403b8dd219c446d85f302c22b843108a01115a15ac297803b14ea0b241ad86c511f61f843908276868319e447d42b19a1234cc2a78c9b146504ee47b845900b50246477809106be2efc47a409191fa23bc029867111b60f74479813d11f61a3c45487f9151e254409d809105620d0444888f90bc6231c14181a8856323f4454895107ba007401182b10c6e105c2b688f4868323f433888ad12a20d042f988ef11b61ba41ee88f314261a3c04888910d7a014c30c828303511af63718b8d11e91ade5b686b716d51abe0118021090d04b6096812f092904de09a813709291aa600c801b090d0d0647d86788477205462f8c7319d6304c3018c2918fe324c11d8a87119a28c45ea8915186a0d0461b46899816180a33cc67911e61a3c56588f48cf31aa447b85030cf223fc031868911f2153447a468991da280414a88f507861a2426646a98cf21aa4477467791fe19c433b46a980c61e8447a44af944a07121b1c4af14c904ee47b88fd06c604ea345c8db10411a1e5438d35173519e647688f506b600dc1e18687112e19e2344c8ed006e0f0c44b89f68d0f076447e467993ee2c82285c74f0ea611820b5c50b11dd05860b581610dc506ee46d87f9037512ee1ed89088283050425d410d93fa225204ac0950219001e003871687e72c3c1f9467791b615a2336c13f0f11193e16a85148a67243c29946138b4609fa302c8f30d7603c21b3c017002a27dc1b345338a660a02301cc130bd90b9e35187aa827723dc47e885502760b9a2f9c8f511f623cc37e868f177e23ba2f6c3050779173e16f83bb111d0f9647b82b907ca1a2a2e4c8f9116a1ec42de848d045916ae1258b17181623d4514884f0819072e24e81cb050111be58288f1079a1a84237459b879a166a2cfc58b006a226a2cdcb0511e22a044768a6b13d61a8426c45999682104a2c4c39f11e915d604187628adb0b0c09f88948aaf18844264555838a2f222a2c5210e2e0a02285c6fd1379076e0ed88ec81ef092c5e180f708f1142646088fe89b32f2458d8b1911de2a043cd846e89ab050421e88b4898733e44158cfa897710f443144af98e6266a256c8ff098e0c8a24ac58911ea1c1447b4487960623d2242c8ff0f0a27d223dc45b08e20dc223bc247103e2bca1e6cb0507990ef620783bd08e32cbc614446f9792271c12444638e3223ca22ac2e70655091e1238b23164a253c3344447841a085405c444591de02e4061856b0b6603fa201c47b11f6100c2f94435962e07145e14413963e0b341ea43f591de2a044f586a087e7256c59143ef87b20b5452c43e992b62f0a1b1c49b05720d8a1f1c71712f50336066890e87ab2d545e143cd829a2c3c592881f15e610721d1c24917922bcc32783a280931f2c024404b84da0a743e680ab00950f264c088f48583053416043bd988a2ce21c1cc4516750dc662287f686cb310c59d433792921f5a182c949185d0bf643887d685f72ddc1fa42cd96ee142a15ac3d516990a8e1ea8b4e80170f5400542a1859a2d3214ec2cd169d09b6166800a84c71424395424b8a121e8a124c5091695091e1f986da84870fcc3de422d8fba23e20cec77f0339087e28a88fe843b0b84418411f823e20920fec4470b5507be33e824283d3167c47741e583aa10d20e0c75d11e1062e30288fe830f1dbc47f4177914e0dc20b3c1290a8904e61ee818a80c7018c47f40ff96d223ba07ac35d146d03ae3c0876481b70f3413140ad963203ac58d40a58b66030a017c02f092a1aa41b2892a80eb302c01c406391b61e9202dc8f705aa0772024c7cd0091012e0df831c8093204c18e403991e601245798a17059a01d401c84dd0fa62e040258049007213743e98b8100c62bcc50b82cd00b6236c5798a17059a186409c8ab9169e02aa02dc2cf16aa016a031c04900721f4c47f806315720ad45428a8080c72bcc50b82cd169e02aa025cb41169a1a6c1678ab9056a0fcc5418a8114da018c2b5804b15e6285c2f68b05161e0c145b18b54809723fc33d871c807301245798a17059a00e2024c04b059a1ef415a8a8107aa2c1424a89670091012e03a800b009623cc5a08075007213743e98b8116aa016c4ec80ad11fe) (q (ReplayFast.packedGroup 6 0x2f5440a881b18ce0a7c46183388897259c4f84419982607fc108832e880b0aa447d85e11152101219ec8090679046e47e811b084e106219cc313150e0ce2223c26306250dce1f386c6857b0af41b9430d904e0c3221dc72d1a021a5c4058a67102a337c16e8cef08d10c963548299070507be192828082db05b40f784179a121a5a119c8fb0ff61f0a0f7c23303dd09262a98c1303fe30a440a8bd51036084412443fd94d206aa1cfca6908f50cf640a833c87331bfc433438592b61e4a0f7c1ef081101e64ad8078870720242e588150d0d0c1e413830686731cb419c437f98ce0d02124c249150e102452481ee867b172c19e436584c610221a9cc0b05f90d061588c7b102a0aac19ec81b150e0a7c39683130673340417c43338b960cbe40a8a870657206c3968307853e340420482f98d2e098a179cc8f08a50bc641c8cfe85bb119440e42c388ca33ca160ca3110390ac663f8810855731fc64a426d84da1f32005c00b0f990a7e69987b684d734cc3dd42639a661ee2124cd350f6d08ce69a87ba83df34d43dc41bb8afa229c248416b801a27f2037c06500da01ba095c12b03dd059e2cd88ee815f02bc1314123887609aa084c12302cd02be1238248805f00bc47d40958dfa15ac14f407985822c8a017c8f5078600bc16a8108805f23cc47a8037078601e4009867711ee025437e85490ad600bc13080af01061112084c3d9075d025600988f5078619dc2c388ee80f323d44798261078600dc14d844703ee004c03c81bb11fa19dc1ad82d880f301e40098677120e23e203cc8f511ee004c155867711f20d3c1df88f30cca0ec448f83e705c20ac403c80130cee23e41df834f07ba0ec203cc8ef0dfa152403c8109117e002411987870f0a1ab433c82c90d721acc0b5868b15921704501407991ea004c33b88f9069e247c47e83bf0762126c1c2892b012a01e44fb42b191ea23e41a788fd002615f4454849b06fe120c1b9807b112905ae4778549089502be47c88b311de1bf400985490fda05bc0b580ff0cf215dc2bd857f0fc2164425480ae8557276447a42338fda15ac1f586710dd223cc25e88bf0a921bf43378541053e1e1440187310e8e0a043e082330e3d002637f8008853f13f42d685a880a323d41dd83068027004c02889d911e909de34a8aae80a3004c13b88fd07ee23fc15588db11da23e400988fd04ee0a7c1fb88ff0ce20ff43bf805111e50aae0098b5311e90a7e477801304ee23f41fd866d11e909de00988fd08a223d421e80b684b30bb4458423b80d623e20d1c1a30475089e27982dc815f1c942dd40138026089c05742398cc2198c257421198e60842113c8ff0c9e23d2109cbd515f1084641e81ab18fd07fe6398811101231fc1ce8c5d0c0506ae1b284710705039e2c6858101cd06a654b85c5152906962988118830f1864436846082c30f0c4524103952e2a5428885c50531039e23e8656815f004c47f88fd0936139405740db87ba0ec2057c013015e23cc47b88f911f623d4459885d0bc223fc1ad860f11fa036c3f087d9119617e411a86d504ee1b1206dc8ff06b6126c47683c3006e24ac22388c4815f23d400988ff06b623f424d868103aa23145c482130d8a15c45dd4043808606a2035c35b06be21ca028c6e9015e19ba01dc3d90955004e01d801307de23d201dc03b11f222b4479801301b60f6447e82b908b219c446d81570b3e2b944dc806b027a014447c88ad0dd219c446d819d0b4a193c47a405191de014414181030572116408d812107b223bc07380510586018422a410383561cec08188908277186417c40db91da23cc00988fb0d1e0c5447a405386a621a2009c0130ff223ea01dc7f911f5004e47a80130276236c338805311e61bf457086230c4215ac06d803b02c223ec45480630bfa061c1f386f50b3a101c1138209044616c43a584d30e6a07fc11c8276830f036c47c8013077623ec364806282c323e41dd83dd11f61b24031401391e623f402980db027623e446d86710dfa2b8454283430c4618841dd803b0d8a0f9c26b859d013a0eb400082e103b2004c13d413b91de2a1447d87a100c5036e02986e911fa23dc479867111b6036c37e8ae10ad60674075866f11ea19c446d88ad02ae2b945df88fb0c4201543f0813b0e4202fc13b816081b7036c47a41619272148a06dc8ef07ba236c47988ad02ae1b12029c05311ea153447c405391ee014c09388fa80a723cc06d88f700a623ea0abc35b06be1c62057c7810a5d014e47a88db0ce222b43fc88fd15ca23b4130813d00760f0c01b829b0176186c0438053015e17e41088a20815f1a3c3fc8261027a22b437e86210c461b7c3658a01067217c429782c90e421c8c2df81570b42101c448809d07ce02ba0abcb4312c904ee3108aa281b723d447788f300a623ea048cc1518520e7a029c3dd0d1e1b1201dc8f311ea0d0447e809100a6036c09d803b01b60d0447e82b908b2014c04883d905aa0cac199813b0eda236c33885f315c2055c0d28161171623e447d834309661fe44dc8186807700ec1f788f881b7036c47a423b86860f743b440db81220d0447b82b1007623e41dd84cd11ea036c3fc88fa81b7097460582e105b625ac048834111ee0ac401d88f9073a31cc62f876d160e236c33885f309a20b3c151895b15e629ac3348bc91656) (ReplayFast.packedGroup 6 0x187c675815b1816013206ecd0911e22ccc60580e714520372026ca8718e628a43df821b1086013418383a502b9056e0ea8b72826f0a1c19540f984ba23c45df835906ba294c38a889300622e5c31e40f791e221b430381c0805723d447b8045005623bc47888f30e0e0d3447680eb10da0d8402a82ab15e6307c535824316820a8423b869b170206fc5a48a8113d62c1435081c90aa6110c639825d01b2141c64d88fb0ff23424453804906a6035c62e851901ee187c30e8835058a28043918721161228ec52d8b550866071c60a809118ce084463d85e718ba2d0453581e314ce302c2d5804c81ef23c447688f311ee00ac2218c7314d6090c5a082a108ee2e04024869b037e0d4c06b8c5d0a322d2454088ef13d62c1435081c90d120114383834d01d621b41b0805505562bcc06c8c9b11a6235c6848c1f1666302c0738c130b9630a45aa8433038e14446338c7b14ce01342068137145100ae47a8b4114d611dc5a480d9008a23b447888f7069a097447988d311ae342447d88a704860a845c080490d3606fc1a980d718ba1464582802b11e21fe443688a70c02181c3da805505c60a343c0852d04ba23c41ee88b1107e0b445298ab3093a224c10e863d0c1a19241f1402b95e619a40e4868900561dec0f2824f029205142f5402b993631cc5428bbf05620d641ae8a5315660b840158299105e33ac2e58cdb065d0376533804d950e31cc58a80dc808b03641a688f711da011447988f109fe052c12e886d108a20dc42388f503820134423814b04ba23c4127889303a218f42f5865d0a810136477870701d60d84599865d0326296c0ad811513cd011606c884711ea23b447b834d11f60364479838d193620dc46988d711e22c1453580d701f22bcc334824316820a8423b8b8100921a6c0df835318ba146460f8b49008a10f412e87f911e221b40a588a70726093c44981d10f1220fc14583c90062244c10e804d0ac604540f3863d0bd219643888a9905021c5c513404591de2a042218707166631cc0e48ceb01ce1a2440585cb150e11cc5aa80f7038e02446338c7b14ce210c4138b81008a336c66f8cef18ba340c135840904c61a941788cfd08d614bc0e687be838f148c0e340f991da23cc42388f10c0223dc46b88d3108a03e447888f710da180447a82df02960974453869d008a0e4c127818b1276224c27a81d1094e0db43c483dd107e0a2c1e4821d144e034431f860d0a96192427080bf0e2e17dc11e84de81f323bc283870701d6246430680f8839b20bc3548c0b145103e64788507114e21b43fc88d711a6211408b81cd140209f439187210a89037667082c303fe11cc18640d991f60d3447b88f111e603643fc80dd106619fc33e8a05174d037647688f111ee0d3406c88fb10da1fe447982cb11f623c406c88f719360d3445387f911e623b46398b0514d621b406e8af30cd223d4684824316820a8423b8b8100921a6c0df835301ae317428c8c1f16922a1438c856d0efe1e0454182c50bf21b0c675844f19b6203467d80f903920244344837e859723bc2b680eb06c2281408e40d991e60d3447d88a701b21a74022844a81b323ec3fc88ed069a23ec47988fd0aea03ac06c88a702ae23b40a582cb008a2e9c0e981d10212200426883aa81b3052c12e88a707ba1a74022824f09ea074c0e880d910020e4c2d38449094e0a2c5054575869a23ec479814b04ba23bc022824f03a607444008393142515c63fc80dc83bf0f9c0ef42ab91e221b43038b330c52138a081ca8311de29ac47685cb055631ec6338091020611d21c0ccdf058612ac14f840913ca098a06bc38101ae23d2206cc0b183e23dc582840d11e115b63fc88f110da0d840758a1300aa1dfc528438191ee23c447688f511e60eec266896705b60e022aac4cf1375071e58281c711e10d3647e834d11f223fc24d84e48a8300c444f434d869a23ec47c88f711e2150446d818711ea0b8c1dd84cc81ef29ac47680f71785069e68081a68a7703c44fd853a8a9f0d0c2e7453b81e20bec29d84791785150647c88f506860d5a07bc93f049603dc09a86328a6322f438544339786271c12541c78866071c58b41fd96822c1447883c5038e07f2297cb410fb60cc45e185238ef22c5a206c40d127e16aa28fc01b003e0572288c09117aa2c5c0968137826e28ea1a6c8f5069a144447c83bb0999144616d896711e223b447c88f711e60e063ff86390e1e0d4604e85c2869b035c47c40dd90ba181c42940d781ba259c16d824d0ffe1c3c1a880d70d8903761dd83af07020eb41a687ff128a294c0e8816b01ba13d2268c8ef11e223dc43689410b8512c6605840c895f23c447b8b3711dd12ae6758826865723f467580e506550c36675830c89230d0c06d445584d633f422a42cb84ba0b2a0e4cb5516be23cc58081c9082511de121847688fb317c47c835308f9112e47f88bf0895120e6338a8718f61cb45338d0119be33bc0d3447d8d12146419e444b8ef6169a17cccef0626340c17c42838a8603fa0d3c2c10eed00be01784cd078623d2021c1b10085068e09e8283034e068a021c28300850cf6639839d067900be01788f486ef0aa42dc402f805e112a03fc8f900fe0e6c1bb44718aa60e7a234c689081e13ec357855488cb13dc2fc44558d4a098c20444538c22182c50043399016))) (q (ReplayFast.packedGroup 6 0x6fc18e83530a32202460f8c9b09f61a2419c834d15f202441a0840504ba27e40fc81f706dd069e5a988f480a7014c47f866b11e5014e47f80530ff223ea029c05311fe069c45688f508c60d7c5df41e991fe1fe40428508837323e41ce8c7318be0bf428c8809183e33ac47e8c130c0611f4614833919f233ec4ae82f9084e27fc10941a791ea23e402983bb092223e2029ca6b048623c45838385053a09b45c08c0b09ba2a040b888ed11de27ac1d18b2b037e0bf40298c5d0a3223fc47c8c7319d623f447a88fb19b61fe4284806b010a326c579834112b61b0460981ff060a1a8c40a87ab0422319c5438c7b034e0b541ec83aa834f307c0dc8ceb0e5a04f464d88fd05be0eac1e983db099a096c1e080e5034e33bc66f836314ce09d451441b99a12064c2ef837e80a723fc02987f911f5014e1ce88ff11ea080445685a500a6326c1f7879711ee307c1ab8d0918162e04535824311e22c1c1c2829d150205c447688ef13d60e8c59581bf162223fc456826d09ba0bf46398ceb11fa23d447d8cdb03722bcc1a0895b0d82304c1cf809110120e0c1088cf919f6257417c842713fe07a2100c20118162e04535824311e22c1c1c2829d150205c447688ef13d60e8c59581bf18be2bcc4ad86c10c060ce41ce8c7304da137417e851910120d0460986a30b12319c15f847318f60d0c67588fd11fe23d447d8cdb11521cb457284ab044e0d0c1ab88f4844f3424161829f05e60c4c3df82630e121a5c6808cf919f625742138a2d13fe28a460f82b908b20b541ec865b0611080647788ff11da1bbc47d88a910ba14242f084f903720d54104872905261e2c1a5852b0ace1a1410088f30ab6089c2994383970229ac12188f1160e0e1414e895b15e619a45e48b2b037e23d447688ef15020d044f586c11936154c60a809103250dfe5c08a6b048623c45838385053a2bcc3348bc9165606fc63988f515020d043608c150122154c1088c6717620be21b6c7eb073106965aa88f314d623b426187db03490d36543847319b60e021a4c8ef0e0e14f427483aa868323c44ad8b0715e62e043d442dd99de0b7422a419398e6064a19fca6b048e23b448884d8867331cc1ce85ca838f071c53588ed11de2a044f5824a866b2c1c16588f08667256c2cc43258bd20d22027c04f15210c3647f830d0e350be6543847319b60b0e66f82c309560a7c67582f8861b26b42d343078b5a0cd432542ff87b224720eec1dd11dd0bee207833885e31ff42ab4043827a010a15fcc73073a0afa175c2c91031092647786fd0ad621bc3cc87ee83fb0f143bc81fc825b09240968c5d11f231cc12486030649059e47688ef13d62a045358b4900f2059a165c17107d10aae6398c1303fe180c614832f17aa172c1d28486853323b42b586eb0ba109d619f828e84df1d2452840f7982a024407b424d827a0472099c56b026507762d684f082671bf409940478032006c023417d84ba04f40be404f91ee116402782eb03b908f609e82d5009e260211cc3bb1769086e58089fb1682104c5808779047107a6514836283c70b345d5412f98422c4447b82cd025e2eac20c41df96822c7c06e41cd854209b20d4c6cd0c85064e0d5833d10760d020b8ca6b07ea23b20adc9190d9a191a09bc61f109503e61ce80f911f104c65a083a5074203e421a412f88b611ec38289e082070a6419940f98d6e24bc51140f787fa0112015c02b11fe0d6c47888f710da23cc07b81d511da03e454288f481f323bc283870706c223f4244827514a6187c146805511ea077c36240f791ea00ac47888ed01ee23dc479844316b623fa07bc0f70056065447e40f7805623fc47d88f711e221b430c835b19363424639834d183e2d0453584771692090c150869b04da23b45c68c0b0fa623f424d87df19b623bc54089eb0e022b64479813319d612543f98b5516be0e2417d8b1108b603e447b88ef11e221b41b0817101ee150c05f8055120103e60f183310706103c2728c5c81ef23c42ae817107ce24e206fcc1f11ee06fc5888689081e2c0435b89fe81bb0f5417d40d998e6319c63d8a6704360e941d087bf038a12c2026c8ef19f60a44198826f02610116639821105620cba015c02b11b623c430c88f710da0d3447688f30cf623ec45387f90b3e22dc45e804511de141c2b5844d01d60d8415d869f00aa1b940f48a0310ad01163478bbf11e900ae1a68c1f11ee2d0453584771692090c150869b160a23c44768b81009206fc1a980d718ba146406c80451a12235c4698c9b11e600ac001812d0352255407b8af30cd223d4209804d01ae3174535824316820a8423b869b170206fc4788b49160a23dc02288f3005603dc579866901b223b41a681c90d1225545aa8bc304ba326c46988d71a1223ec453804906a6146460f80dd0c3e185430e824f15ae13d44a38a0103a207944b3828718e60f5c47e8ceb099a17ac15883c119b6260407280df02060cba06ecc1f0aa623c447b80f704ba13fc097886d1a12229c5c08c0b182630a428880dd05c61d1c3a4839301f207942aa824d05120c3c17f40f987ae304c64d81ff04222a145df80f911622a1c1ae844114a613d42398cdb128e04da06ec8f701ee23c427f886d09c62bbc07c404d8aa61a244778a8108861c1c23a8c73182a02441588c67042231ec543847301ba) (q (ReplayFast.packedGroup 6 0x1a647c83ef11e9013602688f901ae0fbc47a404f91da23bc4f58a8111ea29ac5aa84fb18260244614811917aa1f1c341404d91f223d409e804d05b60b84559404d868623d41dd83ac8007013c00188f511f623cc3478bbe808723c41f2854f024e16f4021827e8007013c47f88db19b6013c47d800311de0134476806911e50136479804f11fa23c400988fb11fe000c45388f50ff21d9c54088ed11de27ac535851304862c1c1c2829d16821a6c1368b4902e2256c0ef8191066e16f45798ceb0cf603ac34787190212162c164804d11e2013c00988fb11fa23d464d868f150223b447789eb14d6144c1218b07070a0a745a0869b04da2d240b8895b03be064419b85bd15e615ac6398ceb05be13541d581f9170e2d4c1f388f7183e03e462e81dd10122d54344882f1772205437885cb0122120a026c04d11da23bc0ce86ed0dca22dc45e856b11ea0fbc3c8879511ee1a2c42c84d3136e1fa43ab850b12e1013662e8519016a342447688ef11fe1fe44538719033a1bb4372867b0b1622dc45e80eb02120b2464d86fd0ad627ac5408a6b0266149c345804d181621642698c13136e1b4c3f4830504ee0bec5b684a30d4502d647b82b90cb613ba034c8ff0cf61434075810903c1000e02788ff11b6336c47988f9073a31cc62f8a8111e2013c00988ed11de27ac53580d90a26090c5838385053a2d0434d826d169205c44ad81df03220cdc28c880911ea23f403486890672104460f88f70776237c08a8d0915e623ec6758133016a024409080030662326c19e4121848a1bc45aa40b591f2317c6398c67057e0b0c64d8af8807f04f405a811104f600fc0b5411591e202dc47e408d87f6023205bc8f5087a135422885bd11f2048c16f83bb068602dc33983b7137e09fc11683db075206cc44f8bbb006207cc5b88a9081b323fc02788ef11da14a4479408d824207440a3404f91e2013c0a888f4810331cc1088c6703260be463d895d17b101a647c83bb11be09742de82b908b20b541ec823d06120e6c040838f068a0234034827b128a2752027c04f11e204f412e824e80a7288c36b8212809f29ac4788b8100a6090c583838516822d24540817111da23bc4f58333009e256c5aa833511e62bcc1858c15053a1a6c0df8049066e0c1423d88fb18e633ac47a896719b6045460f809103560844158841119362a1c39684ab0256036447a89670776133206ccc5d18ce31ec0fb80d91a1104ae47a88f90776133208ac1d1044d013e5838171170229ac12188f1070a0a740298b410d3606fc0248b4911ea2d545af821b066e013c28c8c5d153e03e660f847081b323c40aa8c9b00a623d44b38b5511da23bc4f58a8116822e045838c7319d623f453584f5099a2d4c139828507720f0462e80e518ce340463d826b0812098c3528cfd19de337c53380f901b103be63982b1065e01142e58589074a0e8407c81c507bd013e47a88f100a623ec66d8b0702e229ac121838516822d245c08b5516be086c19a88f311de0a7434d81bf18e633ac4b3813111fa23d442e896711fe04f466d88f303a607444a98b8118e633ac476843d01de013c1fc8a91022e13d4169825b02d600c44d28285183e06142a9817f022a07cc0f6811303e210e45b58b87162e202460a80910422104411c88a701d608cc4f38c9b099a13dc605812b150e0ee44ff872d01ca28a4680836304e904c66848c9b052604c447a896711e2074411e82fe8263307c2a9813119f233ec4ae89db145a20b451186d710122c5c04881f718f6319c62e83bb06860eb2098cc1f0aa6326c47a896719b62d546398ceb01ee04c4404832f0b961a2462e83bb06860eb2149c8f512ce23e41dd8343075909d666f82dc847323e41a184c880a7014c47d41a796220aac20c405380a623ca09fc13f0bd5014e02988ff11e2069c12e89f883ef03dc4ae823883eb1b1447a41a799b623c409e8989170229ac12188f1160e0e1414e826d11fa014c0fb81a702a62bcc334895b17922cac0df831d0d76317464d8c7311ea23b41a085ff16020cdc60a8519060a0ef4158881503ea23c40d788f483eb307c048821118ce2a1c63d8c9b0b7a09740fa81d312ce02d45c38a670702342421e882312262a4211ccc150122084407b834d19f233ec53389db1445089e47a88f1047a0b5417f421387be08062e58bd5062e0d320fcc23d07b20b5421e89cb07560d7454841af847a0f6416a81d106d60eaa0a9c8ff0cd623b44d788a90dde178404283a70e661a4425a81f911da1bbc33585e1074e22a401e885d135e23d40e88153035e23ba0fcc25d13f105464c4815102a717ac0a98988835f23b44cc85c70bae17420d3c8f300a623fc47a8a9f170229ac12188f1160e0e1414e826d07761244540817111da23bc4f583a3165606fc18e8353135e069c6848c1f03ee06bc47a83bb092223bc47688ff01d619ac54f88f711521bbc2f08085022e0e9c39986b50d2a1a3434884b500aa09f439085330ab613f426283e70c7106be579834112b61b0460a855308f6305447a8a9f183e02441088c7303560ac464d8a8708e604f412e824f04ba0eec0fc81f512ce29ec5dd823919b606bc1e983db065507de02988ff11f2069c684839d18e6317c47a8a9f170229ac12188f1160e0e1414e826d07761244540817111da23bc4f583a31656) (ReplayFast.packedGroup 6 0x1fcc28c8af3015e31cc125853b1622103c15881fd19b600f2023c8ef000623fc01280070ff223d446d8619009a27b43a488a70e8e12943c088f300631c1c3fc886d0a0e00c4361867d0bd20d8408f8645036a2eea022c07908ed00f66058bab1826020428f8192800f23cc01e88f5000e00ac02382db05c20112023cb8114d6090c01e8b4105422a0447688ef13d6001c01580790d3606fc5a4800311fe009402680eb11ee00c45798911039201241a980f911ea011c62e83bb0999011e66d8c1f005623fc0018025009a23b407588f7006223d42de8c9b1a1233ac3448c0b010900c64368062800f00f45a08167011223d41f78c5d07b20b5447e82b90e0a2d545c0800314d623b466d804f19b6317453582430542059c59581cd037e06442ac851916be308447a82d50e0a01340128c9b11de23b447f80030e0e27ac5408d0918e633ac47e8607000e302c588840f0562014c1ec88f505aa23f415c80251a1201340018c7319d623b43c68047063e00c2029c38902b60b3409781e3182633e467d821118ce276c034834c809f2bcc48881c900a604f4027818d0f1a0d6417b83b480d331ec5ec403180d200c2003c85d0c02181c1ec82b901d61c1c3fc88a70f6a239c2fd8ac510ca21ac3668a0104fa279c19487230c4e18ac31783070a42001c25f40898006013447788ed11fe23d416a8a6b007a2d040b38b810a0e0fbc62e83d90e0a2d5466d808915e624440e48053009e0d641d540638c0e180402a85f480a729ac12182a102ce2cac0df81cd03220cdc28c804d004a326c47688ef13d62a046848c7319d623f458281c7182a0c142f680ef056233e467d87db12ba276c212882d00a5013e11e8045827a2aca01ec02511fe1fe4001803d11ee21b456688ef009a23b407580550f6a2e04535824315e6091c14e833f165606fc136819106a613ec07c8c1f0aa619ac03188d711a6326c5408d0919d623d466d80b71816304c0ff804512ce09744fc4045960a013c10881ab008a0d3467c8cfb052225741b189db034a128205bccdb170229ac121802511fe1fe4001803d11ee21b456688ef009a23b407580550f6a2bcc123829d067e2cac0df826d03220d4c27d80f9183e154c64d8d0919d623d460580b711ea0eec1a183ac816f317405b801b003e16f40ae8b05009e106205bcc1f11ee1a24042cc730562304c0d38c2912ba27fc511820080c723fc3fc810914a100f647e804d07b223fc33587f9114e00f4074835f03e900f666d88ef11da23f4001804d004a23d416a83d9007a1c1c0318b8114d6090c5798247053a0cfc59581bf11fe302c1f78c5d09f6180c13687d305fa14640428b0518260c145668537193603ac4f58a81114e342405b8b5511fe19ac3838ceb11fa0d7c43e865b11d211e429a811905ce011205bc0d700020d641598a390bae0ed404e850107a20fb405b85a081af23fc02688ef11da000c47a82d507de03ac05a808c816f16b40e540b58292051417f408d907e035c559408584ba23d447f81af13f1018e47a82d507de23fc33588a711da181c04286ef0bc2054c49d83a70d661a4406e81a90c8100f647f866b00d60eaa018c82f0205009604680b7009a000c47e80b511e623dc47a82df11fe0e4c06c88f505be23b441f88ff072614dc45683cb093a1d8447d83dd11ea0b7c47f83930d8a201c1ae8259115a19ac49d88bd108221b45098063106e234c01283fb08562a4401888ff0ff200f44764031827e00c410e81790c7e195432f86590e2d00964768025029e23d206cc8fb0056284c46d898e807b263c01e40b5811a23f447a82df05d20d7421e80291522272a01ec66b115a1bbc2f081c1007a171c4af408d81b20134001808d11f9022630088ef0e0e03ac42e87f9114e045c02a8a0104fa279c4b787230e4217743ad87510a4202242ad84d702be146c4bd80b4811b23cc12e814b11ea10f416f88ff11f61fe447788ed01d61c1c046814b087a0b7c47f88a713960f640fc83fb0676212417f8ba71276284c14580310da2210431f88370b2a143a046c8f70056141c436808d10460fe45d3811511b615ac15d868f0a52186429881090b161bb41d588b707ce170c4b8869f0af226dc32286310cbe047c5dd411584a22acc0cd816a81b3036447d40dd8c9a23fc04285e1115a14dc0f4895f1276234c46b81cf04e21a4a06cc8fd0006013405b80d911e623bc47688ff01d623d416f876d029604540a588f5087a23dc56688ef11da03ac02a870705be21b43b6850706be1dfc5008349058a175c14582c701ba0fe45594115822a0fe441f8af70e4628e41458ab2822b052c47a843d11da0b7c21b8025107e0f2a06ec8ef115a14dc4d1843709a2079c01283b305020aa41e8822911ba08dc24f40d991de02dc026800311fa23cc47688ff01d623d416b80d907f620fc42480d705fd036616b854681af2bdc1458723147102de5a988f4816b13cc28e406989e60c1a026c8f511f201341dd8490809b23fc02688db11e629ac12188ed11fe013400188ef0ad62a2c5798247053a0cfc595826d150227ac205806911f223dc05a802b12b62d0405780dd032204f447d88f519b6035c47e88ed11fe013400188ef0ad62a2c03480b5016e00aa06bcd090c320eec64d8c0b0d16237c0dc85a3048a0f145aa8432816b23b4477867b12c1)))) (q (q (ReplayFast.packedGroup 6 0x23c409e811c807b23f44788003005223ec47b812703b204f41ad88db0ff223d43408045091a0eec0ea85bd068e0ffc13c85e304e60a14467803f000623f40ea8347000e23b446d88f5077619ec47d87f9114e167c076803d117a22dc4fb870f013a17543f186ed00c500fe46f822d116a00fc21f807b0579018e42d82ac808b00a447d88f7024e23d40018681000e2a0447688ef13d629ac58386a10486011414e83a3165623c44ad81df0a2609b403580f9027a2bcc1ad81330ad6236c6398b411a12307c6758c5d0d12326c2de8cdb007a077419886c504f20f6c1e98b5504e6018c2e58a87087631ec63380910de22ee459a843f1169018e0bd843f051d00f6001835b11ea0f9c362402980d2000c4768007007a23c447e802903aa126c1ad806308fd00a60ea83f111f623bc47b856b02de140c2a486fd0b0a00a447c88170cca025437485370fda14fc45987e106060bac47084a90bb6235439787250f8a1a142dd8369019a217c1e88abd0e9901a601e88f1000623f41ad801303aa0b64031c20d097100f6001803d11fa07541f8403d800e018c04088fb14d62a0447688ef13d623dc00188fd11f2317429f851900d200f42898b810c1e045c375885d0ad61bf421481d514be1b8c2b0827d178e1764470849b06b621ec11a406991da000c00388ef00c623e447d8c5d193629ac1218a8113d6011414e8b070d420e8c59588f1010a2e04034868906b6336c379880b102a01e2042c06311f21bcc62e8a6b0486001c54088ed11de27ac022829d160e1a841d18b2b037e1a24405800303aa23ec64d88f106b6336c40a807904ba12e2040ca6b04862a0447688ef13d6011414e8b070d420e8c59588f104da01a403540798006075437988f70a7e307c00388ef19d623f447680950ad604cc0b784290662140c13e881b178e05b424a8d010e5a2a1c4618c6717aa30a46058c1280c723c4476800711de27ac540800311fa23d4535849b06b6075427288c5171223e462e86c509160f6c1e9806314d6090c0038a8111da23bc4f58045053a2c1c35083a3165623c4136806900d5018e28c8063007a144c5c08299015a000c5a08a6b000e2a0447688ef13d6011458386a1074623c447a8b1f027a097413c8b5508ae0b2c21f83c516d62ee4101823e80c7000c1ad88f511fa126c36283e709ca23ec64d8a6b0486001c54088ed11de27ac022829d160e1a841d18b2b11e201e45c0806900c501e6001835b11ea23f424d86c507ce075427288fb193629ac1218007150223b447789eb008a0a7458386a107462cac47881bf00c6097425c406b83220d4a024c1bf00920d4a034c95b03bd018e66d8d09183e23dc00388ef000633ac47a88ed171a04cc0ee8331181604b202dc9f70ccd014e47c88b30aa1013e24d835b032a100a026c42f0ac20c9413e404b8db210bc52f4047841e082c52d4043806a1fe445388db145500a646c836c800f000c54288f4800723fc01488db000e00a447d800311fe23e43bd832311e5001e47a800711ee000c01488fb0086186447f87f90d62011c1f088f311fe295c19140078052001c021861911fe23ec3fc8003030e1a2c3a3874909b61df440788f3086212b2023c04311f6001c014800311ea23b402383ef11ed011e47787010ad6186447f87f9030e1c0c34585070fda1d1c3a48859080e136c3cc877c808723cc02388fb11fe00a433d800310661fe445f871311ea0eec47e873711be010a023c029000e000c47d804711ee23b447988ef0ad623fc3fc867b11721bf42a4848500121fbc3be8585059216bc44e8a030d15011e1f788f4800f000c01488f511f6001c3d3402991ea00a4023804b02a200aa025c003009629cc479404b808e23d447c83bb0921011e01488ff0006011c3bd804b11f600ac12e88a703ca12e2025c003008e29cc479404784ba23cc47c88f50776000c476802911ee110c4788343075a259c25c402991e623ec47a82d5005223fc45380030ef622fc49d8ba70292051417f403d968223c45358243160e0e145a48171066500a647a83ef11f1009e47f866b0e81009642e8464800f0d7c1ab400391f623f447a8007000601340128029008e0f9458288f7057223fc3fc88db0c32229c3b383dd1a1233ac53588ed11e61bec33d868f0212326c1f78937070e31745aa804b007a0f7447a88ed083e0354013403d9506013c57980270cd2031454a803c809f19ec37d87750c02283a025c6e90ade04ea023c8ff0ff227b43a488db0e8e136c0358bbf11e900a600388f5008e23dc16a80290095009e47b82b900b60c8417a80268097145c05a8714808f23cc003804700a6013c541800711ea23fc01280030f4223b41ee86391816013429b8ceb008e307c45388fd0d8a0d641ae8a53174e25444a38c9b17023424535824301c6097438a84f516aa2c1423b8893001e0b840b5828701960a74025883f075e0f5c16880d1152a02ac24e83c10a7211bc0df80e5168e13ec17e8b1101f2018c43686070dde17840e086470a65018e579811919b603da029c0e30055013e00388f511fe000c3d088ed07ba18e402686c506b20d7452980eb11ea23b438a82e10119011e47a83dd0d8a0d641ae8a5300522aca003c8f3000e011c47b83d911ea1a3c362403d984223d447b870514d6090c022829d16821a6c1368c0b0fa6) (q (ReplayFast.packedGroup 6 0x294c3fc803f133e27dc13d8a3d076613b4145804109a2170c079802f02521d1c34f859711f2237c3618a6f0c76009c247809304fe2bbc0de4087800623d41e188f111b6133416d89670ffe01dc1ae873f090201d41a883b0810b1fe40418b3f11f21694084802f0f0209ba040c3430475017e47a8003006e1fe44788069078621b412f803f133e0a3403d81d300ee0d7439f848100ea030c04e88ef0b66170c383836101fe0ecc50285d7085a2634180810900bd01d60e9807706ba025a038c0bf05721f92034c00313b223d202ec00903a2239202dc0a1042d014e52e8444805f2804439401391f20efc0418c5f04d2153402e80bd1812180c19c8a87002633e467d85cd02ba108c0fd802f01fa03ec24984ba808f09a4577874502e500fe01f8089000500fe01f88f710fe2204001804700a6231c43681370fa1014e023800311ea0f0c43f88791102055c01f88f711fa23c4457825f11f6049c57d803703b204f44778a9d00a60ffc026876a80a704f413c828504e61a040ea8497009e0f4c1d8404d84be003406780770099013e48481b3087e05e2026c09d0889011e47a89d9000500fe43f88791102055c328897c806311b4018402f939a1e0c038808f0179002600489d711e90026004835b005e2efc47a402f809a00bc47988f1007e23dc2f8886d11de0d8402383e70d8a23d2023c8ef11e2186447b886d008d01364ec88f4808f02343f28573044a05d201fc009005e23c401f861f0fa100fe004835b11ea23dc2f888f3001200bc478886d04c20f0c01b804d007e27bc02388f9010e23ec56688b30b0e1b1447783e711a2141c0344047806e002401788f111ee21b413080470102016a023c8ef0a0e011a026c92b001323dc004808911ea23fc46d802f11e2186443689d908c223ea023c373009e04d43044027844627041624009801223d41e184cd01b60b8416d835d06d60744275400991ea00bc47883c3099a0b8416d80090c3e1302004c02f11e2013447f88f30cd623d402988ef0e0e276447b88fb19b62c14540804711f202246398c0b170221b460f8461015606fc58880090efe0d7c3c0887d0d8a23a459e400991fe01d40178b051502011c05581bf06a623e447b808911e221b4479866b11de1c1c4ec84e310b62ccc23088d701ce33ac42c8aef03021fe43da8af3083a0f0c26682db05c2326c1e68261006e021c013818b0d221a7c04888f711e2141c0f388ff11f222b462e818304620a0404282970aca11a438b8009040a33ec4068684812326741d8835d06d6294c3d940698fca1824103822b00d202ea029c34311ee022447a8037078623cc01788f110da098459084910d8a00ac16d88ef07ce23443f2822b009e187c260404f91ee23c447785070e0e21b45d286090b1e06dc03480c0809b23d447d88f311fe22fc1e1866b005e23c447b886d159a1fe44548569009e013446988d706be1e1426382c500aa2a6c3a1850500a603343af87af0d55023647888ef0e0212ba004c46d00110226171855f099902162da81ee80bf017c578408183d6063a034c8f111ee141c4368707174a1824487853d02be1082029c8f111ee21b422f8997032d013e47f88bf004d013647f86750f0e1cca025c1bd0965002e15a800a808f01e415140318b9600c2022cb010d11002640a800880632054543801280570b841d640138e5a0b04035806f088d00262e5881b150e01ac396806f06c9001e44a841a8007000c4794005873a01a2001c003000a23f41fb87d50011001647a8009153e000c00488ed000e23bc47e88f5000a1c1c009840116de18e44fb8139013a1c3a009c00300121f5447e400991f6011447688f9001200c4015801311ee001c47788f10e0e000c1ad88f505be03ac01a8acd0692015447c853717461e7c02989b28063000c47e88f507ee11440a0400991ea002416a85150005002647c801311da001c47780eb000a00c447b801311da001c47780eb159a01543b68707088623d4001835b0d8a04e429e83e710da141c004811d0c3e1822018c01311ee001400388ef000623d40158031027a0472018c8db0c3200c2022c00311ea0b5428a4013802623d416a821e802723f40ca8013000e23bc47680450006075447e88f7000a126c38388f506b6231424482150ffe1cfc04e84e90d89004e00388ef11da011400188f7000a110c43688f50c3215ac1ad80130d8a0f9c26887470c2d011647e800309361394476800711ee0014001835b11f223ec01588ef0a0e21b438388fd010218642b5804503aa232c02784cb05c61d1c025804d17061e7c4e0404591da001c47b800500060d6c01588fd093623bc38388f5027a0754462841b04f21b140c4819b09d2011c2338044810304f412e80a280f70d740e98b7080f30f340a683f280df340420b406b9a120a7a034c3711015013e02788fe80c7068c478404588020432021c8db131100fe37d822e807b003c0b5402980220d9a002c8f111ee00a4002803d008a001c47788ed07d622fc33588db0ad605bc19685030f0a0c6c47d403d800a23c4004c003002604f408e4005805223c447b803d008a23b447d87f9000e23bc00188f50cf6236c093856b0dfa05bc0048043027a140c47c825d069e12340ea85bd00de178c25e88cf11c20924002861305e100f601e803e808b0934001403f8006) (ReplayFast.packedGroup 6 0x1944083403591b6000c478835f11ee17c40c388fa802700c40018035134e1e043bf835f0066236c164803f11ee17c447a87a116420f0c4778045002627dc479802700ca2014329404591f6011c345403f8ca2041a019c00313e2012c47a403186be000c45088f4805f236c550402d958202cc0bb4015801a005402b402b84be029405c400791f6000c47a87f5000e00dc340835b008a00cc01881d5005e232c01588f700aa022401b886113da21b40248b8902ea02343628aef027a0f4c1ed8267009d00ae478813d11e62844142827300560d6c1e986c48057013c5c4803511b6229c33d803f1135001e01880450c1e0d6c017800303aa23d41e187f511ee022447d88cb024e179401684cd005623f416d8007006e0132022c0450006075445788f1096e0a2412f802f11de27bc18788f507861fd447b850700aa135c04e83ad04ca27da02ac3e70d890126436808910a101161ad88f500060f0c3e8804505b6010a022c00307860eb2021c037112e294a01dc00300121f4412f86dd077e020c01d8163017100ee00183bf069e075445788f110c212dc144802f11de2b0c48383b105c623dc1f384e910da141c3048a548067000c47c83bf0012020c0ea848d069e0dd436e83b106fa0dec3878a4501321dac47a403191ea000c1ad88a0805f2a1447a402d85121b5425b402791fe002c3c7402181362cc200ec03b12da1b1a00cc09b00b5002e001800b11ee275c47a4013800607444f8812711f5002e0138069000604f400c88fb024e007447c800b008623bc1a1889901122562005ccdb0006007447c899f0016123c02e801900d223ec42e87f90bf2181c312860b0106009c09e825f117e23f425383bf068600bc1548739004223bc00982e30e8e015427688f5051a00dc2a682a50186175c51e85b304a9004e47e802711f61fe400c885d003a23e40018343010600fc0058719077e2b041cb899f091e00bc39b845d0062000c019802d002609fa018cc9b11fa006447d885d0ff2009c22e8069000600245a0812716aa17e43038b07094e22fc00e88f900422a0403c89050686020c01f800b0e320efc5608397133e123c0178737073a317c5c0813d04be31cc67580c300b22c1c15a869b037e01240188041007a23d2018c15d048a01140184059802612cc526828912b1004e001800904be027c08d80a71289002e00c806911f621743fc85f90c0e007447c8027117e23f425380590006022400180091682006403488fb10ba1fe42fc8607160e0ad401381270c162d5443b8625046a22fc00e88f9077e0d7c20a82a906f20e5c36b832700162e040df81910c22082413e819f034201fc66d8c9b01060e7462f813d04be00fc6398ceb11fa129c22e8063150201e44828b01066e11b440a801311ea00dc06186890b6600c407f815d0512293202cc8ef0043228c22e8062803b006447d885d0ff201a401f899f003a009c001825f13f2012c47a401d8bf2114c439401991f6267c013805f0102007400c80710006008450a88f5078602c44fb807500ca27c2010c003006e23d200ec8bf00320e843578021004600740018c9b133e31cc01f8069004e017c0048b4115e6285c150813d04be33ac577805900f623ec66d87f902ba23d42fc803707860c543d887e712ca307c0848a130f2e1e046058c5d05920b1401c8b81059e1fcc5aa869b0062241406f407b933e009c02f80710032016447d88f50ff200fc001825f02d2086438c806915de17e44cf83c30f6204243c08ace80b3020447d401980060064007800d133e009c02f88fb01021dac47a401980e2000c4cf803f00d2009c02f813d11f61fe40408019051a01ec03a889102022bbc2fc805904fe00cc03e88fb02122b3a03ec8f9077e27c4032c8ef002a1bf40264019804e23ec001801900fa0194088827b0152000c013899f00be23d40408b2080fb267c45f802700be129c47d80810006097c47e80870226044413f827b00fa0adc3b88084810f009c0018071010e16f447a40878012097c13f807d0442022c042c8f5006e0662032c033036205f202cc5bd11e900664cf802700be129c03888fb01021fe409e800304be23f4464827b126200642de88f48033019400c81b102022bbc47a81bb06ee0162032c8fd117e0adc4cf802700be23ec04080710006002412f84a704fe0e441e983db00ca129c47e88bf056e267c013805f11f602043b88003010a0f1c15784cc80cb260c032838a810b043c09e800304be06cc04282730481021608780031212042c5e988f480e3000c02588f480bf000c12f89f911ea012e1e18310805f23e41df836e804f23ec478806910da021c2b888f100d2000c47a83c310da097c01f899f01020c54013800105b60ecc45284d111de0a6c1b08084804f267c040805f0ff223c447a800314a6009c0b0842d0f6627da013c05f14a623c403488bf000623d44cf8081062a00dc1e1886d04be00fc47e84a711de141c3838361010a076c0618027128a259c1458b7d076613b4017804109a2170c47c81290e8e027434f8a6f00e20e2c31d8aef0095009e478886d11de0d84383850700be294c47a8003006e1fe41e1806904be00fc4cf8027022221d43d68a21085a16942c184ed13820152013c8f100d2000c47a831503b623bc004825f078600dc06185b310da0d84383850700be))) (q (q (ReplayFast.packedGroup 5 0x11a00dc007008900660038a8c802b001c01a400f800217bc0228a8d004d00264b38974800b27c4001400191f20d0c000800311ea23e41e789670759000600388f30016002400188f5000200ec13488f901060f3c0178005001a003c00d89f7007a0144020827f00da015c02f4005800609a447c808311ea0f3c01b80c311e6006401d80030012001c01788f311ea23ec022800511ee09a447c8083079e00dc37b809d00ce007447c80030dee027447a8037079e09a4041803b000a23dc14480c7088a005200ec257004e15f401680e100a5006e0018269006e030a00cc00304d223d401d8007005e23ec0228059004e093a002c8f907de23d2000c8f9003a00240898023003e001c01d800304d223e404188f5006e23dc479800b000a23ec00188f5006e23e404183cf04d2000406188f70226001c01d80451442016c00c80010c0e038c47840198bf200bc01484f50e2a259c065873c800b263452d88fb15de008400c889103ae15f4478893b00ba00541af81d10ed5000647c88f50076001c47b88f30226000c134803700c200140d68a5b0a9a23bc47d800311f2020c1e7802b0036000c47d805b0002130200dc89900c601140018125052a009424c802f12ce2c82002c00916822a040a682a1125e23e447a803b000e23dc5aa832711e6307c089801f0036000c1348083181600e462f88f1079a241447d80f1020a05745108b1100ba2e045808c9b0d12258c0ed80050886336c40a8339150e0b0402a806f19d61cb2031c8ef0bae0a0c273405d8c320172030c8f511f2003c006800313ee0d0c590403b91f201a401d88f500c604f4478806105c623ec0c382d511ed0186001800911f201a447a848d04d2020c1e78037069e0dd406181d5013e1a9c0308165038501a60a2814900c604f44788143000623e447a849911f601143588b2080c704f4478800311f2020c47a83cf006e001c2f781db00d205240a288bb0f3a126416d89f712ce23dc471807314120274064828909d1014647a88f9054e034c028405580c6001c0354043808623b2016c055005a23fa02fc48d00bd01a612f80c2803b0074001406380c61022032c15915410026004800280c7001c1314013802623fa017c02f11fd017e3b988fe806300c447f400b801623fa02ec68b11fd016e09388fe80b306ec47f4057974e23fa02acb3f11fd013e4fc88fe809b1e0447f4049934e23fa023c77f11fd01163fc88fe806b221447f40318016133c393401380061dfc1af8013008a00c40e9803f11e623d436284d1090100c6018835f0006004c01a88f51642012c16d84ea808b000c4eb88f4807f01dc07a4035806a) (ReplayFast.packedGroup 4 0xf0c009836b076204e4021400f91ee275c47a400d8006052c00888fb000e23cc0058035001a003c4a2802e801f23ec0a58011001e23e400c801a8023000c47981d700422a82006c01711e6003400880150036006447d401b800e23cc0058026802f000c177852511f1004e001835905b62c82004c013006e23d400183dd00122efc01f83590ffd004e4798013000e00ac47d40158006075c01080648027000c3aa88f8800f23d4001801311f20074011801f06be23cc18a89d911ee23ec003801b002e000c00988f913b223cc1af8023003a23ec003831511ee0f0c12f800b002a2af401283b11112012c12988f107ce23bc567828910da141c0144017802e1d24528803311e100a62e98608804b000c12f8028802f23cc01280308027000c1df8083007200ec00088f5003a0d7c47981db007a000c01d80010026020c01c88f503b6044400e835f11e627dc316801709a2238a01ec3b3114a134400bc0330076005c4794029809600a201dc35f06ae23d201cc6f90005005e00388fa801f000c008801705da22ea003c007001d00de00385ee8027001c009402f800e00ba018c0070061002e003800a806b001c186402d800e0e52015c007142500a6003804e804f001c49d4025800e0c62011c0070099008600382e4803f001c024401d800e)) (q (ReplayFast.packedGroup 1 0x1c0018027003223ea001c003001e000c479802104be075c0068001000e002c47d802d04a60a2400288f1005e187c00488ef030223d434c89ef0292) (ReplayFast.packedGroup 0 0x3400088f30016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004001000000000000000000004000010088000000860200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004001000000000000000000004000010088000000860200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004001000000000000000000004000010088000000860200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 54, 59, 87, 91, 100, 122, 204, 218, 230, 235] 0x84004001000000000000000000004000010088000000860200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
