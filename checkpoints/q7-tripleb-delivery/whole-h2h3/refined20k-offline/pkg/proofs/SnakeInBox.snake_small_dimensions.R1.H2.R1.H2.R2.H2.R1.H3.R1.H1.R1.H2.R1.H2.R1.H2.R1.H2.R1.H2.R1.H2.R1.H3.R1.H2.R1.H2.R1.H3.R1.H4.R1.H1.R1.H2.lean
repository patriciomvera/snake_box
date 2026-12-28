import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x103145) (leaf 0xc6d8623e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2844e895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12781e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x111e1c436)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xed5d3254)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb6565234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11fe38270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x104a07) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe6dc6250)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdc5b1360)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf61cc35863)) (.fork (leaf 0x10e1a1) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10d613266)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf4de2258)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xbf57723a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13b846)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de39c53867)) (.fork (leaf 0x1021e42c839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15222414809)) (.fork (leaf 0x17a2744681d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f725e)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668c5)) (.fork (leaf 0x1622a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x114e22442)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba56d236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x13a844)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe95cb252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb255d2b8)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11be3026e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4780f) (leaf 0x143856))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdf5b724c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b452825) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf95eb25a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c63867)) (.fork (leaf 0x104177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc8589310)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a88d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12f8ae)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1101a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x113e2043e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x124898)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b414)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeedd63aa)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb8569236)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x121e3c272)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122894)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea1541a815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe7dc8250)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1378be)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3946686d)) (.fork (leaf 0x10f18d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b3364)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf75e725a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1005f93f0)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bb))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1368bc)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdb5af24a)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844e891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1338b6)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023f470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x125643484)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123896)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeb5cf252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb4561234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11de34270)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x114a27)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a432)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x12d653278)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf23e2)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e638c69873)) (.fork (leaf 0x12223c46889) (leaf 0x144858))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe25bd24e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11361f26a)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd65a5348)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee5d5254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11b806)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x1398c2)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe75c7250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x118e2a26c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x16629451883) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10de14266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1762744d81b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf5de4258)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc05792f0)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x107147) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf825e)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe45c1380)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x115623444)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12581a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10a163) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x124e42274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239464869)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd2d9e33a)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea5cd252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x138840)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdfdb824c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1131a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x73066)) (.fork (leaf 0x1422744d88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc3d802fe)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c651278)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e43b839) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf625e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722a453889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x114621440)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba15426845)) (.fork (leaf 0x14227c48821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c416)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722844c889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12b8a6)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x129822)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb155b2b4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf85e925a)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11e88c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x102151) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x10716d) (leaf 0x11762726c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdbdb035e)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10ce12266)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf3de0258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x126645274)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f89d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a8a4)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb5563234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x10d18f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11161b434)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11f88e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107145) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf225c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11518f) (leaf 0x146685508))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13583a)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd5da4346)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeddd4254)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x139842)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd3f8)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe6dc638a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3ac728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11862926c)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x14e29451883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x10d613424)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x87)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf55e3258)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x101147) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xff5f73ec)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe45c124e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11562326a)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023fc778df)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109159) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbbd702de)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a472869)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd259d338)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12e82c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x12be50278)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c53867)) (.fork (leaf 0x108177) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x120810)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x18620c21803)) (.fork (leaf 0x13a2544681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1161a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x19623c45883) (leaf 0x141852))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b826)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2022043c871) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe7dc838e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb0d5a2b2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12681c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5702e)) (.fork (leaf 0x17627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf7de825a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11e80c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x130830)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2744a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bd))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x116e2626c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdbdb024a)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10c611266)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x125e44274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3b47586b)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd45a1246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a824)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb4d62234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11e635270)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023c4778e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe05b9370)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11161b268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfb5ef3dc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x11f80e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x12de54278)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c638a7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc7d8830e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10d1a7) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x113e2026a)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c658ab)) (.fork (leaf 0x13623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda14426845) (leaf 0x124818)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4c821) (leaf 0x150870))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee5d53a8)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12163b272)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122814)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe75c738c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac738e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13783e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da394668ad)) (.fork (leaf 0x10e18d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10de14426)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12d82a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x128e4a276)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x128820)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13683c)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12589a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x133836)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023fc70881)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x125643274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239454869)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123816)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeadce252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11a804)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1388c0)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1101ef)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdfdb836e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x110e1a268)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x79072)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfadee25c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4581300)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12ce52278)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c63867)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfedf63ea)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x114e2226a)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb9d6c236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1298a2)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdedb624c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xf8dea25a)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12422)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf45e1258)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x11d88a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x126e46274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10218428821) (leaf 0x107607262)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xecdd2254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5d64234)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11f637270)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11018f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe0dba372)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c268)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744a88d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfbdf03de)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc658523e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13d8ca)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a64ad82fc8a4b17cc2f8833a8a4715fc30745218e1a148210fc5ef0bda0cea10ec21f043a1862290c70b067505f60be88ea8423084428ec6a311e9146e158833e8a331a4c44b87f28987130c47945138e2617bc26f84928a2309e44a782748a0f17a447b44c1898223b2282c5a511d112b61f388f6845b08b411383388123024425688f28a0723b445b860e89ff15f419d44f982ee23aa272c7e30fca0cea26dc51b11c913463d487af1205133e46088ec89931d6426444cd86220bdc265c2ab055a0ce2261c4c30e6613263ae833e898f03bc078833c898b1bcc37b833a898723cc39782b10e6512d6151829f067112ae04180c48947239418e809101890aa615482a70671124613f82850679123e6c78d9e887710ec5e7448d88762f32245c43b1795122621d8bc8890f10ec5e34405880a2b92242c40515c5120e2028ae088ff101456f447b880a2b72208c41115ad11e62088ad488ef1044569447588222b42239c411159d10862108ab888e3108455b446f88422ad2236c421156511962108ab088c7002c5544457885e2942228c42f149d11362178a4c889710bc5254449881e28ba211c423143d111e2118a1c884f109c5084431884e283a204ca01086210244f94445886227ba221c8e308f111064718474887f237c232421191c2084221ecbe10d462f8a21dcbc300022f1221cc17311d510de438805511d510d63f387e9067510ae5138a29012712ac04988f288432ab41ba8aae88232b2c5668127824e1604476412791d6049c476858311e9103655d893d1579101656c839d15b50f7627288ee879b2a6454b8a6b126e29b206ec0d31505002e0058a9315060f2c005842d085e2a4c06e8a4114a2298c005842f081e2a4c06e8a9514f229ec5358a6d14be293c21a8a3e8797295449a8a5681bb2a0c51b892b1471002e21b80dd085e294c2168a45085628d42118a2507ba0f34202840d08220f2c0058d9d1b3626d2005c00b13850f2e1e589d0882310444ed440d881a27a2202c40513f10f361e68a0887bb108450b40dd885e10b42078423084e299c5348a5514ae29445208a43146e28c450f8a1101ba10241ee89f113e627b44f081eb13bd037650089fb01b910de217842d081e29f453f8a6b14da10cc5318a51148610d65178a27124e28a2219ca6d14d629544988a56886310c44ee834113bd10c61ee89e0885f291c1cd8a48885b103c2158a32881f10b4217840f08120f745018a0513fa27c44f989ed13c207a44ef442f884e284a216c423144110ae215842708422852215c4231445109e50580031419108e50c8347143510861e6840f140d0f3620283cd13ed1016206840513cd1036208840d13b1104620884211b3636644d9442180162702208c3cb139d103e1e6840913e90f3620283cd13c91016206840513ad1036206840f1b32365c4d8440f801626fa206c3cb139910261e683dd13c50f3620283cd13a9101620284091b2e36544d74409801626f2202c3cb13950f761e689d307ba10146c98d911355101600589b887bb0f2c4e343cd879a0f746ca8d9313590f7600589ba879b27241e5c8e11389002e46e89b6801300244b4800a878b00244b3800a878700244b2800a874700244b1800a874300244ae800a800f00244a5800a800b00144898006873b0014488800687370014487800680070014486800680030004485800286eb00044848002868f00044838002868300044828002867f238c46f88fe867b238446e88fc8677237c47188fa8673237447088f8865b002c46d800885df002c46c800885d3002c46b800885c7231400542e190fa002a16fc7c100150b1e3de800a85831acc00342b58d62001a159c6af000d0ac6356800685331a9c003426f8cfe000a135c67b0005099e33c800284cb165c00342558b2a001a112c591000d088e2c7800684431634003421f8aca000a10ec5630005086e26880068433132c00342178986001a103c491000d080e24780068403123400341ff8916001a0fec485000d07ce226800283df112c00141ed8892000a0f5c447000507a6222800283cf001c221800483c7001c220800483c3001c21f800483bf001c21e800483bb001c21d8004834b001c21c8004833f000c21b8000832f000c21a8000832b000c21980008327000c218800082d7000c216800082af0024215800a8277108c00441398822002209bc40f001104d619f800882670cf4004413186720022097c225000904b61118004825708840024129843e0012090c21d0009045610c80048223085c002410f83da0002086c1e90001042e0f38000820b078c00440d982760012053c1390009029609b8004814704d400240a18266001204fc131000902760978004813704b400240998256001204bc129000901e6088800080ef043c0004075814e0012039c0a5000901c6051800480df0284002406d813e0012034c09d0009019e04d800480cb02640024063812e0012030c0750001017e039800080bb01b4000405b80d2001202cc0670009014e031800480530184002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe6c05443ed87da23da1b4c36911e9185e30b88ec8c27184c47646158c2a23b2308c61111d90ade15b88f28d07000434146a3902e23d2350c81f11e91a6e40c88f487870f0c463468d800a1ada340c81511e919fe40e88f4884b0f1421240c98192239228bc51711c9145628a88e48c7f18fc47744d38736134a33ec73511e519ee39888f283e300040f846798e6623ca33bc6d911e119d636b88f082270dd408942b9857223ca15dc2bb11e50afe15f88f2857b0af44794599873a1662337c34700f5033606688e4818b031447240c7818e2392065c0cb11c9096612c88f0877b0d04015417982f223aa12bc25711e10dae1b588f486e70dcc47a437186e223d21b7c36f11e904f61ce813c87470e8c1de417582ea23aa0b3c16711d107960b088e880d7000c035415d82ba23a20b2c16511d1001e00381e484c30984478425f84be23c212dc25b11e119ae36788f08cd31b444784643878a2342237c6d511e1118644688f68013002446a444d910e23da214c88f11ed109e44588f687cb222447b43cb87ca23da1bec34709250dde0048428807f0ddc1be8900807b00fc01e88f108c223a2058c46f01622a8454c8a97079602c455083cd152e2a64551854115062a1c538842714aa0f7452b43cb91ca03da058c643089a2a0c1e586690c8602c42138a7314b2112c2f8842b088e10c430d844513d624644f646698c8623945368a710162109a1e5ca6b14e20f2c21340b194aa02c452b465d990a14cc643465b91de261431f415f82be23a211bc237047e0ce22e2c8f7116a17a42e24659817602e419c465191ca192425484da8c9f0c5c3c382f88b9f2c6c2e78b1c8c37186c4ff444d889a2a2a301c6031ac5191e3018d608c871134546442b885628aa2f8c5f1147518ee47986930f3e1cba31cc6d311e118d669e8d3f0c6a0ed447a463791e60c4418b88f10d261cda31acd3d10e634fa315cc35050e30da2f6c347054617b2312cb6d0c4a2dba314cc850ebe321a313c6d90dae219c22f88e9007a2392307c8f104b2048412d45bf896a0c3417e45a98ba6066419f8005067916865d481db174d15c630788ec8a070bd449782fe84bb097447840c391ca031449680c282f705ec47544f383b6198c47583b300aa10e2233c12511da198c475446385f6254c17a445584520cac2df44518eb61d5c481444991ca033448b80c8864b0c0c19282fe886723b425f8502885f0eb40a1838a885b115436844218b4216a419d44119192119a0edc8ef03b619ac47543e387c623da207c8f10402081c367440d85921d7c47944058b7216ec19d436d86da23d208ec11d0ae223a206ec8ed0af2187c30940d18dfe1bec19d40bd986a0a5c61b400b881a189c202841108462b2421084510892002c207842d085e2aa454b8aab14aa10cc0688a5714aa2a6454b8a27145202f427988e481a328bc52180dd14aa2a5c51b80d081bb294451f8a4f14ca29e406e8a8e8893112452f8463079a29d2228c463079a114453c8a9100162aaa313c5bd15e110365828b030c4e2bcc2068af48c4f108c5628479090a11c62de8aee884711c4313844d1522108c2288a7a8c4f2a9c2268a8b15062a9454c8939152d11362118a7714ea10cc213c40914b5108e204844914c1102622686270c52108c213861b081118a62158a2c8c4f17c451e461b93f6015c4fe4619976a001c5db460d97de00145f8460b97fa08f45ff4331997e0cc466046098c1234d44348d328c1323c43048d3310d634d2304c8e91a660e6469a46039abe0fec6ae46019afe0f146c044579b0e00246c444518892299422b85f1085a2902224c4510c0210ac22446018be228fa215ca27085623940478a288b7b2b9c2de88ee887b2f8c5f0843d041e23d22ffc8ed0afe198c30b45fd824605fc0bd45f991d6060c02384f88beb2db40e28b6e8be328dc2608a388bdf2a5c54c855d0aae0cfa2f6c08500f505de47886bf0f1e114c368417391d605cc04c81768bbf1e6c3ca89028b9b1c0424e849286f7344c1bd8d148b971fdc4c987f88b931cb447945c591ee221c4cd888c8b83261c42743e987d223da2dfc491067a012428845b591ee22cc3ed88868b5b1f543eb833a8b4f169c47743fb91360fec47b4597912e1f3444745958ca2073c474459391d2046c0bf81648b230d441a783388b1f1b84375833e8b1b23cc39989930e69162e248825a8ab71cbc4794559811a03122aac5590ab6240a2a9c82710462084412833f0aa6155448145899a2620a468a45878eda1dbc19f4585835e248c0d9458386e624fc1b64581893a145a2bdc8eb0a8a0eb4296827102e6045404c833c8aef1ae419d457589b21e022b9c8ef0cca17a431f45338ed21d9419f402d805a14cc477456b8fbe1f7419d45678d761b422b2cb21166d087610e88ec8ac71cdc47945618d3e0cea2afc4950a251546475817d127e13e22a7cd47074635222a6c2f912ae0bd22a5cc5918d9152666683a1199d150e6b48542877718644764215877608522a3c8ef09c618fa2a2c3ad04e914ae2958d728a8714ac6b8453f90462084481453d916222a4481453b8d7a1b421f1c3ed12920f8a29ac81b11e914ce2d288e88a37086428d833e8a631354249451b91e2146c15a86ce8a5f0fe41f44523917a148a28dc2190a3514b647583ad09f114ae6b683c31add) (ReplayFast.packedGroup 6 0x20663118902902f31f4649407d80fa19ba40acc93194d204e5e881fb17a51d6e028875a841b08340f84811861a0bda407cd0b1a39202e19585029013103419e48078e621abc29586b308e2150c2424805807e0cf2400c621067d1ffe17d895505ed1fe65a58b608feb18e44c7846e8fdf127c1be47eb894e1ce23f4c621096e18523f2c49b06f909563f982550ff5185e13282230c2d1f8e47888570fc31a4c101c669040619da3efc8570f961f023e8c3f907951f264798693114e156a3e3c8f108b6219c33447c589760df23e1c8ed0afe12fc45e85708f831dbc3c544b3896623b231dc8f3114e18ea34bc0b3016a0ce20fdc69703f623ca3dfc7850f2614fa3dec8f1072200ec12c47bb8af2185a3dbc853109d1ed64c0863e8b5f06740cd82408b2b165431f45ab8b5e16ac19d45a38b46167c19d47ab805e15621a6c7eb11ee0d343f088f48f3704643ccc12502251d5e47280b30ead1e4608c813f02251e2e3fd87f90d1e15b419f42b38ff20acc3f9477d8f9e1f4419d47758d121a0a259c4b30c421dc61dd897f0c291dbe4128827067d1db60a185a711d1024e04988e48ec323a40c1803902c11d7e1fc83fb07c900c611880b50061156647281cb0ab11d6e01780b502820ef23abc8e50396020406241d583aa18fa3a8c34b06920ce23a2c15d1282057a3a1c17f03060cf22c1c58311e91d060e785728e7f23dc44b87d307c900c6018814d07791cf6273837c86470c8c3cf88f28483090412183388e7725ac472803d04de1e1c062808d11e509be137878b063e23ca137c79111e109ae135826f0d011cde2cd88ee8dc31b84143c28711e11cd647280cd124a031a2c0cd170b011cce6778d028913338465a84888ddf322c64f46c388ea31ea356cc6118f51aae6308c748d5330ec628443d887a3092353cc111849182e6088c2a8b43168430546a596e62e1a31bcb73171916f62de8b5c8c372d1c5ae4619968e2d8a23dc47b166d0d061a08b128c1b2be4589460986822c32301caf91619180624386ad1919121e23a86ab18ed11d623a86a918c511d622386a718a5111e22386191879111e21e860d184d10f621e844708ea121c5ec443d887a304a223c601088e1a945cf46018be218dc5c445f18b9a186c5ba45cd8b7a18245af45bd8b7a18045a445bd88f617c459c447b88ca16f45914465868211ec587434188e6119457d402b801e00341a0804f045a00aa2d4c3350f6d165e2e881910b51157e1a384af0abd120643c8480883f232c43b433791961bba169c33705a50a7620f829c88131024361443188122a1c21885cd153d11ce20484730b2e2a222a7c54f0c051ac635886028d6b153c35a47318d621ad2397cd111a451cb66878d228e53344469047279a1e3482390cce919f91c6e6748cfa8e3332ac24647179906326238acc8119311c266418c968df7320464b46eb98b231ba373cc31188d1b8e6198c488dbb120c60e443b972610ea36ccb9508751b5e5b48b7e8dab2dac5c046d3967e2d4a368cb4116a9002e0058b2e8d9f002c59646c3950e11ca204c6c308122972361ca5914e5115e6bb8456890b35d422b44799aee35ea238cd751af502c60588b16888b02c458a400b8162002c58c4423888a2bf2058c6c308e2121423c80b108462b1a361c44516011ade2228afe88af35e422b452b9ad614aa301cd5b0c051ad66ac86028c8f355c32346b39aaa191a2a7cd310a9d1ac6697854e8b1734b42c546af9a56162a2c0cd290b0115266938580891b32f4246448b9976122a198ccb90a920cc466345498a923352356cc730d57317c354cc4f0d4f30e430ccc230c1b10f4607448397be120a23fcbdd08fd11de5ed84768c172f5c23a443d890e182c3068bd5087a2f92306c60d17e5182e3058c0088772e9421d446d974611b2225cba1089516865ce8446890f1a942438619173616845d546198c322ee2352cb850c6f2dc430dcb5b0c132d14300cb350be32c7c2decb0b08f7119457b4473953a10c2232c5cd0b7a11ec2398abf153611922dec5bd15d11736542859794b229ba215c9ed0855123e4f5842a88af123c22b86011b09115e22b8d8c891f123c2cb86011b05165e22b8d8a8a9f153c6a286091a75153e2a78d4e8b17162c6a186091a71162e2a78d4c8b0316046a086091a6d16062a78d4a891b12341988cca891b152466c448b89160cc4664448b8a92335a244c48906623312244c54919a5120e2418489087a2fb2244c60d17f5120e3058c0888ff11fc241843d17d5120e3068bf888ff182c603447788ee11fc21e8be888ff18345fb44778c16301223ac47508ee10f45f344778c1a2fd223ac60b180510ee21d84750b422eca23ac619178111b6246846d0b422ec2236c619177d112e245844b0b422eba225c6191779111e24484470b422eb2223c61917751116222848301622b0c23b44458b7a2bb2218c43108fe11d42368ac0886316f4575442b889617c421584470862111430d445d88ba00f4472415399620c4c657415182a223c40a980a50b15155635e86c306560bd224cc30d0c6d124e1a38499092512861a384a109250f161e288d080f70d1c040807a89ab0d1c26a85cc8aa7165c47b45319042208c2aa85528a27239426e858087d70d1c2984163868e144a0b0c8e902c224ec0b143e791ee0fac4ad83e68153))) (q (ReplayFast.packedGroup 6 0x1c40d847258bce179419d47238e461c943f948e1990a0b3c64340fb95322a5c07d48c399d633cc686872f0e6214ac46185430d66238435748a19142190a40acc7d102a122a4e0cc35052a30da4dfc5ad0d161a0a148cc37052230d2377c6ef091126f62cd88ee937726dc47749b992020e940c284f8936f1b1420245778d7e15da073c8ef0c7e196c0ed866511d6015407349b589e213bc2b549b391de197c322863e936323a40b3891b02c926be18488f2935b03dc2ab88e492f718544bd86128fcb176c25e87e489bf137c24d85db054d032e06588e4935715bc42c87f28fdf13143f749a382560cf24cdc1ad00da06ca4c9c8ed16ae18945b08b76900b23945368804931f347435745fd8bfa23aa3d5c8e5061a239405a87aa8a47148c47649898e061c1c19d42a78e0e12f41be422788ce13ca07ac2a703ee089c3d3403f81e603d401f84c6930f2df45ab8b60930b23d43e6876f0cfd14764418853067d0e061c08900841f083c28e494d91e209744a6825a930302ac056833892fb324c68e8977994e342c2458975921a33da4b9c3ad0871218e32588630c8525be4a682ba92db129419f482991ea0ea41b84383870620a447a496989e213bc19d496784de1e1c15d49658bd21a5645b889083f707ec34a88f0924b23cc15f89250571168e2d188ee87430e8448149638cca15c24aec0550a8915ee475857b11d6012c1d6827500b614b2049c6490952145a047c08f0125057e474839102bd256619080030679255e2f488b51121057e01d815e92a71a7c341494f913222423ecc7d91279252e4758179123a05ea49fc119039606b22bdc0550af524f635c877485270a4c48048e791de076c47387b4927309bc3c382b6926f1ae434149358f9a22cc448492b8f9a24aa498c65b0c7e076c0be45478a8e201c0ed84f8925b03a403280e4925722cc2908890925316c44754927861a0a943ff47c58cee080c3e2492391e21a4c42b86770fc61f1615a833e89d313a43e24919916a11320ccc0c500d2031a0c8cb1b163a06440cc833c83cb057c04f81e4922f06b405081b0911703cc07a8900900b11cc455437387f20ada1b4c8eb024605fc0bc409991ea0da41b980991009207e479888b0cf5201e47784e30cb518d631a8d0d0e5e23844034423891e2c2447588e915ea21dc2118b1116491c6631a88068d6318d4358415382a61c62244c81f02a612222c0c6350b01152631a85488663054c19846b7891e1ada2d0c8130b4111de40984768be3123c21585f1171911fe409847e8dbb204c36e4445891e1112489c48f08450d06215848f068102c624780b088eb10ac409848f08ea31d221ec42b091e204c21e45bd891e10ac2de45cd891e10ac2e644878856204c2478486888f10ac2478813088e3142304c42b091e1822488c42b091e17c45c3447b891e10ac23d4465891e10ac2324473891e10ac23943cd891e10ac1e646d380161b4a368c00b0da11b0e247881308561b0a398c6350e61153e31a854e8d6b18d435a458b8c6a162a357c6350d5d1c8640f87208e37207c38d448b82a6122a246c153195a1232487c81f19c9243640f8ce692171374270833a9213239407880350199241e26e84e1086924162d888ee91ff1e8432140cb8196245406446798cf6263c33c48fd82520cf247dcb6d03862dba117c22f04660ce247cc8f70bd222dc22648e78bd223b22a0ca990a822a5a471c8ef130215ca470cd1d1a3e16246808d0691bf344c1908d1491bb10ac24784650aca11ec2e78b0891b70a04141890091b31244104827a91af0234047855a91ab239406389230195234e472803b063a1562468cc2118863114467c62b185223366058c14919730fc620862b18161a9a464c52b0d66150c46148c78c2226242b844098cca179c20448b190520e1447a4881875a0ee435e86cf90ae213a005c48f0d9e2204583882b1162002a440c445001520ae43b8af2903f336c1a68cdc891f2aec08e8abc8857207c215845d091d207e474881f08562204472845f091d207e478848f008210aa409c813105623c20a9ccb1195e23140a9881f11e1231618f88e4918735f422b48b1884602c2457c4e909720df2456c06500c603221d3c3a7071520de1d38368864320dc41a833e86330c64190890091572a6407b8a968fd31fa447648a9809e223244dc7d311210fb645b88c107d9223e15a82990ea5223601783bc8f1723c419f878b0d1e0b0433b488b92da158a022c02d008a0ef242dc3a907150fae25c83ea878b216c1e247a7841607c23d1c2b505321d3218fc7a30f4e0c7c47847a38f4623ca444c0330779221e146833c910b341c68c418f9636063c58e488396da18b45b744318b9e2c243014409897215c21e6c409079a10c2440c48f007a10aa43fcc3f10fb3054614487b9636175458e48799a2620dc68a4029819200a406248779636061c58e436d91ea0db44a7837090e733cc683486b8c620cfa433c4c10ae12196238848490c32d0c5a5485f8fce20e2429cb6d0c622dba2c3cc850b0e321a426c1070679088630a82210ae120fe2b182190ab520ee349885704a920e63438682906308ec11a83388ba32c6c2e88b1c90572f4434a8bd2903f32bc1918cb0903b22dc25f84330442185240cc61d1031206e2b688270fe11eee476861f0f75024604884a90189) (q (ReplayFast.packedGroup 6 0x23d467f8d07142d18063598542891f28ac40244898df2230450c86348663290451589ca854b0a945208a2b066110ae1528a2b1482243424488130856123c3008c9e91871be446148dd948228ac46e47198df21c62354c2a50d511bae15286ea8a970a942a5434194560d0223ac2a5145629044868474887b28ac520843c8b7b28ac52085bc8b9b28ac52085cc890f0a945208a2b121a121a304ca2b0c1124465158a41122111965158464879b28ac1e6456594821592369ca410da5002e520800b167e2d52361c2a5148228ac48686c28a571be429545438df2150a533c2a518a929965208b3c94c7290459d4a61854a315a52fc79d0f9129762b5857d0d01010e02183bc94b70cac17a493385ee24cc17f491d921e2472400c61f1001296645e857e805700cc05d802a94af00cc0264a558cb20bd23dec8f106221ef2223ca41054a28ac610844691931be435a88c88be329045158b4316ae17c2529c8e9023626c405281b28643286c1cd832094a32de45a1861a949f0e6c2c74a4d912e0234479447b948228ac3048565105611ea525c637089517163ed85c494931f4c36746f99aca074c6b342a598960a9462586f918990a9647982a518991b465208b3d0da1261e5b38986948f076c31f4a4591ee1f6c230440f816e0cac2a6420791e2103c10389970ce9290e0e181bf067916de2db814511d529065988b330bd723bc2f588ec8dc330d43708c36947f0c8c4784a3d862228d251dc039050a253251cc9751a15117635285a08083117402088e882d3046c0b44a37865602bc17c4a35865602bc17e499d94562a0c45584648e971d344ce874a94670cec4c4868294630abc17a49af8e1e1c1437a89af05f928be1d18900945b1e3c18f82fe88e728ac23988049457295405b8a569453023c26d4a27891630b2512c8f30f3a12a42e449378e0624da17dc30d015e0bea511c6bb0d820cea4cac8570ff5150624881b911b511ce23983cd0a822a0a3e1c4bf0ea9052629a89950cfd051e0a48147099519c647686710f85243e182890e8e6b23940788734944323bc324865a943f112c5bb8b8a80df0adc03782be86632434198848f102610ac3008ca48897243422545a1921a1682236c90d08d91b6648686d88877243421d443d921a10f2223c90d088d21a626c878f0f010e66434839911e1287618e88f2809b02ec02683bc87e30fc41fa89fa8e6b239401a87348d2b1c1434a4861985e234238fc8f70e0a113238ecb7b130e1894430421984321c7c38e87c494370e0c458833c93ef22f425e89f68baf2c6c2eb8b1c943333ac6794959916225624d0c3f708490e4e1c9886911e11d3e47a868113421a8a10bc75d042e1d3a50bc5891a31285661a8c37017a221a509c8971269130e26188f29423001419f49598706256240fc087019d130e4b684c28eb323cc3ac881e906f20dc47a4a0f8962124a48fc27b123e09da506cc350b1e30da505c3b300aa09c24e4c8e501de2722504c40511dd281e47b870f08990e661cc885911d110a647b87d3085124365cc81cf172d02c648680b1128e2c42058c0b11651251e58d8b1d1612251c5834811854220423f8c7f113421fca502c5b111dd280e474803d0396059a3afc7d30ebd259e3c3826f12ce04a415b44ab91ca0ce434b84aa9403052405649ff91ca0c7401d80c289d7139c275833a93fb0154195827093f706140c0890093f312741be49f78e9226643a549839306213a4facc7d1a16324c4ef897493e72bd430688e9164a2c9c43b8b070c0527c619588310a991bf611486fc93df1a1c068868293ab18a4647457f91ea15fc4388680938310dc21c498d811a06b240fc691103d1d4e264833f0d3a1d4a487c30f12011bf618482fe88531bf4214472196da06fc5b74429912e10a236ac6d516ae2d92214c8f707ca2634214471b986a30dc31586e911e1054e0a98720891b12343904477891a1c6a225c44b08ed11162228b28921b02c45954721921a1c82460c90d19f1120e1988c8b194911fe23f88130906307a32bc47f1835122e23f8c1886630cc448743b99952122a1dac3b511ea21c41dc88ea83a7230447641cf839e23a40e9865711c91e9e00a87a6937f065c4df47ef832a1fba454c19713a9177637a85dc815b02b4454481d903a23b242fc6bb10bd1cf62f0849f0e791e6e09f879a8c4f189c47847d9809a270207ac34901e913a638384e887031c443ec437b9a2634541bd83808cf319e447944978bb6125c257837c8813102447647f58fea23c23dac7b511dd183635b860c82c712f40b147c78bb61f1a463c8c711d927b636386c5067527ae34988570cd1227644e842693d322dc21349e791ee16441e549e5912e23da4f1c693114e1ce24f0c69311e1277e653848a93bb0e5c21247a78ea21e9a4edc8f110ba116c33444358dea10d24ecc6f511ed275e47a88250d3a1a6a4eac1930de61a7c4df491d91b60982452c8a50c8510d621a85dd913a177434a47c7893e0a9a1eec32b060102de05b83dd11c903b634987c681d703ac48e80ec93a716b42e049d182a61c6a4e7c5b111dd273635e88f0938302b40a0888c85230a444e089009397119423d856510ee2c1a470c8e10c5223ca031c06300ce06c24e4c8e5010e11224e3cc8f138b243c6518330905b20b468a49c380de01d40d8406980d2) (ReplayFast.packedGroup 6 0x23bc47a88a904ce16e44854267984223c43158c0d15ea244c05886d114ca2bb42118a6316a21b545358473156e2d344c386d90dba1b9c57583b7074a099c1da88ef0292213c1cc88e9061e243c5a1861916ee2e44236848b185a310c53086eb11ea22a447286291a4a16ec20285cb16b2186c31b844b10fe299c635870911e20c3c48788f50b1233fc3148b830d4a168455f8c6718fe31c46498c79191e0ee424687270a4a342c675897484d7050452b426791da23bc47a814911ca22a43f28404829323b447a858911ca23bc13584d71506138c61088f10c56303457a891301621b445328aed0846298c5a886d514d611cc55b8b4d130e1b6436e86e704ce2d0c5288b9108da122c6168c4314c21bac57583a5076e2c24474887719fe18a41da8d2514ee354c0a48827104a17bc30385cd082a23fc4878450829323d445e81490d4215f434f890a84d723b41da88ef15d62bb458483b7074a29ac2398ab704ce108c5318b4d14a223c43158c21181a2bd448980b114ca2d444c38b9108da122c6168c4314c21b4436a86d90dba1b9c375826a8c0f326c6a985f1089621fc5338c6b15ba1c2464989df091a2b62228c8f50b1233fc413882519d617bc2e68af084d723d453b8d5311ca172c45e8589168623c453588e910ee33fc3148af51a4a26dc202869f04d61a842bc88250bde247447a88bd11ca172c202869f0d4229dc6a98589168633fc3148d250cca0024228860716ae2dbc30d8ceb15e1114625f8665104222f431f89b30ca6246c22887ac923b2a0c2e688ff061e243c6758af08f5b1eb43aa491b8ca6191429f490f96da2dbc2fa81bb123923fe4788397123633ac5788b6d16de17d40dd890e84cf29fc47788e5095223c411485b911fe02dc485826706562ba418988a70ab523fe41e88ef0b7616e41da88ed11ca192445388ff11ea22f43f2833b0d3e099c35088211046176432484a90c7e26cc3338aef12052bc664d8637089621fc5338c6b0e122b74542c9d119262a12452c7a111492bbe22887970e7129fe477877f0d8a10143e388ec8a4b16242928d1d1aa629fa576c5b111dd14a629482f894b7093452d4313862614a45204aeb91de16c44754a4b96ee292a574c2a110c92b9e6388c788d1b13243b7868d067d149629288ca8127024c4724ae5925a1242571c8570d261fca33ac675132e19aa570c8f511da22f42bc814904ca184a56fc57d15ad2aae21e86a90e422aaa56ecc7118f92b6e3d88a7495b333fc47a8ceb0b121c6256bca230d0e0cea56ac75d0cf915962b2861895a70a8437e45758d7a1ec42ba48138f12136440946918d5e150a346c69d0d221a32568c42314c52b3e4f98a62959b31045334abb90ae16e42dd8a2315752b2e26b8665134119463cb8650827713bc4f64137827604dc480486586120bf2323ccf30d5e341c2a78d190a56219207eca9901fa2a5a2a1c54f0a9214ac32384790a86115a330c6610c7d2b260c1806a907316e42028a2310712b1e25987bb067d2b161ce8a14958717bc21e4ac19182342a55fcc0d11e230843158a6e89b7136c28b4ab795ea23a44758b0910ee2ada55ec3d9078206b22cbc5b10b2d2aee2d6884e815b11cc0568a6a957300d40b34a1b971e11b24d1cd13143634524d0c5d90c9218fa187c415061e26822cbc3b311d5016e02d89a284b32c94531425784ae0962257c5971639098e61f8a6684af098c12b4493895e124a3acc913016229945a888ed130e1c945a68759156f180c2b24ab58336067419c4759879a123c3ac8a82915f00f401d86688bb7176c457461f8bce1d622ccc579104e15b430f8598927706bc49d81b0956715945a64ab18aca186a38dcc35186e1c6c37289028b8b171447b486590ca2abe2a48aad8c8e150a555c8fb14292aa660b8c28954f31e4552cc3f14ce3192146cc35051a30da551c7b314cd2a863498994953f0e5c4804a9d90be001428e4a9b82361242528cb4d14a12a562d888ee952700142f74a8192ea354c5404a9188962d345c58a5196ae264c5b08a50951f31e44e34a8d912e2242545cb8b08952a262b28b4d16c12a1e03f866e950b277c39389751503342c68e8a7f8d5e2322130c26111e1014e474818300a6058253ec7cb0d9d243e4788229121e236c12f491d91e208a448e49a1839a2682407c87f14cd0986130891b04bd1c663938975101e1c6253dc4590c710c8668983211a291cf61d6873c94ef1f2c53b484d820221323fec69310ae1ff253cc1d701d11f7e45387de94ef225c4ab4a758f0e1af43c04a7389960bd2136c26d03e11cf647585b111dd12661888857114e18ec24c849f1446086225dc4bb0e7910f621e84470d5229c63158c0a8ffb15b43fe4a6f8d4e1aa2343c68712a529a63ae867887d7087c1f54a5f8af219fa52ec59d11d1172e2f389f8844b0cfc3b782250b95136e10084da90ff30844788c0d0c5621fa4fcc4bd13f1296e127816094b31324252858c94a7138c52d4a41863e1e2417c4a2b8952297a50cc45f142f1e743498668942701cc19e48cb8dea284a3d9cc21182e30a446540098f6600223acc49d07d5130e3ac84c293971a2c2ad490d839e1934529485f96da290c5b7481393da1ec43c047d191ee0a843e8480587360cfa021c6f50d3e217a016c02d00851be647a8a5d06751ace52c88f48c6b)))) (q (q (ReplayFast.packedGroup 6 0x262e0cd879a886310c441582588dd31ba448146118c22184c4c588ec905b20b46894ad9821609c203dc19d00f52b5e04380cc95ab08e44054acb93da1e02272c391085d10c6306825908621952135c4e512a504860b9826a822304440908272958b042c19c4a558656295242ec14b06710146478845b10ba288c334403180a200c255fc7d312c926a621389a907c92a1e5bb846c8bf718fc2fd877094ff0e643e5884e92ff0f342398a83072e29b229ac6a112fe14d2250c8ed117a12822b6cb4b169a2d0c55b86630be112160ee856d0909024e47284e1012529e626b85f094ef00ec18880c68ee31dc44764a69897e1852522c9c30679289647b85e9116a29124cec8e514da26724ccc9991449299e62186ea891331e42444a6588ba18943d94a638f6616f4312845c94c305fc4d846cd8d9a213a4f0c9e10cd112be42988fb095d295e45780cc94a7242c2f846a9942a0e6c50642918522098a28ec6a90d4e117423cc51d0006217a22bc47908ad29462768ada948f127c3e44a3d914e28ee2538a68907f20fc3e285629457323c1dc4883910617ba4fcc0af07b927ce32b8c2c93df32441dc4971958a28323f5c75d0fd50eee4b883ba937f19641ee49b5894a2b5239ecc21182e1fbc6148c0b0c56098a021c73d00851ef627884ef12d21df4345c68b12a5181647882310f7912162ec88010c0911c62388484900f23bc2f18649100d00ce01985909343246c63e4695912e1a52244cc93191e277c244499393262a2a049c8e50f3a114c04949958fa2257c297496392be0f2a4acc22907b9068e0e581a3018524761e686029237310c368491198e21aaa487c2a1061224ca297c2a10a5d23fe01d8311018922ee1fc808d0361010e02183b311d616c447748a987721232244c9c50911152667a8d071a3e1abc2a7847908ae2ab42a48d1b19d61cca452cc0b0fdd228663f8c9290c322ec00447ef8c162b3461086a68a8734642a147b396862d5c12b47ad88020fcc1f345418a8206dc46d45cb89ba172a257c4af16351eae68989591a291e9e46088c288c7132c23144d3867e132426943138f120c4a1f5c19702d60faa36cc6b9033e27ba23fc6d908fd10ee21d847e8dbb1b6436e452b88761b7223cc52b08f111c629584708dd72984375475994c231aa368ca6118d111162228a64816302c4532446d972211b232acb2714c518ee05b8a528c6f268447745f1934223ba2d0c6f713f115ae51d88f0881f138c2074525866a015413a4523832626fa247c0110f4d0d4e1a68352889719544524397959623ba187c397061d110e51588f2840f02dc52342018402081a220c0570885052602b844080870ed447a814900861b0453e4047806a03c40c1804700d509b6186863a8087052447788f50ad623d4477814904da1d6402186370f5611446058af5122602c43688a65091e2d0c5a786d516ae2d944768a83079a27cc531871d0db21b7461088ab19fe23a40cb84dd0a4629b44758b09156e21dc5288b910be211b4225848b182a30b443086e314c21bac43b875900861eac2288c0b184222ac5418b57193618a46928b83122216843d986a714ce2aac6358c670e1231fc64989df091a14922b5c56b0f591eae47684e70fde179440a448f876a23d4477814904da1d640218637065602dc3d5887f0f96123c24f87ac8f570ed447a88ef029209b4021863712b61d643498a7d0f96229c4ca823d104e16e43d548158ad62b5a3f7c8ed117a139c352856b15bd1eae51a830d09311d664da84f109de16e456b42fb85420bea136c8f50f9609b2367c88b14f22402291c8ed0bce12f43318522894315f4352448f94fa18ec11e82f884db23d447781490f5a09b42f388ec84db2bd448980b10da2299447a88ef0292010c450848f13e6298c5a886d50b761eb42d88b09032e23a447588770eb21b6455b8c210c6e33fc314881515ea244c05886d114ca0ed447a88ef0292010c450848f13e6298c5a886d50b761eb42d88b09032e23a447588770eb21b645c18b8f08da11fc67f8637156e02bc3f78a511716112c32b8c21185a1b8c4688a610dd60d1c3678c9b0c5234944768493097a0df42508ae111fe256c3d583f90e5622a40cd83d3106216fc136833891ff316c634870908a2302c60a8c29141a30fc5338c6518fe324c4ef848d0a49205605786cf193621fc5288c5b172211b423f8c7117062e2c2258657185a1b8c468854b14c21bec63486291a4a33ac4e8852518e220523f7c7ef097a23b2454c1cb035a181e08e8ae2808723dc02186070b691b3e1da86bd0d9d2286477814911ea23b42e587ac90ff0a8418687fe8f5b16e42dd8ad68c6f0524477863711ca137427088f50ad616e456b46a591da12fc4b14637829223bc47a83b514fa1aec47284050b9623b2303c5f308091496675858912ea1c9c68585248aa708140f8414991ea1f2c0a4426b898e03a20a4c8f5029223dc4598552846708cc1354529817209a604a8a8684cf1e844504141828204fc19c4257922216820a4c8f111d20ed40a4803b062208a412b8261073209a44278267016e1dfc294426791d223c40a4803b0622095c477839908a223c447481cb076a213c188803b136e23b436386c50e4a099c25e84a1018511461148311147a108e4ad8a36874b22a420242678b9626da0a4c14911ca) (q (ReplayFast.packedGroup 6 0x196e02283388b6b23dc29085b48663237419888e88a73196c31f88eb03b6015421c85a7028a23a228fc85311d9129626b84a50f3a14e422d864d0a3d11162228b1b0162244c57a8af3128a2c72203c8f511da22fc203443f91ca00f421f4a3d8c922c823cfc3110f3d126624c88f280e701cc472481394f623c22a0c2290a8115b6567856c8f7b1bc43de42418de2204a053c0a704812436324890c8b5716ac47747fd94b223ca3e7ca5311dd12160f3848484d7065c13541a38346239234ac5e90d291e9645387fc8e6705ac20243c58f9e1cca132c7a50789088e1118264947729dc47244e584561392500c39114fd23fe47f88e48a5f14bc47b4995932a23da4dac9b511e526ee51d88f2930b28f4479497b8b6223ba43ac5b111dd1eb63d688f68d0f1bcc3434861876a21d21f2c8f708c2267c1f2480992f623b203ec0ab00f9149e0ed85268f6f0cd457c475b84761d6a11fc23f140119ce33988608b971bdc2e544bb8dee12ea36cc1930db11e6e4048c848d8f2ca415f455f883a08c448744cf803a00640c543ef8046007c0c543a390da1eda176c03d01890b9e14a83a282c70fec44c8a4d127d019e033877b11de27a4476406791da26ec47280670d8a23bc36387250d7a23c4479819b136e0b7405b865903ee29e4153406780ce137c5ae4067816e23b44e788eb0d7a23c44dd88f307f223945ad88e905da0bcc17382dd07de1f442678b5d0abe2d7c3cd81190f22049c08f816311e60fe40478a79035a24ec0fc81cf00ce21044c24b5f85ba19640fb8a7902c52d764db88ee862f125418b49bb91de239405b89bb0d8e1b1447687250cb20dd42d089ec937702dc476800111de1b1c39289bb11ca127415347458e8a23a253cc08f093a29e25a2cb4511e52c2e58588f696b7169447743b993aa0ee25acc39d0cb909ee248827984f2248413d49a9935223da4e6c23d09ca2732510c8ef0bc62882589c32b16252d56479808d056e2d4e3e98b2a96930c2c18189fa9013321c4708808968f050c4744b218c9a24345904b4583ee0ada47ec23911f92d0602584f891fb0eb44fe4425865601544964417882e1092039c8f3061a020c54280cb057601cc47e4a8591e60c3404182b692d725ac2374a7b867e163c53d4a7991e60fe415082b694a31bc452840f994f223ba003c1d701f2001a097c12f19d632145424aa786562a9a59fc1c1167b25040ba4b3b816e138c17e4b39861a28d259bc6a501be0384093843893d327a447b495190b2215c474803b11e114de05b84e311a510c61d9805512a2282a07bc0f70a6d0afe2188ace80b701bc02d82be966b23dc38289e993d2269447c4b3389220a34045893a966323b440c85d90ee12cbe63f871713a21c9c39884570c021abc68e8d0b12ea277c596cae719292cae1fd83f908c10a1e0d281dd0b1e0a1a4c2c0031309170642b85c0965309642e78ace8b6716cc477494f8b4a23a2441c7630ece240a399c68912a51606531888308b911d623a86ef085608163148c5c818f1ccc2c0403791ca00dc07880c681cf32444e2404f8bc6253a024c91f04ea0124027833d040a0ce2033c8ef067a01c403388ed0bd2039a593c8eb067a1d0c04d894a92df022c4b7893a964b16c4477498d83962632591c8eb0e860cf4091894a96431d8419e406d80da25ba147c8e502fe1d0c26380898112032a11bc237051d01d603a833c80fb025403e4b198106032a49ac08306711a4638289348c8323bc320865f0c7d18d63a1894a82df33fc67a8d070c6a347c348416d82de05b4138495192a209ca29dc8f110ae14ea4b7c8f300ea25bc58c44318d6e23ac5848b1108612c7e5a588ed16ce1c7258cc07500da0ae258bc0b705e92c56254879d0e712c4e19c8659009e24b2464c6af11912c3e18689f8961b17841be481d91da199440e479f8f3e0c3441f48c596b2095a120c33904820132289ca8311561822258c8e50f3a144a18bc4b106f9064618b88c4831f16940a288e883172c6c58e819111d2173c475818f0315149e260852701c9246647b85e91231025e04b809f12952c2e2f4844c960b23dc38285b48aeb1e3c38285748e3f23dc459871e878b194c44a83c4940f0a845034b038472103a4ffc8e5011a072c4ff4b0194da239454188ab0f65115600c801b003a115257fca230a460cea56ac0ef098e0a5c10482728dd319ac372c6e50dd1221e20e8ad4852f0a5c4434815898a205257ec339156a260413448ad915a03aa57dc275022a09c257cc20f04e107060ed81c095ef132c52a4af191ca072c47f473d8a961bea30bc5e9119517d667f83651a01150618884cb13f10a3613f828505190eee0ec83768527082413f827c851f280419c41bb96da2dbc2fa885f03760a3c149426584ca0eec30b42f78d2e0bda146c1bd0a8102f6131873d051a02f442f845c94b321e452c88de8d171f3c34547e18fc223c2076c8f10f3a03b44784aef841e27f2576c8ed0e4a1a92575c20906792b7e26b8a6c90cf076c43349e991ee17a44f4418b83160cf256ec04b04e92b6e081810906792a9e32c82fc913b23dc2f1889c83130624480485d938a2a9c64746bf8d2e0bf2216c8f10d7e10b2028c79d00a11f1e05181aa8b8f06f40d5414d89de1f1a053c14d10b9027604e80a71295070609385c7087106f60e081bd0679) (ReplayFast.packedGroup 6 0x265c64d83df078e0c5c25e87e507da16841be8b4311e631740478ab50c360c9437e830b0da22d9c60588f519fe30543ed8c29017a319463f8717165a277c24681f505fe073c28085091532095c3538aab0d5a05bc0fd810b0cd609c413c83b515c2163a0b7c20d057231c43a682cf0d561d9c3b18971192227144608d0b0e5e05bc43783ea82df23ac3a18c0b011e2d0c43b8b0916ae2b84340851b024e000c42f833d0856046c0b781ab1a4a06f43b6894a85ff23d44768a9511d62be44748997047a2104570843303f6042c13c858f0cd6116417f833e8867051447981f5041a0ae43a68681059e049c3a1893087d721b45ac42ff8d3a2892171c6950e1a23bc34a84e70bd6241447589cf11ca2be447684b909aa066c47481451082211c03383d907c20f7c1e383eb11de23b42b985090a1a023c11e88f30ca626cc3328af911d223ac4cb867307da2594219832b0c2a0b8c09382ff05ea1bf459b8a5501c20edc374817b041e042c5a4874d059a0ae2374c1f104f207ec37449cf87b20f8440546958d2a23cc2f5896311d91a56477806707b208f420286bb11e2243a033c6bd11e20f7c477806711da273c47583e1173223a447786bd11e20c443ad8ab50fa61a5444a406791ca019c4db88ed11de0f641f089590612172c4794b998b4a23ba5cbc8f70e1a27a259ec5b111dd1f0e472808115e114b62d288ee882f22f43e143ff87fe07341858416871708c420e838a856f015429641378286008c00f801b07522c8a099c2b7057a04cc09b462d8c5a23b2434cc2110d1227647b86f5113910e659e8438972b0d441a7865891a3021419c435b86b623425c9cc210dc61b9c538848a90d3195c4344b91847a08a42e088f091a30d741384869985a23423ecc7b10d7a21a42dc87d882a305440ae4b8f863a22524f5c9eb11e12e360788b8b806a033a534c8b714d12e261958b66903f03bc40f411591fa08e41958055022a1512307c8f100760e4418882310c1d2e1e2d888ee970b23ac58385cf16f92dae58f8a1a8acf215c344856694331aec1e2488d91e222341de8a1911c928965b588f48fff06443ff4973828625ca258c3fb07f22892076c8f111ca116c32680ed0962288a5acc6450ca6240a519c69f14652a465ac879a84f709ec642498b8696262a371c6e3184230b2338c83111b9003e0078a83079a2b3c5488ab70b6223ba287c5cb102913a619580af14e502b602a83ad04e1003e0078a6d08e62b3c5488ab7015a23d42f58670801f2e145688a91156e11cc53588ed11de003c47588e9170e2e145688a91156e11cc53588ed11de199426b88eb0bd618fc28784e911d200043ad8ab489d313a42024b878eb62ad426580150002269c47985cb08092e1605685eb0ce223d2301c4730c052dfe15089a6815b02b42db88e8815b066c0ce8831152a2dfc0ce819b11d202b419c820b11d60ecc4fe44858c9212a44538484970317ac31f4b7f959e2a4455b85b111dd003e00780171569118e119846294e720c43ad8a729323138c31b482589422622336c68f104a19b2313c9910c4d202e11e86bd10152df6588825896f72e0c50d4a9197062a4238fc7cd0e3d269e4188b388cdf020c337456391e61bc42b146a391ea1a6c4d386a296ef23bc332863e8d0b1a643428a3296eb2d945bd4b7381fa2a725b8c6bd0b8122e611c88b88ed7175c3b5412f8df631f4097461f8dfe187a230c5e908c114f629e8903112622425b5c76f0a692da635e8a7c96bb2d7447a440983a6049c20440a1814202940b24b678416282a4eec9dd11d5099e329826696c71a3c45f4b5f91da199425f822096bb15e447a88270f961a6a594c8eb00aa2b76475812513bb0ecc21c47d98b7626222a9c3ff13b907d60fa85528bab114c4bc4187830e17544744577867615dc3ec4a17990a0b1464348d989220ecc56e88d89383124410482768c0f06c40da83fb0c0d25e650b88f0917308f41148b28815323cc4e1808b00da02a213fc39910b21d8212fc27f04bd2256479808d07f22d12441c8550ca61e4c44a86428ff7308450a86e68cdb1fec4bc87f680b70fc402d41f983f20982004c8b90cda21bc00443ab875623da28bc3b5138109ee4418c86821f08a413d4027821e009c19c418d831a240224dc49b0a2d2d06475818316812d6e22989ea965329f44784b218b6223ac27285a511d10e9e1a183a6873f31c43148c791926323c4ef89c5091a1e9a01fc03f06f20dfc44541bd837a2c840de81b7073d2c861cf81b906792be62d288ee9323264431c492192fe2ada417c8e9072205fc0b0425f83f2097a3eecc6512e2098a3aaccff06ce3402343c7dd0d0d05f625b875d0ea905ee475817b124205f2402c5a511dd1b163ee86c5109d1dae43d8805031514d629a88f487571f4c1d543c3914e188c3b5882f07852a3632e80030f3529fe2908964874f0e441d347d993120f121d3c22b074d0eae44c83e481130c34044424384861f621cfc39f0756240253dc3510995200e67f88031a0115be478878713c10ace2b788590565236646c833c94f3169427288e894ef02bc46a4a59938a24464888c9094a710744b5c23911b9258e45b896a87d323dc4b183e892d71bd43e98a8c928b0fec44d4571824e15c246ec2a1161d022647284c701120cf245fc8f112d619da020c04111e1))) (q (ReplayFast.packedGroup 6 0x28364f986d093c3305449c418d990a321c54882cd058a0632125cab30ac9016e125828100b5275644c892a939f12ec40a499981f628524a9c5ef14c524e63b189388d9b137c23746cb8d961b321b3c7cb136e101442787ed12a50d861b083670871265e29385f08cf71f3433d48918dea2242454cc710c5231e46498c8f115122ce4598cf2919f324c59688e10fb91b4648d88cf0da125f663e897d119126465a188c2889323940778ad686e702341b940cd91ca1124066851b007a27824bfca2313d525ce1398929876624a2035c183009601aa4afc69516862c7a3a6cc150e99163619580af05f628dc51881910b19255e47b8ab5132911be19d89890d3e24f21f5cc170c150dbe0fe846e85ef08c418882f684d709ac1f5436b91ea0dac4af836e85ef107417b425f84be23c2404c5a50eb623a23e3c0d90f8d0a4e1d9805506560a4a2d9c021004608a419588d8829f053c2d988ea8c27185440485150c251d86474814307221d82419cd13106634521c5c3910715251e47b852113d12516506862b11e123e647b870b11f1250649086e28cc3135c3228660858723cc4fd8b4905860aea49fc1a7170a2bd22e7cb070b9d24e63688921984230a2488c27712aa09ca12ec8f111b6097232ac4b314dd11ce30a81c10c21117e472830d0ab106a600b801510622e22020c45f0081069e23982590caa251c30140c5834e06a406247a799d631f438b89d11a0231e45968b2f13be344c68a88790f4e22c44594439887223aa15ac8270ede132425382b4921f0cac47584250af523162d288ee9187159440886b6916727145468c8e911b096441583cc9113230446148378f061e021a2c345041620da33dc8970dea255a15ac8f3114e19ea099c11102650ac615882b508dd21c650d8b9290d307a42b748638c062ac241fc6930f0e19da408cb5715610c1e18386ce800f071c00347e596c22a1a1e6c3cd04b219544a3891c8b9f1a9c5888655170a2bd448e4443888623ca1bbc60d15662bd42e7837715e5110e34988a71332110a3b5c6a70d0a1d9e54185cd14d91ba636986e88a7b1f3429e4759911222321a0c6a706811b4662286d08dd731143ac46e3988a1baa32bc6570dc51d8e32b8c2e8917122c371474d891630ba236cb7908d91ade5bc8a8a888b11145a740b181622d3a30cc0b116a1002e058800a86630cc430c461b8662186a306c331169911ce239860c8d0b11cc35b43cd879a183224cc30d0931145e342833a87c300541f0420184022392286c8710a2d052e35e850c8227052c089474984722e42399c97311d50ade15b88ea859f08a416746278c4e23c238fc99111dd1b1e38f88f68d73228c431469d8dee283a2b3c56711e104de09b88ea8d0f1aec343468b83261cca111c22311d919d6379868a8c7b1ec44c4878088f72e0c23986b701622a0c30b88ab0d8e19d421d8a1b0d3a11ec198873715e90f1635c8703078915b656f8a8288f72c244758a83115611ea15fcb83161211144768b570ada25fc21d82bf0c791cbe584844515a219d45c1843b143623b4490869c8e3b1c343f246e98daa2dac21d463d8c7a286a353c3cd0d6d1a765a88b4d130d1a564768b570c4a2dd233ac00b16a21b5231ecb5116ca1c7230bca8311560d02302c4c7019d174e47785cd8cca03e22b9c4451686002c5a786d48adb2d5c476800b0dae1b543128b43169d07162d28b4683670fcc0e281b289671734259451b91ca112451f80c88a3308e451b4517886e0ed447581751282145a28ac8eb03b6049c59f407380e6239427184dd016e18f420288cb0e160cac4798501143223c2280c22915d1085e10b867c83e702341fc84cc82c729340b1816f067101ce3ed88b30c7a16e40f9852111220fec2d288e900e6232c0278a4d11e613345bf84ef136e25a429b83c511e113360cd893e8967299446242f985fa0f5c17c419f84621332039c07311e6185c47640838e422a32039c08300e60d1c05b823d136e2042041c8ed0c2e0d1c04184f1033e003400982a91166020c47685e90e0a25140fd8a84833f067c202408380e602dc43f4073916602dc1ec83d7078201cc270807d0b4a23a425988f3150a020c18682bb025213543ed85b90a01143611e8b388a1319d447845018a42013a26ac98d0396046c19e84b9898e2e2a259c61711d901ce03985a511d101ce3ed83c107ae0f6445980b700e61f6c1a3804f0e161012039c08103962af448b811d0396020457888f110ae14644798073061a00a2219c08d127d10ae478846f0c7207ec49c426b8d5a2752063c0c71559045e0fd86930c09044e08b811f06a2044a0cfc19f0a4209aa1f6c4bf0f621d221f5cc5d0d5a24421f0c8e50d2e2c62100c8f108b2080428a43df91da176433284b2878f29dc47243af9a26345441a838316362c74267876b064223a42e9837790ee23aa199c255107d0c9638788f685ff2b3461086a685c7023448b42cf862227e212bc333075e0dda106cb8f11e506f64798b8f156905be50e8b4480cf019c11e816f11e223b41ec85eb121e258c479416f8d2a1c341718a83079a1adc058800b07c2019c11e83d906562c5c47785eb1016239457c8acf16a21b5434a8555017623b42b689871706286c23f800f0cae1b8c43486eb11d22a54475887700aa2adc5848b5715ea29ac49981911842) (q (ReplayFast.packedGroup 6 0x100e09f812512950e9e2d288e887270e4c20e82b4872719c42d288e9022e07141d6823911da19e445380af06560154201844f11da100c19580af0ce2169447481171012071411c8679114e0d0c42d83a7072623c43278b8912ba129c19580af04721af4424851914622bdc12a83750931129e33b868d0eba129c2b1858c8d1b163c4258254889f23d445e8aef0c421ae4478864f12ba215c3f8881b0ad2163c346866b089e13143e4849f15fd1ae64048a7906a2150233cc8f7116e2272338c8ed11e6100e11c830d0a32237459a42578806076412b43a1905a20cc1d0837a8cb705e427c812703b6231a305cc6518e21e9a1cfc8f318b631941cf45fb829a0e9227bc22910c913864768b570c4a1f920fcc8f1061207e213ec24504f90a4e2eb8229065623cc14984a9114e172c27b80b709c20c4c2dc890b098a272a2ebc3090542192411480f506560ecc1498b3b0a7204944768aa709be13de43a83b300aa19242f8853903b6051420281250aa2000451b44f589ee13d42b345c394c61fba0eac5d90cca07522d4c29704e507f643d85d703f9157649086ea8113008400f801911ca02bc04445279532157454b414996ae23b455182630dc2298c0f081488957215c0ff40c591ca02bc01d831111ee068c3e180c50ea20f9a035c49100d60cf2244c8310cb512061d58a6e88d7239418881f709551106377854887bf200430943db96de18b45b643c38046008450a43ab834a07744a241e783c6079c4a242f78032006c50a404f809e0ad647b85e30755089660a89ff181507fe41f88f083fb28440c541ed95662e0c4c941e99816229430586ea837b23cc0cd82a90379015e55b852701b9013e3a981ed11da015c3328441009e17ac47281e911e621fc05b84bf0bf507a647680570cca11041ef848911e216e402785eb001211ac25d88bd097e273c55b868d14462b1c1e1877103d21b7c30e86f683db015c22083df091223c442b87cb11ca07b40fe88f3047223720fec8f1114e0bdc3e041ed891223c40f7805711da110427687cb0d7a19942dc8b6903da0e8c43784bf0c7a1e0c59841ef8f1a1ae20a4c0fb12e1015e24488f110ae110447685b90f96013c47280570292015c24488e503fe25ac47941498a32221c18682af07b619b44798499130a1fac112859880af12244788857088223b42dc87cb11ca052402788ed11ca122447884410b721f2c2f5805703fe220447988bd155a0d1c277878b0ce201dc29c4149865602bc17d88f3114e1a4c0fe88bd0cf207bc0f485c314fa27ac0a4886f0f2a1ffc24082af0f7226ec15a85a90db517862768b76891323b422088e508a20e2c2f088f28447088c3d2447d98e224e46328c7d11521222220c04f11ca1d6c47a81a9156910464ef8d530e3107fe47886bd10ae15bc0f487870fc2110423e84110b4a10fa027c8e5009e23c40ff84508ea7169447445e1829a0e920ffc5e111da1d4c0ff814d07491d4e47688e5009e23c43a981fe8f7b031426583e88ea723d40a687528e6f2acc306860915ea1cdc58447538de208cc195854108620dd410789ed0a4610121d2c9b7074917862d288e88a13324c4a289a087170a84167436f91e60a84472831d1316023444a88e50d2e2bc2191c3a906860e2a0ffc04f11e623c415088e504522c3a027c3230bc21a4c42b88e503fa178402788f506461ef447241fd83fa07fc228832b015e0dbc284823d0c9d11ae23589ce8db71e943a94679914e1f2c36d88150ede19e43d284c88f7b229c3e587df15c615a40f686db898a261419582fa8647178402781ed0db623d435e85b901a220543de83228bc3202c2f0885711ca1af447982a1061a0b3c1b781fb06e5202e47288f310fe02ba2f0c8f30bc2239443f80ae8bc3013c47a81ed0b722ab44c484ef0645125e47688bd097a206430943238bc223d43e588570cda23b45268497067d0bde0fe81ff0d261b6c4048323069e0d4453d869705ee1ffc284432394f2215c33583228db71a4c3c381ff03fa215c35e86da8fd707f40ff869314f21424191c3230a31158e3c385628c4323b42ec84b70c4211ca3ccc5d90b7227523c5c4bd054e17dc309436f83fe0dba027c04f11d917763e985dc8def177c4f54679893e1bdc33c404f9016013c472878b0f321f543f5832b015e0ab44c58a729017169447447eb829a10123ccc7d70faa1e64057880b059e21fc3ff89eb03d216b42628a468f33215c35e814d06760b3c434404f809e2654479478b91ca2b5c453869315c626ac08e88e90f160ab415581410eb6132c3a887988f17239456b88a710ae1a4c5718569015e202c167878b10fe1ffc55583328f17229c34982550f0e1bc43f087eb0f152aae55589ea95af013c4ca88f2809f22dc3e9804f0e1a1c2c202438b82860e2a567c233099529d60688a74959b1e3c3ff4abd85fe3192446cb1111192ade47688bd0f752ab63e581ed08dd25f648d8d5312f916d62dc85b4955707a42624a8b847210ba02fc32b106202e402f4a8598ba246a53bc2630dd5017e02f80e494cb1a5c43f4a4d91da22f42b0c0dd16ba12f42b04a3f8f1e1af431e495386c2282a370c26315461b844a9490f8472243a51bc7430cb21092280c32b0a010eee07a8aa6865f100c19783ba943b23d445e853f0d3e1a8435181270a19283e1848229137d) (ReplayFast.packedGroup 6 0x22f42ec81450b76101431084c5093e12f406e86130c4618742ef892313c5032e0a689ec818b08f422888f10d82288c262849f04da108c51a408991da16e41d388f30112031406584ed0d7a1dec4f681d511e2176c01d80af0945032e15a88f30542031411e8b38818b022402783930b72024406588ed0b76176425f86650ee200243d884ed0bc218f4412864b0bee2c3440c840505be0312065c0af074e013c04482b511e623b42ec88bd0d4a049c150830d167222e428680db011a032a062c69f082d02463e5885110da213a044c2b511e60a841d380af0112052c46988f0811329b434283a710ee185c12c86190d2a23cc05788ab150631744768b5708f616c42d28b830e6e2c2457a8a1b1326298c11286570ec6250449c808911a623c2044c393009e1f2c15a83a711e6015404885b106560224057830d18ba23b42dc88bd1a4a29f46108aa3076a05142dd8c2918ca18843cc8c7f12e2354c38b88cf018a0bc42378afb097a0a3c32d40c59842317464d845113be302c2468a6f04d627144444091815e0ad4150830d11da16e42ec87cb10fe27e41c588b911e20e8c1da886f078a07bc2dd8969080a262424b87a9106d013e02780f911ea0e9c15a88ed0bb202444ad8397052623c434984430d16052c2dc88f10f3a229c3f18485098a132458a409191da024447881a28123013c05788f5056a110c097887e809f03e402788f10d26215c45388ed0bb2031425d8665012216ec2d6822301ee288c2b48ae281ef16e4262879e818b0e4c07c88ed0bba354c5368685001618945ab86d7009e302c3148d01074e21dc6928a830c2e22ac12c86190d2a1b7407b8b830e6e286c4c9848b182a1d8c4a08091061a0b6c62d8c9b13c21c246108c2918e231f4649839f13be098c24682f707560c8439388c91a3a342c675897481230ad407b895b018a03e402788f10d26215c1d38a350de21e1c35e88af012103de06283a711ea0ad407b832b01f2013c47880c500aa23b447a83b30de20534138820f0b7216ec57f40f786561d6c281898b0995031607c88ed0bb2013c478885711ea0ecc1d382b5047a25540a285b90b6216ec26280c5097619942d68aff0446083c07b803d0fea066402a40f7914e08f447888570d26088c3cf88f513161d5c41840c594da1a1400588ed0c4a2d5c36b804f18160e4c2d285b115a2186434a86dd074e21dc57a8b090c062acc270848b16c203e40a28955047a17746a988f110ae23d41d986291a4a2a0c45580af00aa16f41b48a4b182a1d8c4a080c505e20b5c5c18c9b14c607a4452818f006a00f448a87f501ee0a5c591820904e5063e384818f015e15620c7cc5b18ca31fc1cf40c594da1a1400588ed0c4a2d5c36b804f18160e4c2d285b115a2186434a86dd074e21dc57a8b090c062acc270848b16c22a0c45585bd149630543b18941015e255411e80f90bba354c47888570c520ad46928b8314c607a44528709018a302c60a803d0ade326c17d8c5b08f903160c782d90189063e07c88ed074e1d6c15a80af0bba063c47a419986d209cc5278296812302bc4788693114e024405785588123156c0e5809081ef03bc45640c5982a21fc62d8c9b08f9013e05788ed018a0e9c14184ed03aa19940a284bf00aa1ec4114803b062223d41d98a3b033203dc02782e5170e0da446c4283856a1142062c0f911da177411488f5074e1d6c15a80af065601540d184150836144414082830d9e100406241a381f20ad4228814d0de208a447a83b3074e1d6c2a0837513da27f410785230809016602c822904b5063e4c581a30f7904b62a5870881f323d447980f9025a23b4097c3a7015e173426f85d909c60ecc15a832b00aa265c2eb868b0b5a23c43c786bd09be176427185b913120cec28b8acb0ace24f422c874707bd04b64768b87025e03e42768055031e0e9c0ea82b511ea0ecc3ad88f305420c34057832b01121cd459181a9041204444b9812d02560dac15e8125126904be4bd82b501f204bc1a6828911ea06a402a83b3074e1d6c479828b0b6e0e9a145c36906dd0a2602a832b015e23d41d988f30542082457d811104e60bc40968289051604ac12b8583124a10041fa86ce825f23d40d483a701f20e4c15a875b11e6015419583b3025e23c435e85c1028a0da4148836f81120c343a184c708060f8419c429191e60a84186811106e504be1d382b506de23d207cc0af07260ad45c184a70fa6354c3eb87d518ba0e9c43b8d2511da1dac14884eb0b760e5c402890503aa063c2d68af50e5e03e4584834709321864559869509c2264c32b854b11e623d41d98c9b05423174680805501121cd459189a7044a0da44d18209024a24e43cd8c71025e0daa148c8ed0bb20ad447988f50766129c3eb87d505420a44324890b0a7210140928347134d0a46476862516ae0e4c15a88f310fe1dac00586d717061404605852b05422ce411a88ab1506106c20a88f5074e1d6c25387d31aa60d3464d830d18ba21dc6928a6d0c2e096430c87370d2a13844c9848b13c230542a58c211852023455a80cb0c161eb40798290894f23d41d983a70eb60ad447982a1061a02bc1958055167208d43a4814506d2262c0e58373011a2bf408884b9164503e657a8ad1079a069c33180f91505126648e87670c0503e607c8a6c889f2afc2dc85bb0a41))))) (q (q (q (ReplayFast.packedGroup 6 0x30545418c7118ba23cc47a858919fe23c453588e5184230a40a4844718ca1ab435582df13de039c51c8cf31a3a160c2c5854f08e2020c06345cd91ea1f2c38286910d7a1e0444987af0f52134429f886d0a69170609387328b7b23ac08a88fd041e1d3c5128127073618d22bcc62d10d5125e476865d152215e42448611010a18b449d404b809623aa1b3c0b90bd90c9e5418b4314d6239424b88c3064e287a102c36f040a0d9a1b7cc0b11e227841b78366858323c4479879d0d26215c3f1867709920b044b685c882f323c43ce87d50fae0cec5118b5a8097060c02581788b6b33cc2c1458d8a0a23ba2c1c8f519fe1624442421f843e148418b418b8946062a241cc7905be27bc24140838dde128c04145818a520ce22b4c4d716ed158e4c58ace800f27ec00344e18be61c3422643db94d223b2193c3db0c110c06193830081fb2a0c5358685168602c44728b1f16ea03f406283db87b62a4a25ac4b509ed11d6476868708ea143a0f3cc211816001460a8c2915062d0c53580bd03ce03ec30d41e7968629ac0d38b4b16c2302c47888e5079a098c30d81e709c1156e4e0833c8ab30154218892d15d515262d288e8893306a4150823914a911964718741028a26c2044cb4315e6069c5a588e90112119424c451f851a24ea25dc22904662bda24cca1f11f62d0c4618a1f0a3e07f223ac72509410b262dd85b48317302c4788c21190a321c47082c90ed212ea041cc0b11e230845a186ef190a321c47082c90ed2062c4b8808308e9120e51c8d1d01ce191a1e6cc210d6e21f405e40fd8d0a2d0c0588b1f16ea120c062400596862a0c1e68b4b16c229ac24c8a1f0d6e001442f80fd0c35150e47686e50b1e18bc25b877089330f345a58a6b11ca2d8450f86b707b61262111cc85190e285c3cd82cd02e60edc111452381620a420b2c1cf0c9a0592259ca831686302c60a8c2903d215743d984b304c62a6454b839d135a2512276c7ef04c612cc27687b2888f2a0c22344b39816305461484b28a3312f412c430186060c0228bc32b0cb2153227ec5eb0d4912ce25988a4888f077c22344b384c626642594447968629ac4728a6f088e079c1ce8721158513b61ce81e70bdd13864b881e10bdd111e5a18a6f07860bdc50a885f088d136648d86d107860bdc42f8a1e888f03ec22344bb831625c432a44b994ce250431588cc83bf2d0c53586031562077c47243a791ea33fc1d3449381a2124a236c81108d911f607e84b283bf16040ef847c894f1f3448c44a381fa149c54843a39a3a16241d1449f85f61cb42c48d00893317bc30d43df87be2a4224bc8c3143e1824241c0fd10bd020e1ed808289031cb42a4447d968611745b984b288f72d5c5b088ed143e12bc461446f8d0a24fa220c04f11dd108e54188ab0111105e40b8a2a86830a0c22b430785f633cc138830706810cc651c8d2506610c8651c8d1d0d5e1c244e389d119e60c84683854287270e4c0d344119a4a1aba201c6a915490d16138834486df3214470836e8717162c1c543ff99d621ca1c5c26d07150e9e51c8589074d0fd642588450d010b16162826a87c31cb422043df89021aaa1a2c45715820d121d5c6ab065d0e9e39383308747340447a8d1d1a3e344c68a88791a0e0e14459439f87660da21c9c82b16f90e3e1358456831b06340018188871709ac238437385ae31e44e882df06e504ee09d82a713d90df663c83ab154903161e6882b01890dce39389df15010dbe4f08c1505ae30a44e8872704e211c413586af1a3a28e44ef8817057a321c63c87690fb90d9e37d881713a21042198c2711a3a0cc423842c5858a1aba1a2c98f04d50d0668e845706631abc13542c59a3a33cc1724189990a321c3cd82cd058a0622152c48719220a92197cc8f09050c864608728860f230468642fb92ea1ca2172c9751a190b7e63f8c9485af31f438a42bd98fa3252005c00b0dad0a4e36986d68523002c36a428b8da61b52144cd510e610a0e6a8860084e3354c398426d9aa61ad2135cd530c010966047837c844b1f5450e4223937223aa0eac92f060d058e1fd889702c5068e26c8a3e831f28cc19d414d8b7223ba054c06300d202a2099c49911dd04be20d832e82270dcc47940f98b7223ba07bc34511e9037633088ee81b7066c08940cb8b6223ba044c089066103061c783fe8113069c306405791da22f402b404f809e022406080cb11da172c1d240cb8182022402788ed0b72172c06582b508a1032e47888571446175428740c18112030406d80cb11d9036e060823d056a23cc1508b38819716e426f89ec8183022402787cb019623c42dc85bb01821b3447640c1815e0ad4479887f07260ad420d80890196013c47885b901b60e9c0a28a7d076a16c447982a1061a23b445e832b00aa23b41cb8637132e076c32d80e9024206040c280c10265036e27d84fd0ace242a065c0af0112032c27180db0112192447685d916ed036e479830d04520e9c01d804f0112032c06d825f0b6223b40448393056a013c02a832b09c61f2c1d385d9117a0a4c26f8637028a10140ed81210e061a7c1da83670d41036e3e585b90b761b3447640cb856a1142062c34104b1022604488ed0b720ad406d80cb0189036e044804f11da17ec02a8393009e02441d382b508a223c453e83b510de23c433a88ed0b72) (q (ReplayFast.packedGroup 6 0x20c42948296842b2b9c16f41dd91da302c47882150cb228e41728d0119e6203412a8a8d03ba125a12ac9c718e231e210ac49f04e2115c13586af1a3a0e8c6898d1510f21ab441a83830d521472109cc0b034e2d2c30188c3182a1a140588b1f14361d8c5ab8b6115620f342ae8c6505be148c295848b1282055c4ef848d184223b447882131a26345443c88351162200c1c186a908f22a3451c8487138e0f82109cc0b034e2d2c30188c3182a1a140588b1f14361d8c5ab8b6115620f342ae8c6505be148c295848b1282055c4ef848d184223b447880ed05f6321464388e104e21da43b2840d12e231c410941b994d61a145a185231816009c5c1852b0162239447688ef09ae169457a81a7163e286c2458b4b0b1a21dc5848603118630543b1894116ae2ac45b086650766262c20e8d25082a106c1fc88f1047a1af435d86c119360f3439284050aba16dc42080dd0c7e0d1c2e586730ca63174632832b00aa06a432c8c71073e2bec2448c790f360cf416f8a2b011624ec0dc8ceb074203b2109c45708f20a94162418b8b9610120abcc7105ad03b638489c713a20c1a013c8e50b1a23bc01388ed01da055c10981a90315084e47785b111d5062e4c588f311e2215c2e58179040a25e40c58041055a132c41881410099081647985cb11e216e4511418b91e223cc349885707d20fec12a82c11541055e47985e912c503b601388e511de163406588eb1316165c15083f90b7216ec47881a90cb21554566805511da26542f487d310ae22dc53f8521112603b44188347010a17b4202893b09821a24341861304061a642bc40ed91da22dc47881a90cb215545668055065617a413288570c7629544fe851113661e0410787af07021b9450488bf0c7212f412c868f08b2184c2bc893a804f009c47640bd94560f7c4f7407991e201e4360847480f323c442b807880a716ec31e4049984223d42c48cff09b20f3440b8052804f23bc472802711e6172c47888f50d0e1012013c18b0fa20a8402488f511e2215c477858d11ca02f411e88b9004e2b3403c8a6b0d0a2d0c2918c0b0b1a03b45c1852b016223d4477818b02ae08442d88b0907262c7c50d848b18ba152c0248c7118422d2c6928c9b10ee162467f821315ea180c4c88ceb06dd01e64bc845308e9009e05c80e1004e01e428640bd981623d447788f10316055c1088c210b1a03b45c18a6b0d0a2d0c05885b116120e4c58f8a1b144e148c295848b169601246928c9b054221dc195858919fe23945168ceb18e2084c57a86031322305425c8c29040a157405e8b571561084e47284d711e2116c326856716ee1a2c3924211865608e413d415791de23c447a86bd11ca1e3c02484d70f620f143c08707080903b647785b111d5014e4ef8c65147231e468e89c70b6a0e2a024cc71031623942c688ef04c6014c0248c9b181623d46108b8314d61a145a180b10b622c241c98b1f1436289c291852b0916349443b858919fe33ac0768b4314d61a145848393169621dc1938b5716c103b625c820506de12cc62e8af501cf167c076404991e223d43e585b1117a015419588570f1e138c35e888116d20f142dc809110de16ec20287251312143c1a384bd0f020c5c12c88f30f520fe43e8893b0c2618b431981bf03862d6431f85390a2a01e44eb883110260122029c8f5117a29ac3428b430a46302c2c68263170614ac43b8a830656062c3e5858919fe23bc05888e504720eb45778ceb0afe2c241c98b4b163e286c2458c7101ce23d43e588bd04720eb4577857f16ba015419588f110ae1e3c35e852d0a8a0fd447e811504720cac02a8545075a050c47a87cb054214bc3e8835107120d3c4df80530cb20844181890f042608540ec829d0816101c0ab829b050e21142de43f591e61a4c37881ff136a163a073cc9b04f623cc62d86290b4a152c37d8af513a2180c393899113c2205c4ef8a391a3a0e2c2c18cf3138e31e46328c2101cd09ee3e88b950a99098e47785b111d5062e6388c0b14d61a145a18523016223d447888ef07ea16c44758b0907262c7c36e8b4b0b1a21dc6108d250cf623cc1fc8c5d0bd222d403988e504ca1f2c2c48cff17062be44d98a1b15ea122c51386030a9615944c884d9182a30a42388c9b03161d0400484bf0b7216ec49585211126286438d840504c60964632891718f233ac16f89df064209ec546882110da297a0c5c8e511e223bc47a80730bd20fd42c685b111d626cc2388c9b0cf631746058a6b0d0a2d0c29180b116120e4c58f86dd1706286c245854b18e23084513887716962be457a86030aca136416b89911a4a23cc2c48cff150633ac4e8872701ce319463c848305be1aac4ef818b0641039e6058c1518522d0c53584ed11c9020e5418c211816305461488f114d623945ab8149088e319435686ab05be27bc073848d1582020c240447184ca1e3c35e8b690e0a024443787810f5214f21fac8ef0b1a0fd447288f101bd0fd6638823911de23d433d88f3054231742f4807311ca23c4132858919fe16346058a6b0d0a2d0c29180b10656032c51688eb161221dc1d68aef072633ac5c18af913662d2c58f852b14362bd424586030a9626444f082d70b9a326c4e88727018d037e2ba823911ea19ec47988b50656032c2a688eb01c2037c1d68aef0b820fd2063cb571816) (ReplayFast.packedGroup 6 0x15445a081a90cb2109407480e51646082457d8111122220c409a812b00ba0fc415c400b91ca0014478850511e623b454a88eb10ae0a840058c9b028a1af426f80f90b7610142d685770d1224dc47a88bf041e262c12a400b970631c4472800511e2141443b8a6b0d0a23b44798857010621d4584839300aa169457a8133156618644af832b150630843128b57001617641fc864918ba302c2958a1b0916289c2a58993182a30a40a48c6518f2038c67f8d01132a262c1d981a90b721964076805709ba242c5118689117e16dc0cc835d0bea0f9a076c3b3082a106c43a805511e6349462e86370a72076c2db8123084a15445a08a15030a06344d1891b19d6105c07640e398f23174476862514d61a145ab800b181614ac30c895f1436122c2a588e510ea2c2469288f102662acc4c989e105ae08544ef848d0096321464388e109461da44b88a630f5629bc39381b30689020e1cb88e48097271c560872d04e2115c13586af19d60e8a013c8f519fe16241b9400581c623bc00288f3004e2394478804b0b1a256c04188f50b7616e428788ec81c723bc2d888ea8107262c14388f111da172c04186bb0809020e47685b904c9012e47981790b9623b2002c0e311ca009c02587d511de1f2c47a83f9069a1f4c1f388ed0b4a2bd4680841d1a4a2e0c47888570b1a16dc2d885bb108e10144758b090e4a0d1c2e584bd10ee262c62e8a6b0d0a2d0c2918c0b0a5602c40d38b1f1436122c5ab8005182a1d8c4a088ed1506077c0f481571062074c1d9805508e60cac63888f111ca06a4505827501060ce41078363193601343a584f30f1e010410d82b10442204a071c04b0f9623d41fc834d0fa60f9c47684bf11de199447287d50fae242c0e988f10b1a16dc2d885bb080a1c940d184090c2a165447580270836256c2c680e283671ab452c404b9816009c20e88ef11e2012c47a8c21170629ac3428b43016216c44758b0907262c7c50d8a270a4614ac2458b4b0b1a21dc67f8d2511ca23b45ab8b61036617a446280730cf62bd44d98c5d0c0611c42a584d911862ac464d8157079a31940dc821513be23b447785e900e623c42c483f9097e1d0440e84a10b76148450c840504b2245c6758a8d064231c463c41b998e2020a0d9cb43004e23c420e88ef009623d42d888eb14d61a14584839316962d5c5b08c0b18422e0c0588b1f1436289c291852b0916163443b8cff1a4a06cc5a1802711e21074477804b11ea16c44758a6b0d0a2c241c98b4b16ae2d846058c21170602c458f8a1b144e148c295848b0b1a21dc2c48cff1a4a23943ec80790b4a326c62e8af50a961364301815715620f34632821513be1234393827108ae09ac3578d1d19d628e20d9c327097206cc35e86c1193623b461088f114d623942d285b915ea143c2598c5d02ae01d20d9ca6b0d0a2d0c2918c0b0a5602c4478885711ea16c44758b0907262c7c50d848b1842289c5a58b5716c20c9c25c805511da22f467f8d2511ca169442785b915ea0ed42dd850f096631740ab807519361e3c27189890f020bc42bb85250f6e179c5ae831701fb163c5b1881280eb23b4638808280970a1c47588e511e2009c20e88ed050e2c245ab8a6b0d0a2d0c2918c0b170614ac69288ef12b60fe4058858d10ee262c1d9839316962c7c5b08a1b091601d42f488b712c631742a5804b11da23bc03a85e9050e19941ed802711de23942c685e90cca051425f88b70ae223c42ba84d70e82106c4ad80e280970c9c195805513c2055c07e823d0d7a1aec36089fd15f6326c13d8c7115ea020c680875500e605142dc8405073e012c29084bd04b20cf40d9861281fb06a432c8055065623b445b85e9076623c442b85b90b6e16ec29080fd11e21a243ba8263117d03f6202890b068e12f412c88310912184c07e893a8367070c49d40fd95f6290a071c3b3131601544a581a913ba038c1b3883106722a9c0268b4902aa06ca03ac28714d61a145a185231816009c5c1852b16ae06e407e8a1b0916163443b8b0907262d2c5b08327182a1d8c4a0805506560ecc476841d1a4a23bc4ad83f911e223946108075047a1af435d89fd193631c40ee8d010bea0d6c25641dd84f62bd42598157010631742e5840480eb16344c581b90352196402a832b076623b401388ef083a256c1fc88f110ae23942d2884f0b722bd42db85bb073e09940ee8c9b0f1e0b6c27189890f020bc457d87b7127a1c9420282a7068e023c244893b00ea0aea0eecb57004e2e0c0f388ed1612163443b8c211816111c6338a6b0d0a2d0c291852b01fa286c245839316962d841938c150ec625042598055073e262c541841d1a4a23bc1fc8c5d0d5a33ac10a815713be123443b8b57168629ac3018ab10352308447688e503ba084c25b84a30a4e237c07642878b6223ba13dc5a511dd09962dd85b711e2215c34985cb098a22fc41c8263841e09520dcc8ef0b62009c47288f111de215c20e81b90b7616e40d18c9b0b1a16dc42788ed1316256c1318c5d0d26172c26288bf1072083c12a426394d61a145a185231816009c5c1852b016223b447785a515ea069c58f8a1b09162d2c2c688771612180c4618c150ec625045ab8b6115620f342ae8157184212fc4c5841d1a4a0fe4632805503520e7c10a89df091a33ac0ee4255876601544fe839f1222))) (q (ReplayFast.packedGroup 6 0xe3a020c99110ee0222016c87710c5002654a88eb11ca23bc00488f10f1e00142f588570d7a1524029800911de152447886bd11ca215c47584e30f1e001402489490336067441883b3009a06a41958055156a19640a0848915f614441de8759164601043138b130a760a540eb81fb005a256c16d806e805b066c0d48659076604bc0ce8831129200b4150830107ba0c2c045890105960ae2029c8f5160a1f2c0cd819d11da22f419580551062220413a8aef16ba014c25b861304361d2a029c0fd11e101362dc805280932cd44764009952a0022016c19b033a20c4478885711e623b402a81a9028208141098ab4804f06a40534009800a2d5c4768a6b0d0a2d0c2918c0b170614ac64d88ef016217ac47288eb16120e4c5a58b1f16c22dec24580491a4a00b447a8cff1842289c0708c0b11d629ac3428b09072600141088b4301622c7c5bd88ef009200b447a8c21144e23b46928523170614ac2458b5716962d8464d88e5009a0f6406388770b4a2bd40078603182a12e455883cd0aba002403c844718e2319c013400991de0124478802d11ea29ac3428b430a46302c5c1852b11d62c241c98005042202c458f8b7b0916308451388e50bd623b402685a5001e12e460a8b5716962d84063887715ea180c55883cd0aba055c1ec88bd0b1233fc6928c9b18ba319403a821509ae199406e8b7700122d7c4ef8653091a1c9c138845704d61abc68e8ac10366039461a8543186d0396537845d0e422a3463880de81c323cc62d862900f2039c2a584d911d22bd4384887703ce111c63286ad1142277c24688cb0095031e2d288e8809b0014108819b11de0124478802d11ea0674418851705420cac4728a2d081e23ac6058a6b0d0a2c241c98b4301622c7c5bd8c21144e23b46928523170614ac2458b5716962d8464d85a511d22bd400788770c06305425c8ab1079a157402680c718ba01e42238c7118ce009a063c8e5000a23bc10888ed11d60124016819b033a23c447a8831081e145c150832b145a013453586851686148c6058b830a562c241c980b1163e2dec2458c21144e169400784b9182a2d5c5a58b6115ea180c474887715620f342ae815712660c2c4f88055117a33fc6928c9b00ea13f40708145024e05ec21c818503060edc0c48c7101bd009e6758026809b23c447a88570b76000402a832b117a019c52485b9076a101409a852115de09d425e8b5d01da204a016c8eb000a0844476819d033623bc47888e5106200b4479879d03522ad42d288e90282013402080e4805b302c4758a6b0d0a2c241c9800504222d0c0588b1f16f6308451383b30336067441880491a4a148c5c1852b09162d5c5a58b6111da252464d88ef11ca0a8406383d9083610544fe81a9065601541048c71156a19645538511063e06ec50f84b90b4a23a457a88770282180c558839f005a01341e6879b067a010404580e518ba037c3aa894b058605640aa85c681cb172c2dc81b881bf27840ab8c6501c9031e00282110336067441888eb0352145a024c211083a29ac3428b430a46302c5c1852b11d62c241c980b1163e2dec2458b5716962d8464d88ef043e23d467f85891842289c1318c0b11d629ac3428b09072600141088b4301622c7c5bd88ef033616bc10f8c21144e23b447a88bd0b1233fc1d6841d0a462e0c295848b16ae2d2c5b08c9b0bd6239415080550a2e2bbc499834f061631c42d288e915ea003c43b81431516180c60a84b919d62ac45ae838d18520f340c686eb102e1bec4ef847714720bec68e804900f2111c6338c7904a901260028211033610742d7851711de087c4758c7114d61a145a1852318162e0c2958b09072602c458f8b7b0916308451388ed11ea22f415088e5075a2bbc1a785a5001e12e402a8933061623a40a18b5d15160e340c686fb19d62d5c5a58b6115ea180c43b8ab1079a305461486eb102e11dc2c48c9b13be0bec4788c5d018e037c024426391e6316c31485a50a9613644748af50e1221dc3018ceb156227441e6872718ca22844ef8a391a3a18a447a800516ae23b45c18c9b11de17ac60588e500f2111c3568255938e33cc2c189630715087e108841d000a16bc47588ed033623bc47888e50b4a23a40a18857043e084420e8005033623ac24c421f91e601540d48af7040a084e32c8758842323dc47688ef13d21c2c5cb8404830f23dc0c3844c8403083c48f41e991da077647b81dd11ee22dc27088f90809077648387e70e3a1012002c00511ee23bc47687d311f22e5c20241d9894e23da0e1ca8303bd06e64bf88f083332e5c47c8404831b23ac6428c87142e2a34166817303ae07644804187934a109a09ac21f067504ae54184cf08f9049647a85b911da17642b0411191d623b42ec88bd0b321eec0c381db056d03b6478868f0f4622fa005c899089d001600288ed0016024e4788693114e23943ce84a911de192404984850402132439c85b90989020e6108c0b11e229ac4728993182a278461481570292274463283a7042a277a005c0050016020c477400b91da23c400588f3083a001447288ef01da265447a87cb0b721a2c36640ed801623cc20e82108017002c47740e5902e31e44ef848d0095002e002800b010716ec2dc85210fa622644b288ec80bb0ecc0978055065616c42db88f3054214e431f812503b6) (q (ReplayFast.packedGroup 6 0xa8418484550b660cac114805316762a9c31b84670a7101fe03f85b111dd01fe03f88e90b4a23ba03fc8f511d6017c4c5800707f2001420a841b046606a41d98055065608a455a833904ea021428f406f868e12f438385e7067209645a2400791de001c025c5a511d1001e47780070b6223aa003c8f500be001c0378005035212ec476813f044e0dd4114832b0096239432485d911e612a431f87cf016e1bcc520807591e6229c4e5406f809623b42d888eb11ea0cac02a8145073e001422a88e50b6223ac218820b0ba61c7c0ed82270cb21562025ca9511de012c47a88eb00be262c0038005064606a41198d2509762ad467580a680971694474400791de01bc47288f511da017c00388750ba623cc002845511d616cc029862918e2316c610862b057e1b9c2a586fb170629ac3428b090726186434a8a1b10ee256c20d8415150601d447788a7090a110c6068a271236205c0258993156604cc304809915ea17bc1a682b28097239432488f30952017c3148c5b1a02229c2428443101e319463c8a2b091a012464d841d1a4a012a037c5a511d1014e47583b30e3e051417981db084a2c8a024c8f311ca1e2437884e309b6130a003ca9500be23cc47688ef00ee29ac3428b4301622e0c3148c71000a18ac6108c5b1a0223d44758b09076601541c98b1f0dd2286c373854b0df6001c4b083d306920d2c1e88d2519d6029c64d832b045227f44e88511154e0d5c1288d13181a1c9c513897c800f23cc002805f11da23bc03b88f5015a23cc3148c7118b63084002862b168629ac34280b1170623ac58483930dd21b9c2a586fb163e286c5a5805f11da23bc03b88e50f1214b437888e915ea0cac43b860311862d5c506881700de319463c8093033a23d4475800508620824474805500be23cc3148d011456123403f83f307ee33ac51c80491a4a08ac20c8545000e014a03fc8e911d6017c68088f5000a02ec4758431041223a402a822b0832104c2a28053051a01fc49d40bb9a4a01246758a38815b105420d895b0132169447440a791e618a46388c5b184200143158b4314d61a140588b8311d62c241c986e90dce152c37d8b1f14362d2c47688ef00ee340447287890a5a1bc404988e915ea21dc30188c316ae2834037881718ca11dc63c8a2b1472012204cc8eb00aa0cac1148511035216cc1d9898b046619645538339156a09a4122824f049a09443d688d90e86097409181d702e9024e29688eb11d223d4002832b0862082c02f898b028200ac19c406f970623bc4078aa314a2070a003c28d0502001c46d40499a021cb402f88f5000a23940248d1d0ac614a40374083865608a425d893307660154247820b04f901de37a87d3112e259203ac8ef0b9616ec21a406f8f5606943fe405f91ee1f4c477819911d9017626887850f01015e062846e80a723a44758137005b1d8419e400f8946271a005c8eb161200b2004cc71017900160028009012623b2002c8ef0b6223bc28288eb028a23ac43b800511ca002447685d300ae01bc02f8cff18e223ac004800b000a23bc472805311da174c47881dd07b22a0c02e8c9b170629ac3428b090726317460585a515ea003c6108c151852038c0a48c6480bf0cac475805516520d8402f8a0a80df015c475887718ba29ac3428b09072618641488c0b001600144778b830a56257c50d848b0a962394029800911da174c02a81dd082a106c1e483d307b22a0c02e8c9b16ae349447a8d01076617f42a88b410f3631c4037860903da30542d280df15ea170a037c18111ea0ecc54c8a9701f603fc3a182090131015e475800511de239400488ed0656015432485eb03b6081c0a68b810f9e13740378057117a1fa402988f10d762394477800911d60014476832b00aa077442b8abb0d120ed445f858f03360674418827480df302c00288e511de014c00488eb11da0774324800b0ba616940078c1515ea076c0a687cf170221dc62e8a6b0d0a2c241c98b8307b22a0c02e8c9b16ae340463884f51532298c61088a500ed002e47785b111de141447788ed00ea23d402988f111ca0024475868b117a04943e5800b10ae3174535868516120e4c30c829118162e0c295895f16f6122c2a585d3150621dc0378c9b1a4a33ac33685ef0c120ddc04185a515e901de63280e280eb001403a88e511de002447988ed00de174c03b81db0be2103c11a823b156901de47583b300aa10e403b805f0352145a03cc8990b7224aa03ac8ef056a0022037c8ef11da0176472800911d600142f5854909be101427189b311e21af43c780f90b7626243c087a90f5e01d4324863f03b607a40f7805d0449014e477850511ca0024477864900a623cc00285eb083a2c0c31f81db00f223cc47786490bd61074581863f00de174c476406f84720a8419581db029e16c447580ad0af6243c1d6806105ba14e403b8b1302160fe4037407980f223ac053805500ee1cca053c8e511de001400482a104720cac20e854d00c202ec2c8865903ea19242f58b030c7e076c47583ad0286015421785f902e60e6419e839b11da23ac1d688e5001223bc32480050bd623c420e8b030c7e01540e0832b04720a84516884b014e107424c40a791ea22f457781110cda25743a78843102501e62d888ee80eb03e40d1405380120ad4477404d8fa62dc2024c2710d5e) (ReplayFast.packedGroup 6 0xe203acae504e900e601c88ed11de2cd406580c700aa020c003804b11da23bc258803911d21f2c002823306560c24150808b092209d4440832b018e0154002804b010623a400388ed11de12c4065823306120a84045849104ea0ed43e58075021e083c29a88e50072138c0fc833d000615ac3b7839914021b142dd89b70e4a1254153408b811625bc5a28ab4819700e4477800711ca23b42e583a4818f23bc2d888ea814f092c0634083807223bc47988e5000e23b42e583a480eb08cc0d48563156a04ca01cc0390b4a23ba01cc0a711ee326c003804b0b1229ac3428b43016200144748af5034e2c7c0418b830dd2286c315850101ea21dc0a08cff18422e4c54a8b090c06092c06589f30072239447788ed000e172c03a8c0d0d0e101203acc71014e23dc002808314d61a140258b4301622bd40d38b1f1706286c61088e901ea21dc0a08a951612180c12580cb13e61ba45c98cff0c56001c64d858910fa01d201ccc5d141a33ac0a78aa900721e6c0968c7102b100e602a800514d600e4069812a82830a84184898b077503d647785b111d5020e535868500962d0c0588af5034e2c7c47480a711ee03d45c18a1b0dd223cc43b805518e20cac3148c5b000e326c2c48c2117261cf41438b090c06092c0658a0d102e277c246808312b6106c04c8cff0e4e03f422b826b022233ac51c40838c5229ac342804b168602c40d38b1f11ee2e0c50d8c21141a1ba45c98c9b000a001c0418cff02f5010e47680070f960014359820f15de09e40b6817114b624cc15780430492091c0b04099800a23dc187800706b60262099c233131606a42c088d88107158c4c5808281eb23ac2d888ee81972e0c063c8110d6d02b6477865f0c8a18fa053c0a70b4a23ba053c00711da23bc2f482c9000a029c479830911de001c02587cb11da22d42f48a071266032c47584b111d20c3c20d83d907aa01cc4b7805506562ccc46c827504f20ed4107874f024e15f43c88aa7015a16ec29040ad800216ec05686f8814f23b437a8897157e23ba03fc3c305ee217a03cc8f711da001c2f482c880eb33ac044405d902e0854314818080b729ac0d3813f15ea1674584404b80b623ac477804b11da015447285d9000e1f2c26f85b913da16944748145012222f432480a709c60014114832b0c6e19042dd840503b6199c0c789890d3e01d41da81c112a61a8c112882300b901d634f87cb0b4a23a4475884f0fda254c350405b8b6223ba025c8ef056a0014025805b016e140202dc07911de239400388ed0be216ec03a85b90a1e16dc33188eb03b6012c1508005061205041da8437045201fc195817309f209d420d805a80f3024c4744075981a29ac34288ed11de23942f88663161204fc30c8291170614ac475887701262bd409980c71436122c2db86670cbe076c00386250096326c0028ceb0b1201e45ab8a89143e1d3431582290656015403a8c5d034608a4150830901ea2ca455341a399fe053c610887c80eb001c3e585bb11d623942e589530346101441e88410d3e112c03a853480730a1401c8ac880f316ec03c4141800e1f2c47288ef0c92001453e86c90d96126c55d40798bc601e205cc0130172118a025c8ef0b76012a03ac00711ca14c4328853e809723bc47681b311ca23cc2e584a9000e00142dc81a30096131419d823d00ea00043cb87a10656015418980b7017219642f8814103b6198c32f866715ba08920d9ca9511d505ee675812d02f501d62dc80750675068e2dc8675067505ee4e8817a831327444ef8188833333ac2c482fb147203f4088826b08ad03b6675858901d9022653b80e7029e274462e87270c5202220c6c3eb1579037631480dc82f7205c4ef817a831328e417d80f902220d020bdcceb0b1205ea0c2c9df036628e4076c8731a321cb409a80ec829f29dc55280e5042a053a0c0cc5d1549029e45180a681ff169447740ed81fe03b422b412f9a3204ba072cc7101c905ee393833082eb2a1c257846c82b3205c0a7c9d113be053a0abca3902210556560872d01fa115c13583ff0269053647785cb0b720902044c81701fa277c0a6845680a72d0c0298088829f28e417d812502220e3a0a6ca39022209aa02ec2ef065a01720a4c31b039a154a09fc685072611ba09bc5cf0d4e223209acd1f082104be68f858a824b347413641119a3a1042085cc170ec503fe6928aae81fb349413840f99a4a0a22076cd250d61039e53382d681cb1b8c16b40e38a960b5a070ca670df5037e37186fa81bb1b8c38440c79566261a062c2ff0dd502f617688e480a7014c23d40bb862a0752020c0530081024e2d288ee80bf0e7c4754057876204ba029c05706ed001e02f80070542032c47588f50a5a23a402f8005000e262c07a8053141d01fe1958ad280a701fc02f8007000a239405d8053100e288405b850080a723b447280bb0ba602ec049805311d102ee05d85b111dd02ee4758055000e23d402f800501ea01fc1ec83c1082a106c19582290a222be414688e91276262c11988d0815b0f5c1e085e900ee14645a240a78f262154321407f800e017c150800711ea001403f805f07f20fa454a8af911d623a407a8233156901fe03f85b111dd01fe03f80938b4a23ba03fc07f11ca23a447685d300a723bc47a88ed0bb223ac1d9800700be001407a88e50c92)))) (q (q (ReplayFast.packedGroup 6 0x268c081837a804b22dc230402391de006e00d8a0511d5006e2f488b7012e007c00d8009011a2d4c01183b5076623d43ed802516161c4438984048047169401140258fb6002400f810f122e019c4278983073223a40a28592804716c445b85e9003e006c004808d11d2072c08d802302fe05144a54023803e048c04d88f501fe06aa00fc04f0055006e1d6809700aa17a4011801f116e00cc1d6809700aa17a445b808d014a0fe420e8025075a0154011801f003602dc08f88e90396046c0a181ab01a62c9a012c0a1023e138c03988f502460d0c12b80f503a207244de8025079e027c092402591ea0d0c09183f9075a03dc41480a301b20dfc1bc803f013a161418c88d5004a2ad207ac7c701ea0db2050c3f9011a0eb447481cb0236050c07a81ab02160282052cb35012d00ce4728005000e1db407f86c7083a0294474803302fe0e440ce8a3d0a8d0296271859b11ce05ca04fc09f014a1612092c5a71295047e2f488e7023e198c3da411f8b4e05ca085c023003e006c0e5811b028606ac0df85ff164d025e19585e9116e025c00480af0216114427b870f030d042e2f48097116e23c408580d3047a0024220810f011a008c00f801b0fa629242d28b2b076a23a408d85b7164e06aa087c1cb129d042e04b8009061a02bc19585e9116e2ce417c870f030d025e2f488b70472043c2af832b04720eb402a85e9116e042c47285e90eda001c0ec8b970e1626bc2d585a3012e05cc474820702fe0e440b2410f800a294c59c870f030d042e2af8239065602bc4d7818681ff1f3459540f5877e0f3c48b40998732215c42c8951013100e6560872d01f200e422b40a18142026c06c8389070e0dc2076c8f30f0e23c4349833281cb23a40e5839912a21d12063c1a70ff22a245a180c70c05038e057881e81a716c447740cb81e200d40e5890911aa064446b408b807a23a40e5808b14050326057830d0191031e0278b06817323a448089fb072a058204cc8f111d2096c248811b03ca05440da409391e60c34089404f809e23ba024c04911d616c4477404991de00240028231022a0cac2d28a79038a2574474834f06a208cc55a86590672132c4ac85290e86296a015c8ef0b6200240498049083a001447585a514f223a41a78351005501e651c807880932394324809911e612a44538049090a23b204cc5b10126002420e8009017223ac002809309ca0d441a78098817303fc474402b800a00241158a5515ee051c01540998542283a049c8ef11ee178c16480068117250c0ae4079824a21cc0978078810723bc02785b111d501e6135845680df1074167405f955201760c68a71154900e614180390269016e53b80e500ba0622025cc5b13c221f462d88f3102e0af41be8586808718a4450403999d621ca019c009000a23a40a184e5006620ba007c72509260cea004c00904520012004c00900f223ba004c039001e010c477852d0b6223a4475800916ae0154610814500b629ac342804b168602c45c186e9163e286c1f780070f9623b447284e30b622c242968af50c06029c32b87211562117408580050c562aa453b80e5117a17ac00f802311d623a43a1811b00360e744d8805f039e07340e3859519fe15a4498809303b62a0c0938c5d044605cc4eb8aa5110217bc10a8c0d090e1b0c4f7832f091a2b04076400991de16c429688e911d6051400288ed0072010c00788ef11ca138c00387cb0b6214b447488eb003e008c3a183f90b7216ec0498309054208cc037804b00721c84007804311de2e0c5a180070b622c24535852d15ea180c1f788e911d601545ab8ab108ba016c0538c2115520014315809318ba2a9434280b10dd22c7c50d8657021629dc072808b19fe0fe4041821518e231e400d8c0d001212340cc406f910215dc4a5811f00dd024e476800711ca172c1d2408b91d6051402f408391ca23b427185e9015a012c4418007116a007c01187cb0b6223ac29688e90e86046c00289b1121a16542a389310cce0ed4093809b0cfe06bc29887bf1451010e00788ed000e239447988ef0b960e92007c04b00721c841f780070b1229ac3428b430162001464d862b00862e0c477805b01262c7c37488e915ea286c045814119fe02645848603014e195c61089f318e202e40258b4300b60fbc476809315ea29ac5848603014e001c33d808318ba2a0c5ab81df155233ac535868500962d0c058805b0dd22c7c50d83ef0c06029c32b8a0d01c61c84003858911ca017455289df18f2123451c818501da003c21e40b996ae2ac422e8aa919d6022204cc5b111dd022e47785b111d5020e47284d70046007c47680050b4a23a408d874308c9010e47785a511de23cc4768629000e022c02a804b0cf60cac62d8c9b00720fbc2c48a6b0d0a2d0c05888e915ea069c5c18b1f0dd2286c638804312b6106c6108b930e7a020c2d888ee81072c2404c860319fe029c506881713be123439380fd08ae09ac0888ceb1471010e638804b011600e45c18a6b0d0a2d0c0588af5034e2c7c50d86e911d223cc314800711da23bc33d832b18b6326c1f7808319fe30845c980431612180c0538a0d02f5022e47785b111d5020e002856312660c144c5812300ae0c3c119811b003e008c3a1800705ea02e432c875107c610041ac835f06ca04f40f881b704a6091451740398a5a) (q (ReplayFast.packedGroup 6 0x23cc00488f1063a00ec114825f00ee16dc01581cb011a00cc1fd81ab00da0cf42d885a500fa23aa019c5eb07c9008e478800911e6023418e81f7053e05bc01980b7023d004600188f3004623b2001c0090056072c47880d911d6000c065875b0011000e47982a10056000c00488f1037a067406c88eb11e607cc00883f90b6e072c046831d00760aec0528697045e033c0228a12800700ac47983f90012263408e80d911d607cc47880110b6e072c046831d007603d408982bb014a034c05481fb067a000c13f805900de03341a6835311ea1fdc1aa882705a614cc035810905a1016600488f3005602340e588f1002207cc01d831d07f203d405280a9067a036447580d3131a22ec2db830f0d2e106c0678109020a02e40ad805881eb0a8447940d98b6223ba065c8f3011a0fe40de8916815723cc04683f905420c340524089966a23b2042c5a5039623a203ec1cb03062ae203dc19d00fa02ac04283f9014a135200bc027016601ea008c011002e036202dc10b01ea03e200dc05b00360222019c1130195001e0198006801f25a400741278a82009a092c56911dd01060208052823f0fe43af88f68047008c47b411794a6009a049c093004d044642a8266807300e400d8154804f009c0044103963e1ba4438404982060bac02480ae821f25c407ec727123603d440b845713be055c07e405191e2172c028402f9a0223d462d88f319d628e439680f508ae03f408881351a26345443c8873070a100c0174053960e23ac3048052821b1c9c07a8111021703f422b410391de013c157832481ff2c24475801f0ae5020e58488eb003e2d0c222402b810600aa003c589000d03f6141801b04d5001600d88ef000a16944744079803601e207bc8b711ed03d600d80fc81db006c0cc40e982c623da066c01b07d1032e5aa88f68183006c3e840bd935e23da05dc70b11ed02de4cf88f681431c3447b40778fa623da037c01b0795001647b841d11de001403785911641013647b85f30e0226a200dc8ef00361694474401b80ee0024057801b11de23b42f488b700ee02dc47982a1009a0fe4004830d011a0aec05281cb10fe0f644e184d4809b23bc00f85b111d5006e00d88f311da1bd405088ee805f31c43148a8e803723bc00d86f5014223b200dc8ef013601dc00483f90542023406080a50226032c0e584cd003601dc004809b07f2023406584cd03960a8406080a502de00ec05e80ba803723c435e804d149223ac1da80550036131c19580cd005e00d419e8afd021a2b62066c009015e033a00dc01b11d9032e47785a511d1032648b8a44818301dc186800880b323c404683f90396245c26680a502de25bc01d833d0d2e016406740bd91de006c47640bb9302181205bc8970fa6224203bc02711de294c479807711d9029605282ba8137020c015408b847e132a037c027001a004c059819e80cf00dc47440578d5a0ee201fc8f318b618a41d5403791de00160028b2511d500b60578b8c800b03b400286f100ce23cc52988f6800b03b447b841d11da019c002802d13160d0c19189cd11e2215c057824300ae132c1f181d3080200dc1f6820f11f900de01b898b00ce090c2658057015e0c8c478841d068627341d481cb04de1e3c3c3873b11e6023406083f90192259c01f888b08560a3c1c682e6806f1e0419a823900aa2a2c1ee838d017500b603381cb015e00b40338243015e03b447b841d0396050c01b82d5099629ec150811910ae273447980a3103e04543a185a502cd00de076806711ea0f1405788ed117a23dc01b811711fa045411c832b00aa1694037820f10ae151404d811b0f0e019c08b81cb02860e740bf81670116028c335877702fa163a04dc4c7016e172c0bb809b06761c9407480eb0afa219a05bc857022a019c08b80af016e090c05788f7083a072c0a18183006a2424065816701020fec0d089e6816f072c19e84c7010e1af4066403780ce23dc52988f2805b23c4188803b103e14b4016400580ce02dc271803700ce090c07688f711da0c8c00288f7083a06a44ab4005800a23ca01bc03709de13c447a877d11da22f4033824309c61dfc3b980b701da23dc0e5857706ea15f4265823901ea1a6c42b80bd117a1dfc3b9877900ce045c0be876f04061074024806e817b23cc049808d061a14dc0fd80bc806f072c0a188f10c1e0e44188803b139200dc3a18169067902f605e866881eb0eb457740ed91da03b403388ed14a62cd2076c07711e500b60e5814311e200b408d815e805b23c4307802c80cf009c4778b3511d9009e20e8048800b1dfc3b989eb03d6001401e80ed11de13bc0028429116e074c20e88f110ae294c45e88f506860f8c03382ab055a066c013823711d6166c47440ed8efe1dcc4f581eb085223bc277800511e2215c0ff84fb007a1a4c3f18779016e08e4529888f01da16b42dc818e81db23d449480ed0b7203d457f8449041e072c4fe8a5d11d503d61ce85b9052e080457f40ed8992085c19f406787ce0fec2d68066809f23dc3e9804e8143225c45b80a081cb216407240d991e60aa410640d391e60ff40d88139057502960948112814700f401d856e814317a444d409f811e142c066409d8f8a172204dc8ed117a13fc57640978f3a146a039c4a514d9019e47886bd01d9013e47b88b71615009601288f68067) (ReplayFast.packedGroup 6 0x30845b88a27193633ac4e8800700f6092c4ef85d10a1101365838af5123a31c462d88e116861a9c058828b170614ac2e78b1f1436122c39e800310ae00240e580fb14da1124029806113c2326c610881713be054c03d4049800623c434985cb13b61aec21040458012008c478800f11ea0064475898b0eb6132c0d48afc805f00240778087004623c40e580030042025c00c830d0542207c0a5803d13d5008605780088037007c2d888ea8033000c4ec80190e7d0006001800113b21cfc00cc50711d9002e4f9801a8003013400480af00020fe44a483fb11da12fc33280030092002c2e5802300061e7434988570012072c043839b004200640bc8ae31076181c5218071043a06e4511809f0139002e5a18a6d0d0a02c400480870006012452881cb11fe302c00083f918b633ac47d8b831936003c63888e11842169457a81a7163e040c50d873d144e27440038b570ff1001e62d8c71143e1364017400191da000c024885700be00042e5805d0326018c4e988ea8003017c00180490d26215c0048087099a072c0038197032600044e9869711d601643ad8ab500d1001e2dd804910ae015c02f85b909d623ec00481cb16ae2d0c536868501622dd4149800314a22e0c50d847f082a106c3498ceb010e23b43328c9b001e340447a8c7111c2006439289050f6a23ac57a88770016031c525845d000e0024057400791fe01646058101000e308402240778c9a0492031c009010e13340e580010eb62ad4031801680bf012400486bb0d82003c47a85b9067624141a388eb0eb602aa02ec18b0005015e00180490012021c2668a51001e23d402b80cd033a20c4281832a80af002404384cd09961d6c2d888ea805f21f440b89df005d013600f807711d5005e2658017067101264788022808708a40018009062223fc0a6832b05f9008e004803b03960c44071400f80061a1c00785a511d1003e02484050012028c475875b003e072c43b8003009a2e0c610869310ae16243e580a519d605ac1a381951686020c58485a50b6e2bd45688b1f1436008c54180af123a029c4768725015633fc03f87870d7a1bfc2778a75001e2da4440806100be024443781f30232316c0b38a0d008611dc0768057093a0444056867d058e240a02bc8eb00aa0cac43b8c21003e2c245808449155201744b8874300ae2bec53782291815017e1a388310006028c47580550656002405788570f9605ac0ca86bd0dfe13bc53a88810f6e2bec09081db097a172c45e82a704b21d2c1108af10431010e475801f1612017c021407f91d621dc1a3801f0006002464d807f13a2316c08680a912ed02ae0d4898b067102a650688eb003e2c24021805f8156017a011c405000601345c180a3010623ac00f8b430b4a2b4458f8a1b15ea0124004875b10ee30842c48ceb02d60d1c58488ed0e4a008c202800302d60654287402394da180c053802314a2000a011cc9b08a22744605807f18b628340548339035231c467f8629004502a6506887d09ce028c4758003131633fc0868a3913be010c45e869d154a2d7c4a2407f83e62dfa024c0a311d6007c43b840500062e0c0b58b43161201fc2d28af515a223b405387250c0601242d08a6c80ff23b45ab80a311d6007c5a18083170601fc50d8b1f0b4a2b4203fcb831842028c07f843b172627cc03f8c0b0c56013a03fcc2113e6101400185c51706028c07f843b172623ac43b8347003e2d0c584800910fa037406280a913c201fc62d845d054207cc55885a515ea24740058a8314da187c4d3404d93ca0132055c5cb1601013e638804e80e72bcc48988e9026e04fc5be8073150502a653b80dc814b1f2c001882301490146584800315a204fc0288a6c80e701cc0fe40a5913e2a82051c5b111dd024e2d888ee80f733ac680802f147221f408683af014d01de2d888ee804b009455a406f91e21af4255800280db2d0c0ba88ec808b122c3a6887d018a037c022406591d2046c53040618d7a028a00dc87d0035016604b8a56809f0384073862915090126301856d123901164e880228007000c47485a511dd00ce3548a8d10b900ae3628404804b23d4105836a802316dc2d2816680070044001800911e60a840a5801111e60a8401288eb003e0fe4004830d011a0aec05581cb015e2e34064803300060044479802511d6002400f81f30542024c186807b005606a447a40338eb62ad2015c00914fa0ed43ad8831158a27f2012c5b111dd008e4fa810c802323b447785b90b76251a001c0030012072c479808d11e20c7401d8077004601144778011019e02d44768025009203a2008c8f1000623bc02c803311e6000c008802300b223bc015800911e2011403b80b505d603a401288ec806723b4027832b017900ae044800911e2052401980b5017e00ac19486fd009223b2019c0090112249c02788ec805723c418e803b04be213456d802b039601844a68261006611ac1fe843280c3236c1fe8b3280b308a447840458012000c0118011008a02244774045802a004c01581cb11e60234478831d007608a415180b304be19bc06986bf019e0194098832909220cf44a6810700670e5454f4023800623cc4788023001a004c03088ef011212d419540238bd6000c00480330232008c19c875b140a23aa019c00311de00cc192804f11d900ce001801111de))) (q (q (ReplayFast.packedGroup 5 0x23bc01380c106a20d3c2d2806714c900664798116800b005447580270062001200ac5b111dd0046013808b110d003608a88eb0b6223ba004ca8300ee29b2003c015000e002400688f110ae000c35e856f007a072c08d85b1002205fc47540158b4a23a2003c00d11e2215c001800f11ea1e1c349806f000200540b5842d157623a41da800700120a5c1958055008e2bac1394007801200644558003001a23c43c3869310ae00542168af502ee29b4044809b1686108c4ce8a83122602c41488c0b034e2c7c36e88e9000228540078ceb0d7a15bc01e8d0111d62c1c0368c210ff6289c638804f0c52008422f8b8318b601045068007102e31e423b8a2b007228e401f810d14de04ac4d140198006003452888f0802b006400688f1001e23d41d9800d11e201bc35e80150006215c2dc8a7501a2006c00483350ade00f400788f50002015414b8ad50a220b6447685cb078d006e19a85b90002000c57f820f00aa16a200ccb3d11d5005600688f10d7a215c2dc80030d261e1c101856f001e23d4037800109c613c427789690b5a2aec4e986d90b4a0ed417088eb053223a421f85b708d201541b48337083e0a5c43082e90dd9003600685b111d5004e1fc82e2801b1694009800d000200244748019003623a42db8009023201f411480190026000400a802300a9006e11680150036015400e80238002124400988ed0006156c13b88f5041e27dc1d2401b807601ac078833c802b12442924013876a23b40008009062208a404988eb076623d400787cb0b4a23a400986c5109e006c2dc85bb011e005200dc00911ea1694474803b03960c4447680030d8a10142e580c2802b1c9409d4013801200ec1cc80e51536096a006c089013600040048347033a020418882290b4a23a40e58099001a0ed404988eb076600ac47a400d8b4a23a400483110112026c040803b0166072c067830f002a0034009801709960674476804304520cac06a80d7003601d41f98916803708a4195812701e609d420d88da803300242d2808511d216dc0324007954a308443e400180021694474400191da000400c802311e2003c47a8021001203bc195800701d61d6c04a80aa800f31c400080190036008c478800f004200bc62d804518162d0c54186a701620a2c5c1852b11f623841cd8003160e173c58f8a1b09161cf40038b070006000400d802311e2008401788571706002407780870396025c54180fb009229b422480530a2601846108c9b0002006c0118c0b11c231c462d801917062a0c3538b430162173c58f8a1b13c2205c145852b09161cf4478800f13be054c03d400795ea247402685cb02f2) (ReplayFast.packedGroup 4 0x23d41d9812300261f1c01240099706007404188eb003e2d0c002800311e21a4c4768023163e286c6758c5b11da0074475801f16862e0c60580ff0a560014001862918e223c434988ef001e34040038c9b0916289c39e89d1003600640f08853001a287c0048b570ff1008e58488eb11e223bc000800300e621dc004cb0911de01445688b7d0bca0022010c5bb11dd00762d888ee80370014477800f1a02001c64d80010f56043a00cc8ef000a001c64d800107de0ebc50a80fc802b23bc0028007193631c4605801111e2003c68080010f562514005400d981621f4638800511de23c40078d01000e326c62d804b12ee0014477800f1a02001c64d810d001a344c68a887910e622c40194011800a31c447788f1001e34046058007193600040f0887912e2002a004c8ef0d0a0024353400d8e5a04d402d4005802a23ac20e88ef004e0074002819d0336169447484e8800b308400a88eb003223bc2d288e9003e33ac00e8c9b0c52006c62d8c71170603fc0028c0b0a56020c568895f1436122c39e89d116862d5c3fc88f1144e136440b89df0022009c00f88ef0b4a23a40e5801d18e233ac0e2801b18b6326c0068b831316036c08c88f519fe01f42c487cb0e4e217c19e8079143e266c43e83fb107600ca00ec8ef006e1694474401b883a)) (q (ReplayFast.packedGroup 3 0x308400088ef0b4a23a2000c01d11d6001447788f1001e23d40d48005000623c4349801d11da008c475801f168623bc007800907f22d5c3fc88f5004e072c3ad898b011a008442b800717062ad434b8339035a0d1c08e85ad0e46000450f81cb011a0c340168a9d040608f419585be80030024002800311e2215c477800f11ea007447586930042009c3ad898b06720d1c2d6801f011a072c1fc8ab5035a04743f9872b002e130449d869719d600040068a15061a2e0c0418b4311da008c58f8a1b020631c46808c0b000e326c0088015001606940f186311346134c01a80290aae033a006c027003e072c3ad808d07f2) (ReplayFast.packedGroup 1 0x8ed11de000c0008009000a001c2024001800203da004c001030d001e00080ba800b000405040038a0e0006013800111de001400384508003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000804000000008000000000000000010084080000460000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000804000000008000000000000000010084080000460000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000804000000008000000000000000010084080000460000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 58, 79, 86, 91, 100, 171, 206, 215, 229, 235, 250] 0x400082000804000000008000000000000000010084080000460000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
