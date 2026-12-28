import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xda1a432825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344668c9)) (.fork (leaf 0x102175) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5a034)) (.fork (leaf 0x17a2b45582d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xde1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d459895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca1d432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xde19c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0x1021c434831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x6b056)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xde1a433827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1021c43786d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2e45a895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x112a23) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x102159) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a839)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4781f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x104a07) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xe618c29833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13a2540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1b432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436869) (leaf 0x124818))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x10a177) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62cc49833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5602c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1a433863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10e1d9)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5582f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61ec39833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622a452889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b899)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433847) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x112a23)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722a453889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1121ef)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10d1c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043e879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc59833) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x122894))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0x1021c436851) (leaf 0x124898))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10f1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5702e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ca22cc3a116ad10d659e85a514e61d1a219c2cb058a09ca217cb3f0242125c0cb421592d608544b8442d85061f1c36d86d28853048421b44278f8e10965698aba88431e943d583f2883f0a0c36d87250da510461228ba5047d066e0cd8b3e880f213c42b8b5888072b4c56b835c87e725e41f943fb867a0cfc13943f987a225241f9c97d04f90f965a1850d011607f21eac911122a09e2102cb43040a2e4c10043d381162d0a1e8cb47128a088c4a443cf87920f3619a833104e50f2e2868b4287930b3c19343c786320c7c13d43c19ffa403217fc2ff1c6d0ef617f8e3487230bfc719438f85fe38c21c6c2ff1c5d0a9e1538d4487170a9c6a14389854e35021c3c2a71a7d0e161538d3c856b0ad469b4383856a34d21c0c2b51a650df615a8d3086f70ad469742b9857234621bcc2b91a2d0dde15c8d1486d30ae46894359857234421abc00b1a110d561738cb686a70b9c65a435185ce32ca1a7c2e719610d260978c94857b0af46424347857a320a15fc2bf18ed0ba615f8c748567319c17482b318b10cee1748c54821b2cd40864327874e0e52184c63b16362102182c78b0dc21d3217fce2b000238b217ccd1b0dd2347217bc90512122d620cbc197167d0bc64fa89f704f10bbe6468c8f058317cc5a042bb8c122d2215ccd0d0506343a15acd2b1a5a04960928b428563346c5c68d1c855b351c6a4814b8296055c59e8721167d0a9e69c82891a7504c667d8cf9170e334206dc0db19c9002e0058cf519ca0a9400582b705ce33d40988ca7196e332400582e7025e33d40988cf719ba337c6688cc5196a0bbc65242a599762e0c65e413199ca32745bb8c9e80170bc409882e719720adc65582c119360af464582ad054e0ac415a82b9054a002c80590091835002e0058c28854b0a9461b42b98572310215ac2b5189d0ac61588c5e854f0a9c63742ad857631f2098c2e7056e04bc15e82bf199a333c65e8cb7194e32a464f8c97190a31dc17b82b3055a315c62c8c53188e04c462242f798ce1a0463142f185ce0adc0978ce119c633441768cc9196e32a4177cc95191a2dd464742ed99a232ec5be8cbc85d30ba4621827f18890ba61568c4685cf32b41438cae856f04bc1608c98825f0b9c17482b705660ab46348c6b18c6315c62c8c53188e04bc62242e9857e31e2173c2bd190d0b0616082bf057631ea160c2bd19110afe638800318e50af663f828119010aee15382b718d90a9e15882a718b90ac615a82b118990ad615c82b5187d0ae615c82bb2012401c60c42bb8016309a15cc2a518690ade15382b318b50a9e15882a718950ac615a82b118790ad615a82b7200e401460b42b78016309215ac2a518650ace15382ad18910a9e15882a718750ac615882b3200a400c60a42b38016308a158c2a518610ab61538c39055a0ac48008fff18210ac60058c1e855b0a9461642a7854e0ab4801900118250ab60058c20854f30bc152cb391855002e59a8c1c801300245e6800a852700245e5800a851f00245e4800a851b00245e3800a851700245df800a800f00245d5800a800b00145b48006851300145b38006850f00145b28006800700145b18006800300045b08002850700045af8002850300045ae800284ff00045ad800284fb2cec59b8b5484f72ce459a8b5284f32cdc59d8b5084e72cd459c8b4e84e32c0c005426f95fe002a131ca8f00150986545800a84bf22e40034259916e001a114c8b5000d088e4598006843f22c40034215915a001a0fdc8ab000d07e6454800683ef221c00141f590fe000a0f9c87d000507c638a800683df1c4c00341ed8e22001a0f5c70f000d07a6386800683cb1c2c00341e38e12001a0f0c705000d077e365800283bb1b1c00141db8d86000a0e4c61b000d070e30c80068367185c00341958c2a001a0c9c613000d06463088006831f183c00341798c1a001a0bbc5cf000d05ce2e6800682d3172400341638b8e001a0b0c5c5000d057e2e18006827316fc00341378b1e000a09ac58d000504ce2c5800282631624001412f8b0e000a096c0070b0a0012095c0070b060012094c0070b020012093c0070afe0012091c0070afa0012081c0070af6001207fc0030aee000207ec0030aea000207dc0030ae6000207cc0030ae2000207bc0030ade0002074c0030ada0002072c0090ad2002a071c0090ace002a070c0090aca002a06fc55d001103762ac800881ab14bc00440d38a5a0022068c52b00110336160800481970afc00240c9857a001205dc2bb0009028e15c800481430adc002409f856a001204ec2b10009026e147800081330a3400040978506002204ac2810011024e13f8008812309ec004408f826e0012046c135000902160998004810704bc00240778256001203ac127000901ce050800480e3027c002406f813a0012036c09b000901ae04c800480d3025c002406780ea0002032c0730001018e037800080c301a4002405f80ce001202ec0650009015e031800480970184002404780be001201ec05d000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xab46a842bd86f2164c1a88cf3057a0d4c66f45939a0e0d446768ce51a0a33ec5c48cf886a30af466d8cd905da0afe1598cc0857b0acc1a48cc685670d442c98595057a0afc2c782b28b2b0bbc64945938af2328a2c7cb450b1e318c2db8c608b1f2cfc631805b18c1163670e80071c3d162e72b80051cb116265a28e6505ba399a2c3cf290a2e3caa2c2cfa114ea3e8a017c02f1f9a155c7e5402f969600ba2c1cfed05263fba1aacff500123fda1a9c34919960d542bc82b7194d0d261a9858305de0d222c1c579194916065a28e4b055e39220fec1fd168515fe5a08ad10afb1b9c3fc457b822e06940cf4579993a0aec64f45778b3e1d3a2bacb0714e2295a2b9c7ff168115c631085990b2115be30f862104f115b65358a5a8ad72d0456987fa8ad33dfc2278f8081bf2cfc3c180df02ee09f22b3c943168d15963fb8b4081bf2cfc06f81e10f0515866ea8dd7105a2d022afca5717e2297a026cb45078e09ec02683128abb27ac4f682788ab31d2459e455795ca2d020bcc69d02f21556354827c8aa703041e283968a9b03042a583968a7700fc06c45358892112c13d452b815e02cc13943f787ee0fd4139447188e211ec5ab44dd968a145c18a40d59206243413e40d3800a035406982c282f31a740bc8698894f08f41238ba91081127e4a28b4688c713cc1ef84e88837281c5a5426f94d6230452b41dd8212106a06fc77f167d01766ea82131bad00d62f3866680671ebc3d58b5880571eb43d98b58804f22fc13c4025804a00ac02e8027062500c631289aa805f3f2c7e684dd15aa2d1a013c031167a29cc01340298f0e2f543c24027804e151c0148031167a21545a04029805200c401a826f006200bc01a827f0066009c0148b3d0a2e2d1406f8003003a152c38f8b190e920f145a481dd10f21d7452e82f10c06118c253849e83bb2cf438f852516921d243c6879109560774257849f0c0609e436d8b408997263c4c4827c84df2cf438f850083bb2cf438f85251692270c4e684cb095217f4301827d0a5609e417888d111a6077455c8a5d1582254c4b18a83117a09bc5ac4525918227d452b402980ae00a40128525168514be5c7819c8a5709e4178872514ad009e0158025004e01741894527918223ca187c30f168913fe6c28d9a896b25d45ef896e895b25345a34027804e2d0a10ac4ff1679077e0ef84b4804f00c459e8a7300622cf4256852b006a009c38f8500804f009c2958031006a2cf425684ab1692000c13f8011168217942f586db04fa12c413c888b11420bc4460888883b723fc29340278a2e2d140188b3d0a560f141e1802714e600c459e8035095a1c7c28040278062009c012802f006a2cf4015805d000609fc5398b49167a12b425789c7168e139419b89cd1386076c2fe871f0e921e343c884a912e2262c5ac887709921d8426041db967a12b425789c7168e139419b8b49139a270c5a2827d03b61c7c3a4878d0f2212a42518311055e2a0c29741db84fa2cf425684ab095e271c5a384e5066e2d244e689c30e3e1d243c68791042a180c29a81db0d0614ea0edcb4909522d142608b59130e25d415788a1062209e425081db0efd14ee33b866e8a6b19d4340866e8a633ed41468fb68a5f2d644c389748a5b2e8411e452b8052009402b85248a53099425d45278d5a279a292cb3f024209940d0452384fa22544a64521872e2ee41c9451f9d7e3b5228ecf3705163ce228ccfd70a31143e492892d0725127e59e871f14e61d2428084c7093e297424682f10a1e178413e44d589aa3f8228cc4d51fbd0d861b08b468a2f27745a445098a121a7a288c84b0c4619a2287c1f903f623c2253c6430c9a129c284cbd50d41140e59e884b0a110a8e15185028a131ca42804503913e2d2a280cb3d0e9207943a344e789ce2cf224fc195093d13fe0f681e90e8913de3948b1714b9129e321864d0d3d127e24f827c88c700c459e8b4516321c7c539803508c6129c52e84c70e9221545a044f58c3e177a273c1ef03d61d12272c9cf13720e5224fc49f04b223c21b0c361175e0d8a24fc195093d138e52d8c0f14b113863c6879116b1137e7bf844d1f0113767e584fd1f9913664c58b5889ab3f6c1478fdc899b2ef41cd44cb89922cf438f8b4914e6270c4e684cd0e921d8452e84cb09a724ac17844c78ec21d7426444a7969200c459e871f14e600bc01a80030052009c13f800d13ee0bc4258861f0bbe1f741228861095e19bc3a489c3139a1aac353821488c72d240178031167a212c01a86230cde1a9c35584c7139a270c02b80030052009413f800d163a118c253871b10da21043ec84b1042a29cc3a444b1925612c2266c6490cae1a7a265cb490f1a1e4410a84a912e2262c5ac84c1961e2cca10acb490f221e2c254821504f9129e59f819b0936129c5398b1705e21302264c69917c61a6a263c84b0c46199a260c72914b912fe31586668977073c11d44b583b61d1a258c92904f106860d08b3e836706cc0f4827c895f199c5f18664895b21545a044ab967a1d1c5f6874489532ba45778b58883710645d7841a893f088c13e448d969225cc604896c841337541048dd68917226c5678a0687f30fe45a34313968a0c4c5d8830e86270c4c5a24483851e14c2237c26d0489118e49586290fb6177a22fcb3d10961ca421a445d911e) (ReplayFast.packedGroup 6 0x2e0058d928da7002c6c846d199d20d62159c6d10566330a368ccbf19ad0d567f2835487173f8c1aa43839fca3fa21bccfe31fd102b60568d78867702b46bb400b815a002c6be42bd8676357a056c6d106f20e2c1c180ad057a349a368c33b1ac51b3e19d8d6086ab3f9c1aa44d59fb21352017cfc9005d1b367e3802e8bb73f142ed46cb9f86176a298cf9f0a611b267ce85308b1f3e6c2c746c79f32163a2bccf970af11b167ca85788d873d642c3c6c11e910ef679383bc87233c941c8451d9e4614742c38f308a3b147479f46c18d7e1b0478e85871e591b0628e8f3a8d7f3c1c35ecef30d773b7435ccec70d6f3ad435ace9f0b8b3a242c5c5811ce90e267238388870f39141c343819c860e022c4ce3f06f916061c685890b1638f42c08e4c8b17162c72d45898b1239a217fce0d05fd0da67058368869f38241a7458d9c0a0d1a1c6c6b3071a163470185c51c2516362c68e208d6737b4358cdd90d4b370c34ecdad0d2f3664347cd83070b35b41bdc2ad1ab10d6667f82ee855b1614156838506f6347c67e8358855b0ab46a5458599ce160e65f8cd285d3314c17443c198a20ba21aac3c106aa160c7f9435586aa3fea1e0c3c10b0a160c7f8458586aa3fe2298c5311f6616147d445318a623ef22c7c58f1f6216147d3458f8a623eea2bcc5791f5e16147d245798a623ee21dec3bd0b0e3cd21dec51d1e850e461c885871e650e4628e8f40871f0e3c2c38f2e871f147479e438987120e3c2c08e54871f162c73143898b1239c21c3c3870712160472943898b1639821c3c5891cdd0e061c083870b0239421c3c58b1cbd0e062c48e6c86fb0df41c085811c9d0e062c58e5c86fb162473542ff85fe0df42e28e1a86fb16347144369877a0da42e28e1886d31634713434f87220d3c2e28e16869f16347124347871e0d1c2e28e14868f1634711433b86760e240568d2307010cee1568d4e85df0bbc1c3837d06d23482177c2ad1a990ba61a7857905de0d1c174833b0b1d1a2e3758b408d1327cc36f87c70c21173e1d585ce8d0f29742518b4482030a0c1ee8107020115de59e878f0aed029614080a5011601e220acad1082915c613f857083bb2d2c22581dc8523000414b83db05211306141814f023a0402004c009098100d631480348d0b2bd42148b42860b0c1459e456399f61abc67c453d893200241e1853d0ac51a0e3348bd90cdd1a0611e8b99048119fe5a0880117b61ffa0efc1df167919ee3c18b3e8ceb1ff45a046738ff62d02330c00710f5196e3a78b3c86bb0d745a346598002222232bca0916950a3e1478b048cab001445e455b8526156a30ec2870c39194e4a58b468ca325cc5a4464f92da2d22326c975169119064a38b468c7f0004148461b92922d1a2e8c0030ba1186614589e68c2f0a0c080435b86b62d1a1afc35f168d0d961b28b4686c70d8c5a34615850201e2259c27f005906760ce8b3e85870014161441d883a2d2a209c4131695105e20b8b4a851b0a34259419983322cfa0c4c1891679060e0c18b3c82ff05fc59e4185830a2cf20c3c1871679184e0928b3b0df5184614186d2840308045a141ff83fe2d0a142c0070509080e1018b42861b0c345a2460f94162d2a306ca0d1695182e3a58b3c8c131d1459e46078e9a2cf2302c747167918065078b4a8bff0a4c5944315862a2d12185c30b168917ee4b88b488bbf25ac5a445d98ff22d022d5ca0516950dde14085de86a300242b142bf967a1c7c539874a854b2cf43c88a770e95011602285ab167902b61bb80ad1a0633e43578cfa815b17641a88ce5054a0d4467285d9015a0afc66b8cbf069e15e4177834705d2163c19d8c5116da314a152ccd119aa0a9415f40ad997602b465e44cb9dde132c778418183022cf22fcc8470be219aa1dac3b513620e5a2fbcb3d0ab214042fac7b107e517ce59f81510236065a288c5a50a21178e6bf87931b01122e2458b4a8bc30f8c139453f801214fc2b145dd94ba300452a458f8b1e31921a8c35119d900be0178fd08bb700bc7e745d986a233ba177c2ef192115e62bc8ca08baf0b1c5a245d5968e226c4e489448ba73eac2518fac892312742488b568b9f2d1c1da889b12990c8674d83211d391736777897f1de1172e1e683ab073517263d081c704fa171e002827a8b8b38441358e0e8b8737946e48dc08b830e4c5bd839c8b7f28e451e8aba8b7b048421f45bb87f613a22dccb43040607f421f806b0a6916d60608547048d067e0cf8b3e8b5b2b345648b58882b2d2c5698ad7168e0a8420a45a7968a0b1c1e2804c883325ec4bb8b58853b2d2c14e8449083116561d083bf0739164e24d814108d51646463859d11e50d5e392872b04f109ae1358b4286a7093411e434983b2075c139431182c205cc47842ed86de25fc5a342e786222d1215cc7390e7609e215bc27f0b210ad639a872f04f10ac65a0880117d21ff2153cb4115a21b7c3fc412f94d627bc2af40db9d360cbc74e400b8562164c15382b5057a34a415c83530692002c09782b705ce342467c8d0b19760bb406d8cbd19f618fc64740db992a32a406d8cbd19f619cc64f40db996e329465a8ccb19ba036c6784349869233141ab813119b10d4e1ab813106a63374679800b1a15164e1568d528563359c6b285931aaa0ac46ab4593857a34941c1838b06f3))) (q (q (ReplayFast.packedGroup 6 0x12401284b291df288450f827c894b129424b8a5891db05540ab8a56830f06940c348e5894a125c52f48e196961b94464c891083522fe31a863904f122f659e878f0e3e1fda45dc0530d3d22e611181f90c991a7e01b84b28d331b6c30241398d3e04e434c48b7969609f43a6889704be23ea45ac2c10be20d8a459c6a90b421ebc356cbd70cd11aae35586ad16b122c65a3889d115f17c424f48ad97b212b2455cb4b1682048c09486e50e9a07c42b948a9892e11aa453c8550b4a12ba452cb3d14f61b9c255489f90a219ba446c2991105087e47a821f11e5222e2d485a5096622260a38b3c910f2cfc02a8b3f094204840a981968de32cf438f88728daf09e415a86f10dad221642e8855047e04f459e41e98bb207a433a47cd968221543e64883855618fa14dcb4b053629ac20d4881807612ca43fc4eb09d121f61268149047d21ee192827a90f3141c5ab48758a1a13a203cc08b00f121ce59e878b0dc20c145e9865a80f7021c03d40a580fe0292438c46d16ad1ffe13287fe90df1e2c13e486b85a20b3440e48699afe06dc6c044838bc635ac2e242b3890a0aca177c7dd09f2120a159c4fb0ab504c6159813105dd21965688b40900f09344038b4090c339ec74747a99afe1ea46c048599efe28847c048579afe06b46c046d785e21b5a25ac4b516911f4e28a850d101110ee21d8bb1087d1ede2d187b70fa521365a08b3d04a6201437081ed0c0d20fe59e86e10f52181a41ec97d0bfa17ea2b5cf5f1ee5064e5a08b47032617bc2b547f58fea182a3f9c253049a1fca41bc379071520d66bf87a11b0120b64fa882c832707240c9861a906329cc52b482d911e1962410c253049a2cf45398304903f0b6c16a8272903b072c0e682729037093409e823e90333b1476648179afe1e646c048159c720a8c71d48139c72227471d47dd888e1f720c7c64d031e177a408c4471015203e44d8a10901b2d2c4f48a6b0dca122a405c25104962d5a404cabf181e2af2403c6e7167920165a08253049a15cc3708b3c83d707ac2b946d784f21b5c30848019dce3bf203dc07b0c29057e77e8f1081bf049c081815f01bd1ffe0aa823a8e8301543a044bb84ce12ea3fec3ab0729058e30281630c0d1fee1ab8a568fef0afc3facbe70ab11fce59e85a314e61e3c2ac47f19ec63ddc7c547eb85da09ea3eec44516ad1f6e0af81730d351f5e1cc8bb707291c6638c871d04f11f566d98dc88fa7168c53988f517f623da3e8c5e906ed1f3e2f7894e8f9b1b842ec4493888a124c21f47c9800209e23e2c5e506ed1ef620d81eb0c011eee11d8b9704811ee62d188f50f6f05dc2ac45978b2e0ada3daca6b0f67226c0b4c8f302d223ea291cb4707f20fcc2f785228f5f1684354866c8f5b0fcc13e88950ca51eae23b85928f132d1c44d8ae3093d1e1e2d28a7b11e51e163018376891f123c2354783938e16942f888550ccd1e0638f873706a62cf23bfc24b04ba09020c4c84b031113f657384fd168d1da62ec81930ae51d9e35385eb0cd517565a38ae30ba902d605880b504e51d8e24d8b448ec327d417882b9056d1d7e0e785568ebb21140c4c71b1081060e59e818317160622393c59b056d1c8e393872304f11d6e2ce82b68eaf0f741ed82728e9f047430b474d9696180430688970dca09f2114c60d0452106a3a5c8910cb11d26422872910811d1e5a385ef0cea072430d4557816e155a3a2cad1157514be59f852f03351d0e16780b50e1917861f085e08e8300dc05a813f0965061e08481868e63073c5a1472d83aa074c13947218236185a38bc3f107de09ca38ac1a5035209ea389c4f309d11c4647288ed0835155e132824d027a091a27ec55709fa2d2a0c2cb3d008206a40c2470f959e27a455d470d8072056425942e38c660dda170c2e105c609ca385c9f113e609e2380cec31d991b465a389b1093d1b0e13d8535022610f2360cf830af11afe7ad8f6e871f3d2c78f838e8d7b3bd478446bb9d923b9235ccec91dbd1ade7508eb68d6b0d1c74546b39cee3a2a2c6ce771d2116262c685888d63376c6f746a59bb637d234ecdaf1b891a5e6d78dca855b0ab46cd41db83b635d2347cd5b1ae917260ed8d6e8b8b356c6b7458b8b0e3e143618f6c8b0f16143618f708b0b161c2c286c11e99161e2c38f5c8b0b16141c786bf1e4116162c086bd1e1516061c686bb1ded0e361c686b91dc10e361c686b71d950e361be86b51d710df61be85c51d450df61a3858b1d190d1e2c0834706fa0e3472045818b0239e21a3c583068e1acc7034583870a1ac46f8438586f61a946ee437b86f61a746e3437b86f61a5c6d8437b855a1a3c6ce42ad85160e146c3428b83b60dec6b841db86b20ab46ae402d801e003413f8053086600b2057c9c30516076a03cc281015e01fc0e680788a631e640df85c889eb24ac2f282810f96180c27a429390ae0a4c4e28a7f15c22ca228dcafb0e01043e28d810e85670acc36842ef856633a417785851a010d6615983590b0633aa017c531005d1b26364802e8d9b14c436647098d921b32383cf7b1f211c167be8f8e8e073dec7c746ff9ea63da237ecf531ecd1bee78a83bc8df33bac78146f79dda3c0237aceeb1e011bce75f8ed68ddf3a5c75646ed9d323aba375c3891d050bfe6fd82fe8dbb37f417f46d99ba637a236acda51b75) (ReplayFast.packedGroup 6 0x61c59e4975824625d245dc0a71175094e1268253100e18124c9c3db1119221642388849113211c42e8855111208fa416c8c110590a6e14c829a8f031ccc3c0475f8a8e1d7a171c7c10bd20b8a386c2d30e1916f628685bc85af0b5c5444971918e264a19cc3ef06711ba62d986e88e3b3dfc7c085690e391d3e1f6874e876f25c45a342b3876e0aca556c46d029620e411d468f8d9e1a3a552c893129d08161028b429547099c5a14aa1919a232c13c421f94e6087a54fc89b14d623ca242c48508fe2d5a54ecb4b159e08a254ccad3157d2a5e1f583ed04e52a563e18aba952717c45474a9187ee18fa547c89b15c6253a546c6db0bb12a2e42a857e95130fac4414a7f9e220e4210cc9f7084d085e10b8219072929f60a98a7780aa12ca538c717110529a64f48acf1585299e062827294c702dc06c4a53967a16644e84a498dbe18424c9c5b31325265e2d98996840b099c1024a4784d61eea522c417083a042c53a86049487073c43a47d1967a2d2c3e889d10e561572520c7d1169528fe1e2839e8f0f030c30a46fb91361e1a196c6fb0df90ca6194832d16ad16de14582ad09fe215c6b4437586ea2d242e68b4680b7016c2db8b3e934f3be428ec9a71e1a147250bca171f0128e66bf81b91b0128de3358bcf0cd921be3c7886e8beb35fc6c087a90be923160f7827c86eb3bbc1ba8ef08bff2b742ff415f9dce057c1c8432d9d360cb474e43299d3a3a6c1948b44865b0cb45a246bd8d7a0e3a013c8c5004d281e59f8155140d28ce4da89aa94630e9c5a344fd89fa2d02517c44b023210ea515c145028e09ca3e8c6e714da106a16ec3d50fa103d616e8b4481e31f7407880f50a6928a6064827a944f37246ef495b967a16944ad4a2581860b823f8c6c7134a1fc22bdc57b167d288e0d4818a915f22bc5a3400990ee0022510c05d04122d5a50cc437014210fa50aca811506106219cc33914270a541628882941f00e4505487188e621c2506c24316f208ea0e8c1cf03a22ae2505c2730a5612ca38ec45116ad1ba638e8570838b37544138dd6838307040e28b568217042c3748b3c941326947b14a078936065a502c11f0875280e2f6827c9403125c21b49ff892e10fa3a7c1510e9d21965a389ff054221945a549ff968e0ee41b249fd908e17c433349fb91de000c13d49f395a617624f8cad11589228e451843693df1da447749e794d622da4f2c8a3088123265a582790e162322345c68b1681278e13a81968d171f0c2bf410b82161a2c5a549e187560cdc3eb49df91f605a412c827c88db07445a141c788da123a0dfcd7f1b0206fc0e3827a8aab1a9c2aa49dd95a2100c1508b4a8227044c30b49d7967a11d45a586e714fa18124e8cb3d0dce29b4302475d90da1d7202dc05b168927362a7854515750abe1578b4493930f343fe49bd8a8e1c3a048c0950122066a4ddc70b0e9526de4e189cd16b122c65a38ad3116122b65a388ad0c810af617c8d6b167e2cf46ab8857057a35cc6c446c987821b222c3c9310ba60ba440982f90b0d1bee49886fa871f174c498838e8d830f0436046c587821b122c2c2f90ba624c417488130b0a3dd228ec9310a391b3e17c86ce8b13204c2c4434785f2204c17483471d210e064098380870b0be417483851be90e1e40983868dd7204c375433b85f20cea4d9c2f90579076e17482f903b502b617c80ac8d6b0ba417c88130d690dee17c82e906f50e36174881305f20e321bec2e905f2204c1be8eb68b930ba417c85c88b070be41748582935b0ba417c83851bdd0ab617c82e905590a2e17c82e905150d6617c82e906b104c617c82e902611b5600586d48e130f04384402f878200ba366c3c10d99163e1e0858e8d8f0f0436346ff8ba61bfa37ec5d30df90e464988390877b24c478b83bc934f174c7a749a58ba63d424d1c6290c5a09e244ec9cd0bfd0a8e44e82a3168d2686314862d05e1267e08f861692e7211c4b9499d829e054c139499b8242080a4ccc243170a09124cbc6210e6a0ada4cacb4704f225bc447849e9327188439a87269323056c0ae8272930f1f0c5a18265128a2e14121497f8b8636a46d94975824e16c40bc48279056209c13e497390da1ccc42049718c822fec30d496f923e248413c48af936a22ba326c2af0c9925b62a88b170d010b3616682d104e50d4e0a2835286c32d1c1d583608d5f33ec3578cf892d732ec3138cbc8793152c1e4492f8e1624bc13c496382aa2586132824292bf2cf42cc895b90aa18124abcf7f11de3e024a9c267015209024a8c2e905f20a2c27f82ad0bc635aa4a6c24d0292091218ec31b063a2d5a4a5c3c705520c5241ec83d1691252659f8265128f04840cf49458f862d0c0e882650489250e1908e8f127f39cc73d493d9d4a3a9c1908e730d6524ee53987fa927329ac52f4935908a2d02497cb4b159e1b4e449841a80170be436989351ad22054497800a926b0cec005481590ae35522e9cf4513f23d1a17ccd1b0ba6346c68e881505f22d0240ac10b1679174e5a5868b1a390f062e98b4485d30ba42d483c09027204c40a8b4692633c6c4e78f18925f0af405647ad8f5a2d1a493c0a904da206a3f9c24d0fe61c7c59e49238152051c45d49198292244624a846a921b035418949098bc6355a480c495086d23fe05b87fc91fb07ec12c8650804b)) (q (ReplayFast.packedGroup 6 0x2de64e789b5072d2dae12e82468f1317c43c44a37862209ea4d2c4ff12120be249ece87168a39f4747893c893f226c24f49759132280a3ccc7990f4209f24b5c5150a1a2b0a4a8c55512ea16c4351cbdf0d4524c655089d91355245e6ea8dde90270a1c13e45a9938e26520c0ca370cda16a40c046cb8f8e1f2c4ca45d38a0a21fa2dbc24904ba090a2c5c6b50d6d16063658518871f13ac2778b5685f32dac4b585b685d3245c4b58b6b134a0e3c40982e905f21604784458796d625ac4a8457996d625ac48b89a50b0d0f0648b8b6b12d626941e082f90ba624c440982e90b1615e22c2c91716d625ac4d285848d6f245c35b434796d625ac4d28346870b25ac5b583848de7245c379451f922e147a0edc96b03b51ad64b58b6b0d690dee4b58b6b06f50e3648b8b6b12d626941c645c992d617222c1c96b16d6160a4d6c96b16d626b2156c96b16d60ab2145c96b051504c64b5813089ff2dac27f46d596d61b52005cb6b001636946de44d596f2135228ccb790a312ed648b8eba97672dac6d04bb196d6367a5c0c9171d791e264e3878896e70f445b9439d872a2e041ce41b387a206ca5d7c3c501820e4a5d5c03b0059185e01d80be8223044430b4ba990ba14b21becb6b122e25ac743837c974f27e44544ba3903a155a5cfcb0d050e23ba5cbc00716ad2e46536872914ad2e3e5868438971b1b7c56b46a58d4a0d3a5c3cb3d00862e1a5c4cad115292e1e59e8107170712240c04b7f94d627a452b408f811e09ea02fc07300be28a25bec5a304f92dee4f4893896f33f4c5388fd4922f3ac45bc8eb11692245c7594b79968e0cdc7594b779b9e170a5bac5eb16e61fb247cc12514e210ea27bca7309ed1fb63358bd10cdd07ae0f881ea862308445a14173862205cc60088f883671fb42fc866702c206ca0a1c73702862cfa5b9c5d9036619d25b7c1070e412db65a3890f136a186a5b5cd9508da365a4bfcdc11b9a25fa5b4c0b7075e0e52481ce9b12063a72591cf731df22c8a1acc96b0dfe2d9c668835896cf0ebc59d47f19dfa1fc25b2ca091eed2d8e1b48de31bed00fe1dc803e96c31acc5afc6b10b1100fe01f82f296bb0a842094b5b9baa08346eb4b55816e04f41268944944f08446d48dd71b66289a5a9c26701821eea5a8c91316912d3e2a58b08969b0f14055839696770f14055839a946324b4492891314620e6a59cc96b19ca1abc1454b3792d60d6259acdb51b922c0a599cab71d25159e5a389c70be2159a3f8ca7f0fe12cc646088c704f12cbe5a58a6b0c011efe3df87c104f10d66357835882730fcc4aa895d02712cb61ce8b8507352cae2f5856496530efc1d28396875b0e8c1d64b27869e377c6f94b2589b6134411e4085810a09ea591c51d1ebd2c4e5898ab896432d2c084844b082501be1ae806f06c92c765a385f116312c6e08f8100869f26941a74589934a16221b4c9a506d11b764d286dc85ff269417f46b5934a1ad21bec9a506f92c665a38ad3093d2c4e5fb8ac2962318944dc89aa935326a40638394951b2d042f88a8c8967099411d40bf817e014425949df89e2156a49bc657045207c413e406780c6019c0fe44438242110a2d9c05b0b66065a48dcad312262af2212c91b084924ce3118847108106560ca89371266277a586c45308aa09ea585c82716812c264b18b790ffd2c166bf87b11b012c0e6f08da90d39080622a8200918b058c462860681b73a6c74e80db10f5196e32d8bd30c0d042e0858b408f5b049c09587ac96032d042f487cb0bb1084e10982029407280c5a34aff963627ee3e1875c8403114c4fd40779686099c100807703f9280e50183f891332d1c4bc8898940304845004afd802e00441fd4afb82ae14a257ccb45062a2dbc1734af78f8e1f2c13c40d59d36035474e4af5968a128402c830a95e712842144af1925a2ae2576cb3f04ca055421749a59c0221746ff40ad934a02b45758d72815b02b46c64aeb9afe36046b58b9f1ad11c9e316872695cf2d043e18ad30be2042c42385d88ffb150c19987fc896f13f425b8ac0813f027404f8362819b033405d83628853143421446579696195c5fe860c95cb18cc31b827894bf2d1402c83c50615179e0d581a716ad0dde2f383768c9f2d242ef8c050c9d295652f8bef14a92b862a58155048d2a365a08ad310aa1f1c5464adf9aae1a3c59e8d891b16215c6b485c495bb02dc126852d8a5a08fa56dc3c5103e14824c1c2c715b51e2e311884089b3260c26c46e3967a1e2c3718606925b24b45a44899913222b22b8c0f90ae10eb61d68b5695b70e9c1ce4ad987d60fb4533457186ae15c23fdca6d0ff51b6636c8dcd1b812b5e5a58ad108352b564d8891b13552b2e5a08ad10ed1064633481910ccd242e319863705e11bfe672896b02611bf674d890b1d391a6634f8b3d04fe12cc13c80450d310ef61de86fe87030ef437e434f869e0e0219dc33b1b1926960568d8e8dff269437f4389934a3d921c3c38710260e247424ac7870e3a0255bc3871cfd0e46789839094cf030c5334a718a2a2d0a251c4a31689217642e8b409377005453842dd81f60b7207ec0fd137524be4978b4a92e7188c4b9484d849a21323a3c7471681223616a833111192a4e4e38a9280132a0c004486589fa21924dec5511379275e23e89d695132d0c28a899a830f) (ReplayFast.packedGroup 6 0x120c633c8151835319608b81a2806700cc2ac4a17942e3dfa631c3c3072d31865a1850d024207f24cdcb430a1a266a051c09d0146137262fc47d0b25120e3478c1b09062a8a2efc2af0bbd317608b844b087505460a8827291e716945398b3111e51d0e02a874298b7244c5a44c179bbe0da24fecab7182d19a62d086a90cd118b631689fc98af2cdc62b4c05835a17422b3cc050acd316675486f2903702dc40d4c578d1e306a003c6fd000e0ca243ec0a910f9315606d828701a9314e1d287dc915b22b45014c1f968a3a1c1908c1e8adb2cc42b6439d879a0e72628c3f30f3e106236ec2d50db922b644a88ac989f271c58e438387060d5258fc8c3163e2962626cb1f0c761a8a3e7c7cf1681312e0e98b1a98932b8c2f7434f9b820d3a5e9c369070d17be2f78bd2824f048c09343919df20e42623ca670a5131162aa87ec9877052456e4c2b958e3a4a4becefb0721245e61580d48f9f17c442381e88f2f25f43e745ed8bda25f44a7437986f20e2a28cc519122d1e563ca879716b127f64e3859b13f930a645983f2947f0b1c51f4c238262171260bce9317ef3aa457f4bdb9db21ae21cec3a707392f3619e833f14ce30a25dac08b0c291b167b08f731f1a1b1c01783790d8a0e2a4b0c13d12c12c0e3cf85d092073d847b98f8d0d8e00bc1c183550d8b2d843628f871f12137c7aa86be86f739cc27743259ad22cfc6ab8b3d182a13bc481832506f51ace7748efc89df16345da8e870d650dee5fc837b16bd0f967c384ee83ab07541f2465397b6194a328c97d0ca10f965a1827507c914666e08b43184614645814bb38252040c5014bb1982e35fa591cb231f0d1046515841084033dfc1008f808f3335fc3cc8d808fcf16c433d46dd867a220a0d9cb470fce06ca1d8c9b507610e1e36e838685ff0bfc1c346eb8dba1baa5c0c2ff0dd50e0e26a838286f313541bc46f397021bca5b7cb811da52bfe5c08ed086770cec5d940ad815a2eca1b4cdf906d12a8e6c58bb0948b0f445e649bb882e2912365cbf70d951b5e57b86d6893f127c5a349a98f862a8a3d6c12d0f59261e2a889a8911b18ec57f457181d215c216ec0e905b91e2600889ba81fb03e407e453388da261a1f3c3d7028211dc454425790ba095a12ac3e716dd029e2998254805b029c01641738f122d1a0b0c16102e520b61ed888c8fe3247c416410d8216043205ec1470179162661d85888b5f3b9c3f845978b5e165a4e5c33307561f5a09fc2d1027d17fe4e585fe935b26b42c44617858e0ebc5b38bbd169904fe09f8616899b07f4035820287630ec42668b788d4b377c3524c439b822cd24a8ced91dc5049e0938950870b0ccc193434f870a0d3a2dac1cf04ce16d2620cb4b14d6226c20d462f8c5618bc13c4bdf87560f343eb46a393b2173a0bcc5550d4605e2412cbdf0f5915866ea8dd70ac2209261fc4ff0d2d30f61638552987736a44d649838666260a48dcaf7123500c658a88c313b200c261cc547187124c64da8625126130e60e78b52857b0af45d84adf95be2ec25dacea7176930de1788c2e986b27e41ec8c2e970f2cf41268145170d30ce73d8c1e8e8f2d041e886cb03d21d1a537cb3f1ad6215c1be489d874e0e6a42dcb0714de216c44e4bab878e0bca5c5c2cd1101289e2aa856f0cd920de37f8b37124e33422edcf5f0d8e3dcc0178f8709aa20da28cc4ff000a289c0df44ef805e1b1426a85db070614641aa4417969610745c58416890f13f420e40bd817a2eaa12ac48709de0ecc12a855a9863010c24483af059a0bca617cb17152930b62a8854715762b4a615c28901b51ac635885888f931f245334c29945608f251bcdd51bae08361068a3696df04ec5b74c239b82377c5818c23038908466ea8dd7038a084410685c6984f37546eb8211041a0f1a612c3891eed1ac660386b0984720d427f4bc39786199a610cd57167a2cfc6b588571821307e7478c1497072cf40218b8291771bfc59b88bb19a103ce07980f092470b6c4914c1d85e20ad42ee4b0d9bee0da2514cf7f161a3e02030c0611451306e6c48bb09833051458d4c178a62360260acea51769304e56987cb157530462e284fe981b3b347714c0b89fe36d2603c4ff0d391bf674d8e9d0dfa241c5ac4837906e300e3628b618bb6146235bcb610d6d300673e8e8e97ff3a945da8ecc864b3a6c1928e9c927b24f45da449f959e127a5fec89b165d2fe66bf8d81037e0a1c3cc4bf5959e2b125f9cdf3069d2fbe13d83c705852fb627f8db51b91160e2c1858897d7168447a4b9f9efe2e7c7c0470d8ba6202a028c051014e1c325eec89b14d62f725b7c1d316dd00b601c802c8b9f26c446189aa832b0ebc5358ae30baa173c2f48b310329180e13c82e38c060b8a5f3cb4b113629ac571841a8d6b1ad41be86b717c30c847394bdf97b6148a5eec6e514212f6635986b68fe71fcc2914bd392fa0eda212cb1508492a565698a948afb2d04571857c979f162435883119baa0c446eb4aa388da2a8c11d4bcd968221543e687478e8e09f24fdcb1713f52f2e13380c104752f2659e85a514e61402371cb3d0e3e29b43714825904a2d625e3c49516891a0e2aa86828977030425d4bc5967a1e3c2cf8558934b35a44d28b3e978705843354bbf968217c41534bbb939e26d41ca4bb9936a199a4d2c5c91349)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1c4928f93125a0f241678b430cde2cfc47f89291812329c64980f70ec627a45a08af715a21b7c64d81cf158228b43888855167a11f465247118c1a08a40f587110cd1326e5a086df15a22d1c7c98b3f04ca055416788ff0a9627a4121885d0ae61da45358711193532564f48b3d14da322c54588c499272d1c7c98627079119be3378283124a3e4c4898b47125a0f245338c95168919be6538763125224ac15a827916823e4c496892512262d1c16788ff0792031c3378b3d19262d12350c55504fa17f4350466f93d229b43738855151616643a8886f0d4e17ac3374ca98a962b6448847638ec62cfc489892d124a2d1c7c982cf07920314061897109620a0c139829116891d8e4898925125a2d1c7c98475059e152c1e480c5018605542f0876308d523fe2a588fe994f24947c982cf12262d1c4968b4b08ea0f2406280c30bc2329c7c9892d124a244c5a383c912e212c41418a67192a2d12653cb3f1532126c5a24ca582aa152c56c88a8883b32240b68c7a869b013c0cd40f386960d3420e40f181e203cc077853483f72cf442a89d083f307e40fd88f699472cf4650c6db12b5327e2a58c9e8c6f0f5c2a582d90c6d327e16c8bae993b2d1c1d5807f06b9326e5a586df15a222cc49b4c9997a223da0dbc1a9036d1c9e46382b90e4d325e133881d0475325614a82d69927152c1e48ad90cf93246393805b140e2d12023c19f008e065a5cacb950331323e1d58b3a972327a45c84c6998d22b7a037c06f00c20d92545cb4b0dce2b44114436386c60b045458b40991b2d043e18b410dce21145654a91952209ca345c2c10d15322e3738ad10c193226139899d00aa068a148c2ab0521321e1548af290631ca44184c6f98de2d02247c1490b6e2d5c238848e990b29ac2af4c119ad22cfc59e8d550bc630424c6c985131a2d62502c50d1409320e05b89ca8d83173476246778cee09ea35fc6bf0d81320653a8bf298ff3bec28e49f18f8627c24f9c9f316812be613d83c705522be263ec6e715ad199e0d28115033d07ae3b481eb04f9104642e824d0ccd076629587bb03b21042219c273086631ee4ce8a7698e72cfc09e8c7298d31b3c59f8d6b1ae631a2208c24d082131363c981b1167d2ff607a88c30a410e662f889c7129d0e4e28b89d90731018e031806507252e8e5fe8b4a95e303d45bf4a75966e1b3c6b98c1b188528062d28a7b0ea126b659f819f14321c5247eca6d14ad170e4e385ec85c32cf459f81411aae26cc05688571ad635cc60d8db91b5236cc6e785c306d2310c5a18c21174604c4006800f006e0b8467248699b8226b2170c27305c202fa195c9f907b231020dfc32b051902ee6bf8d81037e2cf42f18b3f10d202ea018c9b9124a00c2478c46d09662d0a0dbc1b70ab114be0d4804f0a5d21ee533881d0965204629c854116ad1e9e1998af08e632d0456886728e1b099c40e87ba8b2316b42c8467d88fa246231bc4771231169e00c801b003a169a0acc2d9162e05645a0863713f22a544898b488c6f31ec0ac8b41162e18dc62d83ff14e21f0c3ae815509362d0c1328121140210bc155804f00aa20742dc46778a6a0aa42204653938e1694332463782b22d0458b8b491226242c54a4027804e2c420c4c86d031114fe2d285588a030cbc43d415982b22d043e144a7860a20fc0cd415982b231345a4415998f60f7c58b849b0a861ca43d5815508d6056423a89c70b4a29d4288878b0a0219dc33e889511e22d2448988fc86830f0c285853e82b3056463d83df0a8605540e3849b0e522c5c5a088450e6202dc5a184a7165216f413b881082b3150c63d87291682211431986371692126c1ef815508d629d40ac86dd0e1a0d043d388c11686194c178470d98f60f7c2a1863d165217041e1870d168531364878c4c98f72d045a58ae30dce2d2c4f48c4098f32aec561846d15110f4e1e981fc98ef0efc18a4a7985561a122ffc51f0de90c6653c85fe862f0aa418c831698eb0aa421c4c738bce067a638c715034502d605a839498df17a42be46fb95a6148a019c97b00651a0e4e386fa8a03188c42585010d0531b6154827a8ca7223c32986588cff2d04370860703da19fa4afc95f04f12eb6462860c8d07212c341415985b20562570c6a117ca1a6a3c5c84b0f1527fe09089fe9533055454c415182a209cc02a842e9533152c23540bb836209ea04ec0bb01390c3e027830e8a7b2d2c28aca6d13d2106a227c451089e2d5a019c97707e6168c019409d813a10e20acc54b02b10ffe3e18a98835f06bc5ab415982b22c5c5a4891307fe27e454a8b4087ff0ffc3e18b4087ff14f424d8b1716860484570851508760ffc0aa846a91e7271c4794ae1969205644898abf15a62d0229ecb4902b22d2c48989e9185e2d0213bc51304ee14f20acc2d916820a8c0ac89f907be2d2c5718a4082b3150c0ac4653855e2bca2c8c28f16b105665a48159121e31320acc159093616445d6815508d516460ac87290f562d245a08845054629cc4ad89c70b4a1b8436d855911e205dc4e385a5108a164447983d5006a02dc4e5852307e6194a202c40508811e9e1a082e30c060a0c1fd80b500aa1a62386c0b702aa09940e781c70e1a2b82301c3d50c0505665a58b41108a17c42be87c282a305640a844198f4e1062635c7930c0d115e22b828c98d3) (ReplayFast.packedGroup 6 0x2b022a9c91313c22d1a0ffc0f51186154c5a240b3816600e442d41a1967e067c5b881a080d301a403881fe90271ea440980ba86930d242744af1858e318a576c7290e3e052c2598b3e8ab709442ad4acd828e2b7253ac9e914e92b0659e871f10de1fd2556c4cb00060d8a06ecb4115a617c433a40d18126034406e8b569523021408b827a950b2cf45a586e714da26941ab8bac8e171c2c53acad10589292e1678a98945b29ec4a344b989fa12e45604a078286128c5f8852e934b2d2c3738a6d0451265e27e8acf10ea0ccc5a349818a1a0f64517494b929609ea4b7cc8d0dce23143ec489f8bd6227a4a3cc7d169524d628e8bdb1df518c648989e917e9105e5a583d9169609ec29a84168bf32c5c178883087972d1c31889b5108e17c41e585f8926309d402c81a291f72cfc24b894691eb326447d458792de2a5215bcb37056d0be62c382f916791fbe42e884704790cee19d8d7f015a26cc6ab8d55173a3602019c033167906560ca8b4683671fbc0d948ad968e271c456415182a22cfa42fc90f12610ab61568a7490b7004463d47eb855a320233fc67f16791ee63dc8b3c8fc72ef45e646a3921e1a8a393cae317b910be3e1842e87c303fc1f040e981d21c9a345c9350d151f666458b4a8a5f14bc59f46678cce2cfa3d8c2d915e1062631181888bdf17bc5a347ab989e2d1a3bacc49168d1dc60958bb28eab128c54241d387e2074c4cf42c59582302455d4291858a0a423a0c2db0e810c6642f83188e232b3442d46dd87de1b72171c91505c50d8e1b18eee8907120c56f466b839e16da00ec01d003202ea2e9c023003e02ea195c32b0b79170659f813d1291105627e8ad3082a2d1c5e08b5c830319ac42e81808a1f20743ff44e585aa0b6c40e82d5103e28ac58d448f94e61c7c271443d93d23212025c31500960c2a1e5cbc316e50a2614484ca856f26946084085833e011c042429b95ee2aea05ac0b5168103de42e884b048102be4c089d5015d02d605a80f7167a29cc494892b056a328c2d282791662265a07bc929125602d415a8b43125a3e4c5a28b41029225c425882f10dae2bdc07b863710ee219c5ea8b41085e0a0c7c9854b169629ac56886890dbe216c3aa8ad70c1a08a4151855505ae299c296885d0ae607ac138877081ef02d47c9892d12262d1c5a2892b168225c4258828305e203dc533871116961b7c16b8ad1053503de48980f7016a0adc7c9892d124a2d1c5a282d91252302449582b5168225c457b842f0dae0bc4258854b0b2a05245a1839509ca143c1d483c30a5a217412483cb16823e4c5a28ad10c6e2d2a1e5c43d1f260f2c0e783df0ba6123a1e5cb4b14d61a2436f812507961834227849507d210fa21ecac1145a293c51e843d0c6e17023b8c5a10ec70bdc2e847118c6e3e4a2e0cb41169622dc36f8aca887b168406f88f4885f2c5c4b943f588822e4c21e42b7968a0adc5a18265124a3e4c2a58141125224ac05a82b5125a0b6424d8c9f12e212c41788283024218dc5a58a6b16821b5c3448ad10dbe1dd420d822902f20a8c311862705ae14b43ff887b039a29dc0b68c88856f3e4c2a58929125602d415a8771168a0b644b884b116821a241f38b4a8337152c61d40b5968624ac4948f93167e066c15b814107ea3e4c2a5819b168230247c98b3f168a249416c82b7125a244c5a38b43125624a415c842f0ec612c405a83e716950fd61788b3f1f261c9c1328710816b0a0c3e18b171f260b6459f8a6b15a2292436f8ac10a861e24092805b167e050424d860d083608a40f182a30f560b641d585c1016a0c1c1fa863e8f57188c423855504ca1fb40cf85eb035a09f42d0866911be17423c4c3df0f551d8e02d8726885f3e4c59f82b702822d0c132842e8eb717843d54503967a29cc2d285028c230ae413c8b3115ca1d6a15bc92b1252066c15c8b3f1f262d0c13282b7167a29cc6518b40856f09e459881211921066e7c98b43125624a430882791662066c59e857100b62bb20cdcf93168a2cfc0aa8b4303362d2c494892b0c2209e42cd856f04ca0adc7c98a4b16862d14494892b0c2209e4528827f167e05545a08ad104ca152c60487890a661d8c5564789967e0554132854b09360b645608afb039e030c4cc83f70b2605bc4a443e38fca1f8c3f6419b8a960b6459f819b07c61eaa3b1cb3f02aa126c16c894902de32a2308cf93125a2d1416c8b3f02aa152c5a1892b181224a414189f716821f1c1f0819b169629ac56886df15ae0a8c3088a5115821e2462346119f262d0c5a28283125224ac4968b3f13ee2d041f0819b0a96055413287c7169629ac36f8ad7054618440928a0700aa0b5c43d43e1967a0d5c5398ca083372cfc13281550a96126c16c87ab07c221ec5338a7700aa14b40b6819a8e632f5c398471180b610ba337c7b10ab116661d483a10bcd105e14f841681ef19bc07b8925122624b459f8f9308fa0b3c5a38ca507910d8e77883750fd50ade7c988c7056e016c21740f7994e24a449580f7167a0d5c13c859903f62d0207bc929122624b44928c091256329c3378b3f0ec63e4c1678b47074e0f2459680f716821f6415c8b17168e0a0c53382950a2e030c06289e91f260b3c1d38ad10dbe211c56083f715220abc1b18f930a960b3c62f8b4486c72cf464a83630bfa263c24640f79226)) (q (ReplayFast.packedGroup 6 0x35a441b8d5488430b240aa84208d5b207458d82728cdb1ab43364bb5967e2d0c24b80a0974f2174422824093c70de42a78382906704b45854817903a2ed2331c91307fd065e5ca819681573a1c5a286ed0dde2f8455b40a5814a355c42a8b40814b029442a8b40814b2cf433180ab1692244c5a3892d13c6120c0988ce5166e334442e8b451246323c16a8b43103a0292331c8471681197e2d885d08c972b3438640ab815621545a0414182822e9c23b89e916950f4e53883d28157313c419864b090604c46728b3719a202ac4d9885d167a0af42378d691ae6306c32f80a51685197e41a8817166e3344331865f168e2d0456983f9169102960558267014a051c12240a58156099c122814514560f340524c4f908e2d02419c64b09062cdc668813119ca2d0442a8b3d168620744918b448f0b0ebc1638b4c8c97192c4238b408c97313c15e8c53167a278c2418b3719a2192c331865f13661e1416a8b448f0b005c008813119ca2cdc66880ab18f625c42368017002200543c283cd10662d123c2cb4718fa1e145a44c7d88da0bc46168b4098f7272441b8b471ad235cc60d8817106a2d241fc8ad31681314e62988471681314e62782bd13662174241813119ca2cdc66880ab167a11bc6b48d731836005c00889e30cc6197c5a08b45078a314c16a85ca98a720d440b8b4715a60fe45a4446f827a11ba627c85516812bd65a283c515e9278e58a89e3189e27645a44c4f89062cdc668864b0cc6230c4d54c41829214b25eecb3f1ad2178c42144d392fe2c32064cb3f027a032225cc4fd0972134c404452794d6224429344c594e2131455c41139322044a5d9c99d09652e364e787d696a32d0c1f480a0856f0adc34e4ae181922cfa562cb8d16950a26144836281432cfc2de8429014201aa519cbdd1ddd1126154844907e9278e4928b48935b37046e446ed8dda3a1c7494997966e17124b7c121189d24ce59f812113c5146628c8bf290c7243c51948439ae6306a300c601169520e65a8896a820b0f740824833903e323a30ac07f0c2920be1ec8a429027052406089a916811e8e1d98c528f3b2d1c48784ac843f169410f46718592044a31ecdcd1bc514fe539853e8c63157447e460f90ce21dc5ac44dd91863212255c6db095512de0028b48847335fc6c0879d0f462d6211acb05102508c62f88670844b15545d9411596962d045688b3d14da2694422896e8197210c43140c9822a06940d04005968631ec090860f03662d2c11c82350462089458b89e9168a128400288390e721cec394873309622cf44d68996800b00142178b408147013c0d481a2800b2d140d98b4b162e1ec463d80b701822d0c0908c410c1e08e411a8231044a18f4627805b12662b145a284a113d22c5c00282a9014615540bc84dd0d0a20cc41780cb019218c44cb87ed088624b416084b706bd2b1656287c3168124ce1128235168631ec0908b45189e016c0d98b4b162e03046208231126620cc56280050aaa2b8415d8c6114ea2d02499cb410f8624ca562c4a100d629d45a0406b96860484023899b18c201ac54849979572265c5624c7b967e10bc5a04bb3908e2eca5cbc25f11e926367778ef106d62e5c4c64af5968a0aac57a4c4f989e2cfa401c8031679318e2778ecc98bf2cfc08e8c4f8942065a304cb3d0b4a182240cc5cd103126b659f8a71151207f403589ac98930f345094c4183662d2c4f481b3169629ac5a0884715a21f0c455494b912e09f2307c60f16810c3e5a283c709420c3c4a54c3b9662295a5f8cb3108792fa65a28e8701b61bba307cbf10f8518063008be90c1d2fd63738750869f36a41a74bf183662c5c06180c516961c5c53a4bdd931a3bc20d9c0c3036603143ab4bdb966a37025eac7290f15171e5ad85c703892f3636d875095932b24574880888bb271c22e4bbd808e09ea5d9c5eb0fd92eb653d86e712b5044e23a8910820b04140894b9d88ea22a20d9c1b316891e164958784972727dc17884b10f092df65b98b4109ea0bc25b9c4fd09e60b120d9c1b31681108623a849b08d506ce0d98b7d085e2cfc11a823116e6117c085842096fb2df45a34083968e13e41b8835a80eb020c03a81a0869b2cfc0d4834c96fb20b45334b73820e1302401c5a50c0906ce40180b7047208c431e8b431682211c2f887c301ba27cc2868b7d1692244c4e381b288431c845a1441988421062401c803085e2d02401c0b715ce2c5c1188b3f0982299c0008b4912262d0431688029447166c54f49e78082288a431c863061126f615783f491e72d0c09085b8900708643014111820a04422d5ca7b0b5507960f281ed100514c66c08d7f1baa375c188882b0a6122064f38b4a8933230c5bf42d386221262028c131166e33940288cd0829b05341698880818f226c06387cb0f8e23ca341c54b0aa22dfa063c89b15a21b9c4f48a1116e21a0c4de80c716e62e4c38f8a4d02962cfc55d852916852e4e3738b7111362b444f48683137a28445b98b9316620a0c3d588c3018e03d43738b430ca62724566895a972713d45a44b7d86661c4a5b9cb45118e230456889e90dce31045b88b1713e22d242268c3511f2107c30140c7816e031c3c14b7192262d22329c78310aa17c45f1865296bb2cf42d288a4893307145a1800316b609ea1a0c26909320d0242dcb3d16fa) (ReplayFast.packedGroup 6 0x13d45a441159686235c4638b45110e0ebc08a892d0f560f3414182bf1691045659f8b45094212dc4618b4310aa169453987d7169208dc27a8949166204541f042bf89ea09e208ac6db035a1d42016cb43005a00c45a440bf8be22c62016c02d19ca04c41a9834b168a02dc1d786cf015a0afc2a381cf0fae155c57e833f18fa04541ad8115016e00b4672813106a60d2c15f8547168a0b1c1d784cf05d61c7c05f84aa86b737ac5d982ff1822326208ac02d19ca04c41a9834b057e2d140e783af022a2c5c4b9434b8d9e02b43e18c8d1bd60bfc586854d09062f745aa8d54857f153c1a98b49057e066c31189fa857f0bac5a28353057e0d2c0168ce502621b3c2688b470bae122453982bf0696010c38f82c7016e0ebc5a3833506620a8451582f309720b1c02183af09122d1c15082f3049a154453a8b7316420f1c040835b14c512e656e8397162e27ec180852509722b922ebc33506622d2c5158a750aa22c5c56e454f805a339409886cf015a35542418c7d05d62d141a982bf0bae00b467281310d9e02b46aa848318fa0bac1a980b70a9e00b467281310d9e02b46aa84831b7231f41758b4506a60afc19a8331022612ac6f582ff161a25fa2a7c3c9095637ac2a745d7968e30bc6f5854f85fe153458644ab94e6211458b89fb106218cc46e84ab1661044e163854b08562c5c5c48b4b07ae044a268c0ad185e30b46f58c8d15ba0bfc09e8b0d17ba153225cc28314150d6e039835a8697010c16380b7075e1f5c5a48551185a2aec53a8b4709fa27744328b4b01020d2c2448b2117550afe539871f058e02dc1d7892d0fae2cb45a4854b0a8e154449589131252302452b85dd168e237446b88c71662251c57b84b905061b6c20f8993054232743ac8273057e051c34f830118610d4e0168ce502621b3c0568adf18fa36e41a987c3162e25ca1a9cdeb05fe2c344bf4115849a02dc08a84d106a61f8a08ac5470fad02fe6e086cf015a35542418c7d0bae0b3c05f8114890f0934620442b9bd61b3c0568d55090631f46dc82ff161a25fa175cb45181e00b467281310d9e02b4215802d19ca04c436780ad05ca37ac175826517ba31f46dc82ff161a25fa175c02d05ca37ac4f48b4b05d612241268043058e02dc1d78ce502621b3c0568dc1191a0bfc586854d17ba04f43a082451b5220746db82971b9a0bcc6138de288572b7c63e842b070e2c346f587c312e510ae67281310d9e02b456f8db912fd0bae0168ce502621b3c0568b3d1aaa120c63e8db905ca37ac17f8b0d12fd0b9648589fa8537169c5a283c5169601642508a5f062623cc17582e50fa610ac243402d805a25c464f82f0817f05545ce402d817e00b414d80530a9e178430b8683015205541368927047e21745ae468397ba02fc2a785e10536014c05489b31aaa09340a4852d1685185e5f08deb18fa36e417f8b0d12fd178605f888d0535175e6088db912fe2cd45e9454f817e0a6c029802d15a2153c4928b488a9f15145cd854f015227345c4846d1686099c4a6824510ba2d7214dc02d15a202fc1d7871f168a185c3c282c716761a0c2a8892d11820a6a210cb0d05fd00b601685d7017e36a401680531696223436a8deb17c236dc36c82ff161a2d0c4bf826710fa35544d9848317ba2c2402881cd0bc210845a245d78f0a2d12016c0bf005a152c029c71f106d00b60168deb1b522d2c05f80a9075e152c2a88b450e3e29cc1e282c714ae1494343839b118e2bdc49685a7185a13145a38b431b82099c1138053176a0c4c6db8c8d184e37345b182fe844f2d0c1988335079a1d5c40e8c9a805b2d2c05f80a90f8608dc1198227162e00b405f871b0a9620da016c3af0bae152c27b8b451692128c0168b3b078a28c42d38c2d098a2d0c5a38335079a1d5c64dc11f0b7120de53988368537231c14d4c9999262c3241bcb151186295a05fcb43017e00c45a440bf99362b7c2178deb1aae26cc0568b3d049a02a46e08c8d05fe2c346508971015a11b40e58da91b6e37346f18531183635cc6b48837027e326405f82f0994311bc6b48d73183614c46f18dcd1b5236da14ec9f913d20a7264fc4f51691326e2178deb1aae26cc0568c7d1b720bfc586897e9933175c5a28359125a0f346168b468a9b36e44bf42d1859e153205fc4f5169100e601c815305a202fa64ac1310d9d324e6dc8db516ed324627a8b488aaf1b3c2418bdd0aae35522e3c311003a2c142e34c8d80161b646d48db698fb002c6dc86d893e7002c4f986d8976b02b419d89b318fa35a24f9cda91b6d04764898b48820304740804411938e166c20845038be227ca0c8cb3d0322140c10f827c8cb7196c59e4787966220c226bc5471905133e26784d7072916165a58a6b15ad15e62c285791f111afe35f8b60810f213c330407d80fa021c19a81cd0f0d0d462898350972b2cfc13281cf02aa2ed231fcb3f09420484640827500b22e52202c4050c7d287e2d081610cc91e861788424832316940c844539efe3e0450f84531afe360400e8235173e2cf43d08c8b90ae2cfa642c3d50b85161e5a08a8d0b0d0c9e009800d079a0c9a640cb3f00b212844994c7d8e82355214cc2a305322b1263dcac5166122c65a389131161314e1558af2886709cc01d843291772cf445d8ade989f0db41b385e697c302b419d89b30d9e))) (q (q (ReplayFast.packedGroup 6 0x115e3578216837b06f422b4443892e110a18bc4a100b20f1418b4587938e127a2b1cce50ac6161a320cf7f143a3e0206dc0db168918ce186833a8313055459f818902922cf2058c0b11391185e22586168c5707845ee8d568c2f046421c461385522fba1e5cd69079517861a7830d9d0e3a3a173c2e7176e0c3202bcb310bf100f602b803d033117661ee84488baf2d045a385f115a616842cd874687c3166c1f045c585b2126c54c45b590d22f6211ec85d108a08f22d4c26b10da08ea012c15d0049161e605890903fd159e2a283df08d5109623681cf084a2d022aecb3d14f6200a2abc71b029624ca00bcb45002e005440f8af483c3078460d8aa315d6265a136c0c104da08ea2a9c4550a35065e0cb8b3e819b36a41678dc1180d027e066809f0871153e2d1866e8a9b221c139451b8a3a2ab477c450399ca1abc2e444ff81ea230c59644fd93a626bc4d544d3980e205410b44d18946126c52e44c587d60aac48044b9892a0fd2255cb490bfa1942252ca7b101d120e5a38ae30c8109664bd879518a1088e111825911ed10d6156897e8857174c62a442190aa2d7220ac997180d0dde315837687c316a45a341318262306c5518aeb18450f2e64a8d7315462f746ab8c2286b30d645a3439d967a35542f18c5686d316742ae435b83fe302c6ab85e3191635521acc89b15c6159c0b9435385360ab436c897f0841076e64a81da869f3aac57f434b9d562dba19dceab0de50bfe7548b6e85f32b1c37642eb958e3a52170cab70dd90b466f08368859f37845f942cb867636da15ec33b1b71002e19d800a815b02b46db42ad815a36e214dc0ad001508b617c8696842f0be434e41ff85f236d20f0cb370d1d06ce59b86ce826304c434741958756065201cc129007102860508b4280d701ac59f41a5855a0d3a0cdca91167d060e51586ac827f003440b413b802e312208ac3cb1681044e20a8b4a82032e545a140fb8eb209840f087550c26146c54340f98a96204a074c9250aa5039e5168b4a81670b2c05940cf82760402054c0f901d101ce07d83e080c3048c419405195a6148a01cc86f0dc21d42016c039005a2cfc02889f913d22d2c23a84971495014601c802d1ad62cfc030807302961ca45a183af033602dc2a5842b045a14b4478813100a20a6c42e8ce50a062d1c0d9821680e72d0c0398039075e066c2a5842b026233945a48031187a2d12039cb430072152c05b82cf005a01840548c6900e635ac19d8db918fa2c5c5398b3f12fe2f4c0678b4701ce0b3c59f84a302262b445a5847507ae2a62089c0a918d22cfc6d48db3162e1f0c6b58dc11b92377c2e384ff0b8a35543af82c51691039e53088d711862d144a388ff064e1ff44f0874306621d6c08940cf967e05645a240a9908a2c5c3e18a73167e04c40288ce5168609945ea85a50d2a275c1d782cf0a9607fc530857109462a64054854b059e2d2401882d1073a039c2f940a9968e0fa42c34073805a35ac19d8c7d1926310c5e94061805a00e46b5833b057a36e463e8061167a11f45a282c9167e126c2a58a9907d60b82030c38712fd00e60168d6b06762cfc01c87c31b8232346f582ff161a153415e8c6910aa04c467280a902ae04f421a87df1b52375c6db863c807300b46b5833b00720af463e82eb005a2cfc01c8b3d027e0ebc021824d027a033c58b8847168616d408a8b4b170e060c5c181a502162b9c5a383cd00f20a84618806f09fa176416088b514c601cc03042eb99ca04c42a68c21070e2f6c1b440a981520cec2a68dc1168625146d4824d1b6e35546e689b31bc60afe6b985c71835045653a8b48819f35ac19d82bd1b7231f46f582ff161a25fa01cc02d1ad60cec08a87291bd60afc08a802d0e5237ac6b5833b13e60bfc5868b430e4a21546b5833b1b5236dc4bf829b0a0600e46488b3080732d1c59f872b0e4a00e405483af0366085c2a880cf09622d22067cb3f0e561ca401c826d01520ebc0a58b47169213d41ab82f10002295440e8c97094626642a384c5019e1c2c55d8b4b13ba04840238226857f33940988c6918fa36e417f8b0d12fd085e394814b15da14b464b886b0662085a14dc73f0e7a35546c089b3108506ce0188b48822b04540168b3f036603d446b88c3168a0ebc05b829b057e31a4098835919ca24b41bf826d007201643d58331066a172c4ce8c5e857f37ac0168d6b067631f46dc82ff161a25fa14dc1ff057e08b20d9c115005a06cc58a8551045a31a40988ce50f0a2d120d9c1b314e604540168b3f0a4a2dfc52b89f913ee0a6c27a8b48853709e413f82eb168a0b1c1368af51686207414d42eb99ca04c4634822c857f1bfc63441b3822a37ac01681b300622d220d9c1b3168908b66f58d6b067631f46dc82ff161a25fa0d9c92d1ad60cec163835918d231f46dc84d305fd04560168b3f162e1e2c539852504d604542528b43024206cc496822d09ea2d22116cb171062188c2d285f90ec22d142d982c7046e2d240188b6883672c5c3c58a730a4a09ac08a82bf1062188c2d287c50ec22d143498b11075e2c5c53985250f1609ac08a8b91169606cc41889f9167e12945a181210c4621542d282c7169213d42fc876100b616cc0cc8237027a08b40db8af11652117c2ac88f3021606d43e98507090a105215fc68d0c462c5c2d288310ec2) (ReplayFast.packedGroup 6 0x3e2c2eb46ad8dea200434fc32d14fe1a0e3818b650ce30e2c7c5861186f2175e363832487130e24382459987123de22c0ca090e0914767748efe89ab3b9c37c43c19dce3bfa14dc29b0db1002e00586d887173efc38443559f7e1b32192cfbf0b0100be1e082cb136635cc4cb8aa31b662ddc5868b3317ee3b9c77e8a7f14123ddc6e48b271cf63a3c60a8ecd1dc63be428e8f5f1ee63e342c78b6100161b6437582e10a3e1bd41968707005e0c9426a8fea864b0d542a8838a85df0c945a240e181c20bba2c3c4a10e59160e3bc8b3e8a9f29c45c74537801a2e2a12cc97704b104b65e885d68163004c0584039825a00e216ec7c105b9144e09886fa894f204c5a344818d5a2d0220bc8550d3d0eee4b78b3e832f065c59f43778a9e2cf218bc587168d04fe1638316817302e409f413b802204ea1b2c3d70ce1031e53680c682272b4408942df8a6e0eea012c2df004908b648e8376837b12040de41ff826a08b2059c00d016507b63858b44826b07840ff405796862c5c3e18b49168a07b4027842f09ea160c3bc8155167a01cc09a805683db2d142508b43094e2c5c0f68b4b1692099427a83650cc6244c61a8c3714e21a1413f88f3055620721b2c42f162e2d0c1328b4502421f0c0f68b4b16922d1c1d5882d000a221c34181a10c22032409a84f505e206ac0d3812109422d2c4168b7d03060cd403e841704f614d416282a9053e10e456985130a0e16643eb836506ce2042308cb17169213d40f68b4b167a18444fc83d700e61e1a308c4a7167a2d145a1842f03da2d2c5a3882d07562d2400286830b06016c1328887103a13d425088f314e21bb44fb89f50c211bb659e84f5162e1f0c55c892900e61842341c99d046e0cd43eb45df8bbe10fa29fc53f167901e619a80788cff0f5c32ac4970ea9135e53987b6894f2d0c26b8547094d135e3af8b3c894f02dc5398729108a2d0c0f68b4b07b22d1457982af0242143421d844d190e12841f784d71692272c3af81cf04ca244c56988f30bde000c027867f067e267439684a70346216c1f98523036e225447186548cff2e343e1867f0a210a3e254828e8b57128439e44d7968a135c5a344c38d1e30ca0edc1db183507b60f68b490d161d7c5a144a58f7a22da204c51f0ded0fbe1f78c528657122434142e390ca30520f6cb490d16151c5a48409167a29b437381ed13d627b417186ec83db2d243458b3d14da2114373872902c62d14250840903da2d0c4898ae30dce0cac3ba88ef094910265a4868b168e151c0f6c1ed167a1ca458b840913d2230c47e440996921a2c6418b4483db2d240f685430d1507b60f68b4907d21a2a0f6cb490d162d0c3af8b3d03da05645a241ed967a2d0c5a4849703da1a2c5a383ab066614342de87130812130a0f6cb4316921a2c3e18b3d14f61b9c4228ad10ae61da4394865b02c607b44a584970dce2b442de89ef0b5521260b187690cfe09f22efca710bbe0fd2041c3c7063a020404141d5968604840ea472d968625bc03580550e590f4e1ed8757103a0f4a314c2c7113904d642380a9046204d216ec62905b91f3e6b58a6f0b1237546eb802317b220ac06a4779894204f4297455b92ae1d0c45941bf890206fa27dcad30f9d0eee23984fb0776156a3aac4751495172600586d91b520b2a2c6c84916b10d2e0d98d730b1a17243bc8754844b188c094822484df27ac137430d861a0d2a45aca170c822d6233cc5470cf1223610680dc8bf302a42fc487d90ca2f622c1c26512dd032e3e180ca80c3160c1bd40239bae01846ea40218046008406d48658206048c06a4837825604b406a48338032006c06d481781321a123c4cb4707e6204a345c7c30f11163663381e089d339cc1bd858d0695130e261868b06b904de28284e8826b04dc09a8840902717a448a83b6901f195c11481ea90071334638460d8c1a2c2c59588c48cf30f6433c428595a6244c4a74207840e0a123fecc3f01991f7e4dc8b8c8f2b0224075478b96be318a3c4cb1714e908960958224882713e42094247839e091a347cdc10d1d1de60ff881518151d8664a843505a2215c59e8d5503fe1b52123c265000a091a168cc0b05a11d6e16c85430f111d566e485c68e873dfc7c08a17143a26da2c9c2d90b2519e619984f31485194660a834a8a232d1c489865084631de45a18231168a09ac02d823712dd08c65a18231168a1de4135805b032d08c659e85a5168a2d243bc826b00b62d0c4b78be50cf200c41188005110e053c5a383cd0fae2e341d585108e7f0cd40c1473d98ba19da367c73d0a390b466e08dc90d9e0b4239ec3631df11c8e5e78bd88d231a443e2470b98560d3a2e3cb270b8e0332356cdc10d5a2d0a37fce7b0bc11bee35781fe8d1f302c34746f386de02ea376cb3d0e46257a0cbc1210942065a22fcb3d0dce117a2f0c2eb0bc11ab66d487d50d5908c64e382308dab37046e48b43182e0b442e386cf9b52301a356c0cd0b8e2c9a2aecb3d0dce157234fc6e714011a7648f8acf15491a5e1e585639ad22cfc6728cd10d5e17242b146959b5236cc4d6469386660e9c51f451b8a363d7a1a7cbf712860d3a347cdc901991a362d188bc8d0f243c291468385420bca337cc1f06f5194637d8b468463211c11845ab8b562d2a109cb430a0a084a12dcb5f0b8e1622087c10f04b5)) (q (ReplayFast.packedGroup 6 0x2cf4539805702ae055406b84e316923c147c98deb00da2b4c0638f57027615447b5829311da137c0ec8057029e054c06b8b4900da2d0c59e813b0242137c539855111da2d140ab815509c6128c2248f6b043608ac29c85411d0e00fc0638f570b9a39cc76c80b71e0a3e4c5cc8d55136637ac1e683ab105a2674140861500fe01ec37682f1007a33940f381311baa10d41a98b0d01562ccc0768c230dd235aa076c0bb1b8239cc3478e7b0c661bd4196870307160e0c19286c71f162d9453f880101da13a20ecc18d1ad62a043b28a83072a129c178859d0fe906d65a580c716fe2d1c2a88bdf168906365698b49122617bc76185cd1db235544d98b3d031a2c3421a8377108506362e48b811d0e2cf40558b330a3e1bd4196870307160e0c19286c71f162d9453f880117ee0354370895a8277035c0368ad31692244c02b814f02a602dc5a28bdf1d862e645a1803f167a031c7ab85cd1ce629cc0ab815509c6128c76c8f051f2637ac7b5844909be048404c8681174e135c0788d6b10421d943c483f30ab2181c1db859d0db61f9413c87d311461fc2078cd55136636a4056829b17023a1c5a18b3d03b22c340558b330a3e1bd4196841916ca29fc4008bf70dfe20cc41b8a37046a2c9c4218694813311b440e8a79101101b601f8e73167a29cc02b815702aa035c27184a31db202dc7828f9302a62e640a78d55136637ac5a38ec5079a0eac5a28e870fae150429c85510456086c7b588ed16fe137c4168f57133a0a0430a807f05e20d842d2806d01322d0c09086ed19ca04c4156829b170200f40f384351baa2c34055851f0a56370434781ed1cf60f04766866f01db2d7c6d48c06807b16ac21f80f10dd200f453140999afe360451c80bb036a0d9a025cc25077a106201fcb3d14e6055c20383af01ae00b459e8a7300ae055c0aa84e309463b645a480b71e0a3e4c0a98b9906d600fc56985cd12262d0c1ae85410a7215441158f6b11da2dfc26f8f5707fa2d14743832108921bbc09d8ec30a3e1bd4196870307160e0c19286c71f162d9453f8801090a0dfc0258e871686048402b8b991aaa26cc59e8deb0502019417881fd0a0e02645a28059062603b4075409999ca04c421a8b0d03da120461186e91ad5012e4ce8099062a0fd4185804b063603c43ee8535031a081a242cb4300ae02dc59e8a7302ae35544d98deb05222d9c4ce8ce5050201ec09882f1017610d42ce8b0d03da14ac3474407890a2d2a076c0ed063904ee09083af016e054c0a783cd0b9604ec28b899d00f6185403f82bb0bbe03c429d8534872b0e5459e43fd858e2d121cac97712f6101c019435d8d0211b4435881d1012205c1ca403f81ae00b459e8a7300ae055c0aa84e309463b6405b8f051f26054c0a78d55136637ac5a38ec5079a0a846d480ad090a3d5c294855104563dac26f8b451d0e0c84163835d0522323c377899d19ca147c30a807f02620d842d2897f1b6601b45868b43089202ec01f81e71b8237546e48b2703da0f04766893d16be14ac603403f82420a8451785ab087e0f1c1fe803e8a57308c6b587650fe914a60a78153168e0f341d780b70fae2d12242cb3d0dce256a1b5cb3d14e6055c0aa84e3169214a45a1891315a6092c10d825110ba0ebc25180b7167a29cc0a9814f02ae04845a287d715e20b1c59483cd072e1f742f7851707ea10ec17d8a710a0e1934242880b12f20dac14642d385a61ac2294c21b075e02dc0a9814f168e0f343eb8b44891b1c1c36243e596ca3e2c36386f7134e0cb47af83891ee60f92017cf5f0af200ba214c1ff164d0b361668a0e8363045c0d8819e86db1bec0f042bf9f261b1a0eccdc1086a0afc31e40d78a8e035a0ebce8713f9035e5a480d713b22d1402b85290cba243c5a1826507de075c50681d918c226742958b3d05760a043408ba706da14a402b8b4516860fbc13281d70a561a0463082bb13361434090865d1692035c4ec84a107b216e42148ad300060abc327848d155625e41f9882710090db65a58ae3100e29b4369875f16962b8c59e8a6d0da62aac4f48a9d06d91dd65a58ae311360da23afcb4b15c6193c41e82af150a27e457946d3969627ac369465d968e14a402b80b70d0221741268b3d1686099457d867913362d2c5368ad1100e27a44e881630452209c32e8564880b0aac2024755973e0a245914529839e2d0a06bc0570a8e02dc06b852916850da659e8a4106d21f4206bc0570a8e02dc3aa8681168a053c0a983fb01ae1f5a3aac1cf1685036e2e980da83af053c0eb8a0c8b7b07b4400408f824214342de8a19011d0db659e86e715c631bc59e835714da21220afc36302bd0d9e1b3836d16ad020e5a382a10772020a39ec87d0d71146e7b58f8b1f1a3dfc7c088591ee6115428d405780ae2d24018472d8e2a319413d435d968e0ee41ae8a1300fe26721b5c83f06d51c4e76c83c08db31bdc35983810db11b361c586cc8e17175c1c147098dee1acc34f4705808a156237dc81510851afe2c786be8ce304c440a81da88331c1c3384033967a00cc37084190cb51be632d85590db61674258461187161842376c08b0c2916be2d783248beb0c941bc4377960a17d43d488ac86e72074479436b86ee09f20d7ceef1de20d8c1b9836b035d0f0626a8ee3065a0f0436cc70314fe0e2c5b286cd8706) (ReplayFast.packedGroup 6 0x3dcc1c18f8d0bad00ce7c9880114fe00ca059ca7314ae2c4c392821a813f152c1f3403d89ea25c417840339ed62d2c7ab84df0d05004601e80d716962b4459e86e70a7a00cc00889f91122027c4638af7058a2d2204fc03d01ae2d2c5688b3d0dce14f44488b4300ae099400889f914da00cc476809f058a2d2204fc9f908da1f2c50684650ff500f65a284a1006600444fc8b3d01ae0f5c5e0803d15a62d0c0908839169210e448982af0432304c3f88206807b00441ee83db168a00f45a181a31182231c140807304f100f65a383ab00220f6c1ee83d7168a128401989f9167a035c5a1826502422d2453981a30abe23b452b8281039a0cd403f807d008e1cac39284b1007a2c4c2018a89053e066a032c3c30a820d4201ec12104ca29cc10d823511da31e44b5809f033500ce00889f9167a035c02b8deb0aa22c545878b07016e2d14250803d15a62d0c13281210066015c5a18265162a02dc2a88121007a2b4c5a284a1002227e459e83af01660b1c57887d716520e5c62d809b0a2e20744b68bb3174e1dfc5768251050201940fe8a710846141c41e831d16ae031c0dc8052818f0a3423f8132806739cc0638a7316963d5c1eb83dd07b62f0426f8f9316923b6407481a3001a0a040e68bdf12da2e9c2f780f115da00cc3e38aa7076e2cc425a87e50fc2296c26b86070c0a09842ce8af7111e2284256827d118a26fc3d2859081e32b4c05b80e91d86073414085cd167a29cc7828f6b0fa610e415782a90fe20d5c0fe884d01e201946b58b8d0fe5068e4ce81e682672d2c5208893150900f65a28057162a02dc2a88b4707561f5c1988335133a2d0c0ec81e6802300445a58ad1167a1b9c29e81b103ea068c53689e9007a015c5a181b508da1f2c57b8533169e04ca0dac0111696035c56881a313d20b145a4413386ae1fec09982528363068c0088b4b167a00f406b89e90e8a11b45898a7100ae2d0c1328121099a080c3e387cb169e2d142508a19046a02120d1c1b1169200445a58b3d16e2031c02b80b70aa22b4401e8b451686068c25941b1962a2d1c1d580570aa200f405b801116962cf45368b4516861f5c25981cd066206d20c6c58f064a278a04ccf930831014e59e88550a7d004e09082650942221c023837280232d2401e8057016e2d0c1328121168a12840d88ad31226004414085e90f961f4c21b82ab03ce072c3908245021621743fc401181ae00444fa89f7181e06c402b803d16862d145a4801300da3c1459e8a731ce6244c56984a10892099426f89e91eae3dac05b8deb05e20d5c598827f0b3a02645a782451f26296442e85590eca35ac0c6882d00a5004e5a481b112262b4c5a284a11686048402b80b7007a09940d1824510ba0a4c14087cb16021f4c085843711e61c84155804f00250a4e02b8b4304ca00f405b8b49002206c44898ad3168a068c12284b30a7215044fb89f5181e2cf41788357049621741638655094204841328b49167a29cc598859d14b215643b281a1008e17dc0dc88f314e2141c25a831d10160abc63b41b180222d0c5a284a108922d245a3882d09ea014e59e8a730242015c13289f713ea303c05b803d05e20d5c598827f0b3a20745a7824514b22174302855902161d940d88721008e09cc00ac07d04f50026577800880270b341394011967a29cc029801105022d2401e80d700ae0c2c59e8a7300a6004414080150026003402b80b7169200f406b83ab066a2d0c132807d039a21ec0908245169e150429c885d04962d142508449052612845388a89087e02143ee855f077e13fa149cb131252086c1ab87c7083e177437c877705250c2e5a38ad312260b145a1821908da0994090883916622d3c472855f008e23ca149c1b11779014e00880150026003402b803d0aa221ec5a14011969200f459e80d700ae014c569891316860994090829300ae02dc01e8b4900a62d0c4898ad30aa212cc0ec801116890a4e41c82c518f2304c10c846d169e13345a284a10892021411aca731662157a008c03d01ae128404c801103cd068e06b80b309420262029c057016e2d2401e8b3d01ae2d1c53981a3162a24944618b1311ca29c45a18265024228645a2882d03ce07640e5854b15121334029808483472cf45398b4700ae02dc5a4803d01ae068c59e8a73168e015c01e8551168a20b40da8b4283472d0c1328121168a20b425081b50a96079c14181cb0e420914085885d04362c4c53888f3009e011c0d1871f18d5086e4958929040f2cc449d41e7894204841328b3d14e602dc644881f04e629dc44380450e3e1e4c3fb41b5894202dc59e8265024212cc29681d9036a322440e885d103e1c7c3c9870514ed07660e584b2836b221c5ef413b962a2494589413185460a845a586e715a21452076c32d1d9a1c0c60a838b106621941c182890b5d00f601e8031169101b645f86a280c70e2c385403f864a0e0a01ec0b7167a29cc0a9814f01ae2d2401e88c711822bdc5a2803f007a2d1446080d7118e2bdc07a8b49016e054c5cc806d15a6244c4048b4314e2128404c81210d0a07f4249843f0556111c4ce828116620bc410c8c2d12da2ca403183c3101501b65a280f502a6053c5a383cd132626741408073166100fe5a586e713d229d4245855117be2d1a01ec0b7167a05540a9814f02ae00fc0da803f1ce6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b42574317968e17c418b4035806a2d1212acda9187d04de44d8ae30dbe1b94642827c806b2d0409b89c704aa211c316803504aa2d0409b8b4306362d241ec850d138e19e445886dd085e2cfc09e801286372d0409b89c7023a17c45a58a8f04aa211c5a48b4b1136271c2f8880d143e0fca01acb3d0b4a00d459e85a500e629cc246827884ab04dc5a082550ca62cf212ac4a5169204dc5a08deb168639cc66881b31872339435786531aae078459c8135055a2ddc14d86eb161a0b8412a82d908c5095612a811d138e17c433c849e84ab3d5c2a38ad3023a37ac4e385f11ed6260433c84df1d8622c43d587ad0ee2147c36e888f1db209547c980311e0a13d473989710f321b5c3478e7b0dfe3a1c747831a84ab2cfc09e8254894b2d2409b8b41023a13d40d4cb4b113627a45358c7b138e2d2c571889b14d61ed40d485c3094913b644a8284896f3a1c7474463829211dc5e38566883705143f1416191362b8c4e385f114d605840d4841b0f7a1b7c1f98b31129e2a7c2cd83d483c7372428c41618b420584336413796862d1c2318b4303c604dc5a383411691118e33c8b4a87bf150c0a485b707bd0d065a0842f0842150c0a485b706820b6419980310b2a118a253caf7054e15ba231c3e91232046c23843df82920d0416c83330a86118c1ef81c70a0a2d5c12784a687ef150c0a485b706820ccc3ff80c3018a0fdc08d853e826f078c5a18b3f04ca2cfc0aa849b16a1046e27681368123150c59f849b06662d0423183df0eb6142c2828b3d00e62cc413281550b8a21c40c889630122025402d81a10ae2046c13c8001188d064625b819089e72cf41ab826e8843108459e41e383c62d2225fcb3d0b4a21542ae852706ad12662f284be84ab0954623431b955a3154400831a83c72d1c0f18b4b0cf22d0a1b4c27d0bd612ba109cb3d00e629cc61d41e396822b444f48a6b04262d1c2a381e304262d1c5a08b4309e60da459f41e384de12645bf85dd0f62101c27a8b310dbe1a245a084f51662151c5a38b430cf2117c2c2865704521eec5fe88d5119e078c2aa82650a2e2cfc3b987590ba20c4a279c72f09ea2fc21b4c6790a8e0ccc56889e914d6055c57d82650942030c062845f1332019438b885d09ea00c443a8bf109e213b44a484d1167a0da4448835689a30ccc2f381650b2a074c40f445f85062b1453382a30db90ae641680cf14cd09be5d68b3c84272d245a08213085e2cfa109cb41168e084c5a08b470572153c5a1421389e629ac13789e909322dfc2d788471686099453589e909a21ec4568845f0f86001419984f5085e04f42a3824704f22ff42ca824f0dbe1a241e18573024a084c63944f3969613cc1998547105e2d0a2a7c67916950ae63948b3d02861cec39c84b10e6629ac4f489f114e22d0c25081210a5e13d413282b9014201ac266889107b20aa42a786008b6b334433786af0b1116be39d88c714ad164635d89348a3b254428e45799db21352160c2c1130a18622a6c7550e7a31fa0cec19d167d0c5e5a3811d062d06a64e389eb13da09e45988a22833b06a4027819c8a7f0b642ca84710b2514ee3578ce519a236cc3388696896f12dc3ef448b9dc614744be848a894f11cc25344d399a233941be84d28a570f341d3839e863729fc60a831a8a5320b42a645158bc21ab21cdc3a7079a0e6a281c82d02a107fe6aa8cd10d5e07fc35282171b8111fe5a1812104ca14342664291818a299c1fd8290822f045c23f44ff85b2152c290441583da105226bcaf9168912b6000856e85c71ebc13e4191967a212c3118669032104ce18682e30265009e4ec8925004d02ee7398e87168a3bbc778837506de263c05d44a78752277a246c8c108b9122e5b28f8b18fe176a242cbd901b60a4a23fcc4d033111961e2862887cb3c1419082ff0dee0cb438183e488af1aa43c7865e887f02b414d425984b219ea020c31f0081105673d88011d1e29fc60a8c0d03cd0f961c583831db216ba1afce731cf60f92160c2a3058225041af440781820f1429044039cfa0bac319830d183e0dea186c30d09aa1a7c078881910010ff61df839687cb0f941bd43e785261aea1f2c6af10d10f060608692872b1c7c429878d0a7d0dfe4ea85fa86a335a41a88b3e86bb33441ae429399a20a4a020c04106550a4e672829283cf1bdc4d3832d03cd0df6668850286ef1ccc5328a81163d02ee05d89170b690dce62c8633064224fa1b5c9710fe209e21b3cc0712120b321aecce50d5e0ada1a8cb3d1aaa178c20a431b981a0f9218ac7010db10c4e13e86a10bfa189c52384c883cf3d7c0f3430b9ed61a7a166ccd108ad0a364008a7f077a1ae435e8ee3134e0a32149c6af06f90a367b085991ed606c44814261980e242410b41a39ec216640d14253934e081a122c9a7040e30947aa84df0831081e7af85990362146c30841f59d9a03c20f3c59903730e2436641b5866228aa0d8cf6b0e0d068e7b5848c83371a9c3f6418d86aa3e1c0c6413389aa3b14078869f1d9a200460a8833051103c676c84d51dc6147434f40d7836618aa02bc2bd12fd004606b8057169627a456880f100222d541628b4880af015c5a182650022093409e8999039a035c5aa80f1168a12843a08b49103a1d5c41682ab168e1a145698913157d03c602b8b4304ca00442a8881a818f) (ReplayFast.packedGroup 6 0x49c3b5877b14b5036e2da80db18290c5e2c48c6285df3d5412f8ec519a206cc5a580d706a639cc6b48057161a0b8428f8579065a37043578a6b15a203542ae83691d0e20d409681771d1e1cbc20b8c151ed6355c76680f10b1214741008bd914fe0dd435d824485c7159c5a58ad104ca25843dd885d0c4e0852160cb451bd633440d98b3f1ad60db41568b4b16860a9c3578ce506fa0d6c5bb8b0d169227e46e08270854f2d4c5e5814b04dd09c659f8cd1036635ac1b68265169629ac01a8ad11bd633941be86af09ea0d6c2b38dc910ae04f44b087bb0192033442e8da90c4e08540c0825984b213d45a58ad1042a2f447828f551ce633440d98b3f1ad60db4156829b17020b8473d82eb0c6631540b08ec517ee15e419685670d5e3e4c354827111be04841dd81a100b63012138caad167e215c6b58b4b1eaa39cc66880e71aae3a1c3e7835f1d9e164435d851d0722081a12cc19b0ab908565a58a6b0ece19a4440827d16621b7c11441939d1e04ca0c0cb4b14d6234c63d412d8b4222cc293856e81232d2c5688b4702e617c44e38be712421b7c59883e1153d00d60488035162d048e5a3848d0be2271c5e1411b820604ac5ba4091812200d455a8a9b1682060401a809116862abc55a8ab315362d0408d81230cf204f459f8971168e1eac44786d709ea2d22091cb41006a2a6c55a8aaf1686024408d86790122048c5a080350a922d0c5598b470f5604b4447819308c625820c9cb3f12e21b5c27a8b4883032cf442a85a50dc229cc10a8572823704a40918b4b0dca29ac49b84a481232d140c08b3d16822d0c01a85490ca62d1c1998ab30236064c5a484f505b229cc2d28855155229445278b1502d207e42ca89cf0aaa02444c387ed0bd62b020c9c03502362d040c08b4b14a209ba0c0c11b168600d45a082590a922a6c5598ab50302064c5a2425984b22d120c9c3330a920f7c16c8b150b29060623b8149168e1eac44a89c70be204b42aa82e30302042c0c9425996922d2c08d8b43006a2d0418b8b1506820fdc59f4169967a29cc42a87b9043d046e5a08035155e2d2408d8169167a2d0c3298679168d05a627a856682372d0401a8ab316922d0c2a4816902362a6c5878679028704f459f81430e222d1c24681d30be2271c2d085b10c4e0edc25787bb10a209ac50a825882d3046c5a08b49168600d45598a9b02d2189c33c81d282d32d0c01a854916a62d0408d816916922acc2d48679091a04b409341d38bde0b8a0b4c31b167d046e5a28b4b14d62d045a4803509ea2abc08d813d028a2cfc4b8816908be1f220b4c035162a2d045a58317066615243eb83a916861eec134825d07421c743ef8ab316922d4c27a81a91d8a37ac7398cd10366046c09e80d7055a0a6c5c0856316ee2c34170851f155e2cfc7438d6906fa25c476c8f550d5e33947828b0f0e223e4c5548ab515363dac0e9850d04ba09a41358b4b027a2cfc0a18a6b062e13d438880ff0002230444880fd0a4e15b4515860111ea05a415788a109462a0403e844f0aba10e408c850105ce0dfc02d864502f1074e13c8dc10dbe372432b85191cf61bfc7478579065a1c0c6d482a706ba2f5c42a88510ce6355c13886fd182a3b3424586b90a9e2f6208dcb4b14d62d045a48b43006a13d45578a9b023625c4160845f04f22324000810b03a50b065a0803515662d245a18549162a2d4c27a81a91d8a37ac7398cd10366046c160854912e213d45578ab30966030c0628b4b14d6143409084a108be1c5c5988279114603f2160c0d7055a0a6c5c0856316ee2c34170851f1ad20df42db8f550d5e339478287bb0fde09a46d484291cf61bfc2bc832d054d074e0e98a66854f2c545a58317066615243eb83a107521f7c6b48ed91f262abc55a8ab315361c741778e871d1e2c545a58317066615243eb83a907421c7428687df14d613d47828b0f0e222aa45578ab515662a6c7b5870309a228ec5fe8b310a2e1b7c1538689158a22e432b880f0ae6049427388cf0aaa113c2d882710ba210ec3cf879b097a0b045ac44d196963a1c6d48ed909ea06a47628a6b1eaa1abc67287111f2639cc66884e315020dfc06a88b706d2305441a890502ee3b342b08417091637046ab838c86ff17ac2fe8675104620a40e4837f16b10bbe6d484f503523b145a58a6b1eaa1abc6728b151e0a2c3c3888e7319a2293438f82b51aae224407e8f6b1d0e05a445087031d1e15740e282ef0bd63b3433a8dc10916208c41482170d721bf435b411b968200d45a18549162a2d2c18b8b3f0966258406280c3049e2cfc13284a100ca0ccc09087170342046c26844e791aa239c2714223967a2d2c32b8a7b09cd07e611181f90969159e59e8b4b01ce224427944ed8be20fcc27642e3968e1eac2f889c7112a0b8a096cb47138e17c43138be30fde04b4332419b8bd6066a2aecb4b0e9a09f444b8b9686d32d2c5358beb1101087e2d28855043e0da22a7cb5f0a62162212fcb4b14d62b8c12f450b90de105a028cb4712260142214c7fd0bc614c46ab84288a0b194c6ab425f938e226c54f87b317ce2e8c47a859b04be04da253c7ed0c42129a252cb4b0e62203a189c10302560c4a24fc6e904f112365a389c70a21118e42e8b470be2271c08e8ad308221d1a18dc5470cf22d1c2f889c7023a194c59e896110ba)) (q (ReplayFast.packedGroup 6 0x10845a484f506b2001c53589e912e23dac0b08147028a0f3410080c314ce207c000819b110508065a58b4906b200bc210803516860a9c27a8f6b02c2051c0a283cd1bd633440d9827101ae0d4c7398d6900ae2c34170837d1b82158c6e485191d0e2ccc1b98e7b1d1e27a40ed8f9319ca3c147aa87bb171a1f5c134825d07520e8438e82010bd6229c6ab82e31db20c32100cb4b09ea3dac7438e8f1ce6334406b8d6900ae2c3459989e903b63e4c7828f5501aa305476c830c83370a6413c4161806a2d2c5a48b43054e13d47438e7304e235a41be842119a2035c6f58dc10ac6372428c8e7b1d1e06cc1a98057161a0b844f481db0e223e4c6728f051eaa080431381611d8a1bfc28f82c10d4e17f40cd850910aa21444ed89d51aae22d407882e31d99080601a8b4b16922d0c1538e871b8227a47c984210d5e33947828f551bd639cc66881b30fde12cc6b480d70ac636a41be805706a610a41ae8b0d1cf60b8417586330402040c143812b0bd61a9c0e284a716be230444884ef09d2097c07385791d8a355c1968ecd090a147435d859100c108065a589e909ea076c06a8cd10366035c1a98e731ad2015c58682e10c663e4c7828f551d1e305417f8579065a3b6418680910e460802171cc15085616d2160cb4b1eaa035460a8ecd01e2255c09388b310ee219c3a14271969627a427a81db14d6108417181810635018653f8206805f2d145a58b49000e2d0c1538b3f09ea37ac66881b319ca1abc33882ad1ad60df41ad8b77161a27a401784a100c209c46e042238506267c08588c8805f2d2c4f48ad1167e09940f384b312c623ec42e802f02cb125c0b7816508d61304512402f967a00bc2d286e10445079e0ab813d04dd001e01a8b4b15a227e400385510a96079c21e88c711822bdc1628b4883cf2d1401a800716862d2459f89f90a9615445a58ad1058a1f2c2b3813d04ca1f1c5988b7b0946199c5358a57140e0d8c6f58e7319a206cc6b5836d055a0a6c5c08435161a0b8412f8ec50a3e26646d488571b823e4c7828f55190204844a48ce506fa05c435782551aae39ec37f886909de3b3428e8a7f0582079c35d8e870f9d0b067bf8a2908461332003c9f9000e2d2427a81db16862d2427a800713f22cfc149806109422d120edcb4b15a229ac4b888e10dad01866f58e7319a206cc01a8b4b15a21b9432b81ef1b020a9c3578ce503b60ab414d8b811ad60df46058b77161a0b8459f82551cf60bac3198f6b10b2008c7828f551f2620342b38ec512c2170437f8da902e203c46ab8ecd1b820182149cad90ffd09560ed8c0b1bd603343f581771aa908ee2f88411123505de42b825481b71bfc35640919eaa2d2c767851d1dc629fc10389a70d821642003cb45000e2b644fc8b49006a2d2c568800716860a9c22d846701b625c4097825f1d8a3704234802f0b6e1abc672846101223c147aa8deb1ce633440d987ff047613fc3f7852d0b5235a406b856304d23b641df824f1b520df402b835308520d9c5868e7b05c20bac319812d0fbe0d0437f833517c6190c2bc84a7065a3dac448871d152e3a1c0738703004a355c2a784ef1d9a14747718a7f16ca3e2c1aa8379064a163c7c3854d0ad504be52788c115ee0b12096cb4b054e00d456884f5042a2f8c6f58cd10366035c1a98e731ad2015c58682e1005e158c3578ce506fa36a42148e7b05d618cc6e08367077e145c76c8a6b1e0a3d5412f8ec50dfe15e4196812d02060a1c09585eb0626132c10f81c5094e3dac02d88011aae2d7c49488910cb23a1c38e8a7f09de121447a82af0e062d9476686bb0d720b9c7c586bd065e0d543aa86bf06f104b65a58a6b15a215741b482ef0b6204b40bb80b50f8e1cbc2df867a81b72cfc65287fe805f2d2c5688b3d0ace21544d285e50c3e3112003cb45006a2d2c5a48b43054e13d41608dc113f2159c7c98a6b1e0a3d546f58e7319a206cc18b89c703023b140978b0f1ed60c6c6b480d70ac60df402b83531b9214645868e7b0dfe0b84175863301b637ac66881b3006a2d2c15384f501ae0d4c7398d6900ae2c341708dc10ace158c6e4837d0a3239ec1758633138e3b1437f818113861abc672809114d61c447828ad11eaa189c3248be30c861eec3ef826906620cd45158ed91b52129c296835d1122093c74380e7165e23d47478d5704c604cc2a785611efe1904229856909de0a4c2288007131a3b342c8802e81b7036c0818865024e219c2ad80f11d9a12dc60a40db938e3b145e88ce516962b447aa855d09960a1c353889f03361d0c42a87091aae3a1c7668e8f01b50c5e01a8b4b16922d0c15384f5058237044fc85671f2629ac7828ad11eaa37ac7398cd103660b8c6b480d70ac60df402b83531b922c3428c82e11cf60bac18b863316623a1c36f8ac51d1e195c5f388cf1ed63b1474e86ff182a15e4766832d0a3a03c453f8f7f1db211547718aad04a50c5e01a8b4b16922d0c15384f505823dac7828f5513f2097c7628deb19a206cc17180d706a639cc6b48057161a0b8428f837d0ace37042b18dc90a321bfc2bc832d1cf61abc6728f9305de040c265821f1aae3b644008a7f0d3e091422983171dc50d0627a81810ace02445a58a6b15a21eec3ef826b06620cd40938a2b0aba1fbc0cd431b96962b4413289610f762174313819b0aba) (ReplayFast.packedGroup 6 0x6cc1ce82ad05362e042f18d5509ea194c59882351d8a123c0b48b0f1ed61d944e18d690ac2265c605868f1b8210d436a8e7b0dfe36a41708b330c6603c41a8878a826f001c31b8007006a02d45a48b4316a604dc0598f051bd630644168a671db21eec1328da91ce633440d980d7055a0a6c2b18b770dd62c3417086af19ca35a41be84291cf60bac31984df1eae37041b38f6b1ce639ec1758f930d5e334418684ef0a9e355c3298e8702872ccc7628e7b0dfe064a09bc97109ea2d1c2f889c715a6244c36582c5132a1eb455e83b7161e03fc4aa895d0dae14440e98555028616c431385a90d350446668837b16be1abc15b40b5968a02d42a580350aa22d2459f8007022202d401a8b49167e02cc003813d168609944cc86af1bd639cc66881b3167e35ac1b682ad05362e046d4897f161a0b8412482650192215c09e854b1f26150429c85511eae137c31f8121094233941be819d034209541b181711cf6355c175863310d213bc2748b3f027a3c147b582990629044659e807304362c4c5388b4304ca048454484cd0206055c27a821282072cfc2508047010a14d463a40b5968a04dc59e85a510aa2cfc5a18265169202cc7ab8007006a221c32980db168e3e4c05a882d02aa0b641eb87ff10f632942608401081a103c4ff89bb14e2294458940db80e62cf459f8007006a39cc27a865316622d1c762882d020609b46728deb19a206cc59f8d6b06da0ab414d8b811aaa144c5bb8b0d05c2147c76c8265110e128409084df1ed63c14023887b07ba04442ec8da906c628dc0ff80da82072cf43298b4710aa055c5e48102826f2cfc5a182651692001c01a89610f76030c062862709420ae40c18757168e000415586850475040e0ab8153029e05a453383cd0fbd02ce01a8b490166040c56885510a960b143e5828c82072d1401a8b49000e02cc5a182a709ea25c46e08f6b0d5e3394388842106b22b4426f8f051bd639cc66881b3105a18dc7c98e8704be35a406b869706fa015c1a98dc9161a14641708b331cf60dcc747828d161e058439b814514ce1eec76c826b1b520d7409b88c114762cc436b8af70dbe07bc42a88511aae153c17184e90af2040c4898a9318a207c2081cec500963b340818222826f13d41468b0f1ce639ec7438b331f2637047b586af19ca29ac388842119a2296c540813710aa21446ab8a330a9e1bd427784e9100229fc1de82451dc63b347628913142a2a4a0b0c035169202cc0038b43054e13d421086371d0e39cc12f8d6906fa334406b89711bd6370467286971b92146473d8e8f03660d4c02b8b0d05c22ccc1b98f9306b220b47b58ad109be3c1458d8a670b521fbc6d4835d1db204dc4608b310dae2bdc36f81608447147477184cb048507c63f383f283df39ec7478161977e1da476286ff0af2012a09bc4f5051a2c3c7438e731cf63a3c7c98f6b12e229ac568816115622bdc07e8891114223d40f78a6b0be2271c2f687b304fa04dc177872683df3b1437f857904ba29ac3888ad11ce6008c3728b5f142213bc0f88a1b03de098c76686ab0a3a3b8c3308a7f1466088a12ec04b0206132c0e2880116be29fc277831282c336a427a8e871ce639ec7478f9312e237047b586af19ca29ac5688cd102c239cc73d8ad11252224407e8abd11ea22844b2895912d21f6c7788a93038a1bd47628b5f0dfe13bc12e416184f21b5c15a86df177e292452d87691d8a1d6406a86ff1b02105c60a857904e2355c7668b5b0d6a0ba41c6851d1dc616444be816086270ef47668ee30489012e06a8271182a2d6c7668b5f0a3a2f6453f859100950bbe0f88564851b2b4416287c717e1097e27a81e704be12ca059cb3f03ce2d0c132899910ba2d2401a828d01662d1459f803516922b441468551058a152c3e587c716622dec2518b7f0a8214e40f38b4304ca26641ac80070492281c14c40b38aa2152c56882c50f961f1c5988b7b094629ac3888b3f03ce2cf425f86e70166270c3048aef15d200ac4a44299967e09940648121105a221c4a48183035601f413d853505520a7c62782c308720c8c43c428d968a2cfc0f38b4309662d2427a825f000d09c606a8aad182a097212fc0c3018a0d64250882d02ca1d5c533807309e613045988929081626f407e425d9d9a2004771824394fe088e1de82448347215437387f882cb20b40c14161877a068a096cb1509b9001e0038031169100be132824309660a4c0b24007806a2d2c00385510a9600bc21e88c711822bdc53a8b48805f2d2c59f81e71686099401a80070a9627a42a88b4914ea1f2c2b387c7166224e425186671bd633440d98d6b06da1a546d4885713323c140908949008e05c41b18d57132e033459f8cd1036635ac1b68b4b14ea015c5868e7313d21f2c3e38b3104be3b1437f8e7b055a0a6c5c082e10a3e37042b386af168a15e459f88571ad63e4c7398c8119ca21a42778ecd1eaa3dac36c8ed914520a341888a6e800f2d145a5802f08422d0c5a484f506b2001c5688161029229ac4f48971025a088c100412d806a2d2c5688007005e10840b0814913d22d245a182a712e204bc27a81db05b2246423d85b7092a0d643ff87bb09fe1fbc2d48269077e04b423887df0682190c283892d17c6129c07e889113ca11445974201818a0f34533800103360b5a0b0cb4b005e))) (q (q (ReplayFast.packedGroup 6 0x1e3c10f41379aae153c2778ecd0a3a3b8c53f8b651f160d544f183250b1e3e1c7b981371ebd046e5a084f503b61c44003846d042a046c5e889c3171a157419b85b10d52049c55e886715d212a417b8b02813f2d0404f868b1691050637388550e321da4285409f96922d042a582d9168e13d40c881410936079c5358007013e25c45a181210396080429681510002066c0ce409f96822b4400382d90a9606440a08b4703ce027c5a1419f8242054429641979742221c40e4151839a072c5d0841d1039027e16c809f0a96126c5d0894904ee072c0e6888702a2069c54b83cd0556067429f85950546038c2838b2f089e110a0c8cb4104de2b44003846d13d229441628b48825b27a4096415999a233943578216806b35ac59f86af09a5001e00380311691001e5a48b45000e2d042178034819f1694539841f0db61d643a84035806a001c5a081b7167e05645a080071686033c31f81b0819f2d0c59f8b4102b2001c31184f504ca045c06782f1032202a2067ced91ce633440d98b3f1ad60db4156829b00ae1bac5a0837d19ca1abc3b082e1006a001c0ac8b170f860b145698ec50a3e2d0c423862304ca13d408b813d15c2215c112868b1eae2d2c2c184a109be033c4168121032e0d8c0cf8055035a09cc0d28d570b4a1ca4539875110621b6c59841a59e0a2d0c58b8f931ce6069403e89171d0e10520dbc7c3162e2d1c56985f10c5a198c48982c5076e0bc44d0895d0f8906c63e18b17167a01cc3948a730a4a268c08b874912561a420c8c05b032d045e3e18b17167a01cc3a48b31046217e2063ca7f022e0ef426f8f55018d05660ac8b44831313540a1869f0b9a20020b0c2891001056601a80071682056431685f115a6188c3e18b1716922e4c1624159800e2d042178b3f02c20b645a5809f02c22d2c5a3882d07ae2cf401a81611682001c59f8b4909ea2d0c3e18b4b162e01cc0c4801302b212c453882f11625031e7af859903620e2c7b580c682c300d45a480070d162d02099cec51db22d240998f7f1f0221645148455050e09c20acc27f167e09940ac8b470936152c0b08b3100b606442f983cc800f001c5a0419d86620b5a0c9c99d1901018e77185790a3a0cb453f8b650e0e146c0314161918e15c205dcee31eaa024403080bb134d04de09b89a681b73b3428e8ee314fe0ef406d8245026f02ec2c840618a3a3b8c03041119eaa33947c98e7306ba04445af8ecd012214747718bd914fe20cc3678206822f29fc1de80db984a10642a881b8800f2d240188006815f17c45dc402197ee1bfc010883717f21a3a00ac4ed04f9001e0578007007a2d22003cb4516922cfc0578007094227d44fb89f909ea15bc1788b310b36036c29c8541168609940908449002a2cfc13284a1027a14bc2e08999034e0a6409b4015967a2154539865306ae15c42ac8b4700b616cc4168117033226740db801481b702bc0038b3f13ee2d2427a8b3105e227d42b784a113d23d5c5a182650242036c13289610f760ae409b40db967a036c2b88f9302aa16ca09bcb470be21042057c0af168902d66e08cd103c2339459c813503c502ce09a8dc8815f04dc2a58551016a2d240578b3d00e613d411a40af806a02d409b85510a962d246e081531d8a2d1c27a800701663d5c5a187111f2615045c285391e0a37ac7398cd103663dac26f8ed9033a05846b480d700ae0d4c58682e10a3e064c2ee8a8315023a1c0768da91b66372428c8b27132e37546eb85611aae20ac05788550b4a29cc11a886f1799067676c800709be3dac01a80b5026e15442a58b491b82054c76280b31eae3e4c7828deb1ce633440d98ce5033a339400384df1ed600d405a81370aa2152c5a4897102a63b145a386af01663d5c5a18f930a8214e47828deb1ce633440d9813d10ae099425081210ce22664051843506a621741248b0d05c2147c0de8121094225c427a87110e5e1db43b5875309622cc4589855f14e22bbc5748a8914ca23cc0fe86ab17820aec34d843913aa0aa4254820d0cc106f62ee87770efa1dec7438b33037a29c42838b13065224a42588bf715ee107c3898d571d9a2ce426141bd894204f41328121014620b460c85410a7223cc0fe84cd04062f0415d843909920aa428b871504f6200c644820b06060bf419a8b2d037a11620cecd6901ae1a5c02b837d06a63724586851905c239ec37f851f0af21c4c1968ecd0e060e2c1c183250d8e3e2c5b28a7f10023bbc7788375131e245c60a8e871d1d03b67628e7b0dfe3a3c2bc80ed0e25064e0d983531ce6015c58682e10a3e370438f8d571b52265c6d98dc90a3239ec37f85790e260cb4766870309de0e2c1c183250d8e3e2c5b28a7f10023bbc7788375131e26241768bb105a5058613384df1b823c146f581b3027a1284090846f1b5224c4051843f035605c40d78b811aae078421a8db3161a3724170851f0dea0cb4381838b07060c943638f8b16ca29fc40086ff164e0c4451b8a210a6a0aa414f8c4f06460b0a0a9c97109ea17c44e38ad312260b14589842715ee0dac4478959050904de5a28137167a169442a8b49016a00d4388839500e61c7c53986f100a61e4427a8971166212c40b489c3095207e4589885b0aaa2c3c2f585fd09b226dc414861c81e32cf47438f930e3e014c3c888550de201cc3888e7319a2) (ReplayFast.packedGroup 6 0x27e0e78ad308da244c40481cd0be210944618b1501be27d44fb8b4b0c5e2b544aa896716da08b40b2827f0f4100e62d2885514e61c7c01c404b80462d04003846d167e2d0c0e78ad31692244c4048a71032e128409082ab086e13d41ed81a88047001c025823300962d1c5a0800708da2e942a88b4914ea2d2c0958ec51bd639cc66881b30046035c156829b1702001c5a18da912fe2c34170851f1b6607340258ba50aa2027c5a0846d169229d45a580db09be3d5c6b48b4702ca039c78280f11aae265c76c8f6b1f2637046e485191d0e03b2095cb3d105a2d0c40e80f184fe001c0258551013e2d042368b4901b6033e539871f0a4a215427a803d04f2033c60e40e780622d22011c04b000e2e942a8822101b62d1c5a0846d1686072c0e68b4914ea2d2c07884a1000e012c1158221168604840518ba50aa2027c5a0846d169229d45a58ed909be3dac7ab8deb1ce633440d98da9087e2e0405681cd039608bc06d8f931d8a2d1c35780310a72150440f8165105a3c146e0805514fa222c64481ab035a05d40d78d57117625fc6d98b0d1b920b8428f86f5065a1c0c1c58383064a1b1c7c58b6514fe200437f80b5164e0f146ea8dd700460844415890d01cd03c62508121167a1c7c0298793105a3222073c6a90cbd036e0038b4300962e942a88b47168211b45a48a7501762d2a052cf6b09be1c4a025c04b014a2d0421740a5814a001c0e78b42814b012c5a08b4916861a2c5a58b470176001a025c0070096073c5a1404b800e2d0c5a381cb039a012c05280311691029640f84068097039c0528deb013e2d045a4803d00623c140788ec51bd633440d98007168636a4056853b16ee2c340e581cd013e2d2440f8b4101ce1abc6728ba1014a2d1c26f882d02ca3b645338889022235a41be812b1ad20df466880d71ce606cc6d4843f170202b429d8b77161a0b8428f80311e0a2d043578ce51f26001c2368a6b15a23dac6e08e871b922ccc1ae8021059e15e473d8e8f01b6355c2d2871f0dce00e43b4804a81b7153c1bd80da825710a47b58ec51ce633440d9843f17020b8428f86ff1eae027c0188f051f263a1c0c440f188423d5c26f80f08223073451584a1033d039e0038b43014a2d1c05dc82d032d02965a0800708da2d2c4f48141000e029416d82d5103a2d0a052cb4b1682001c2368b4914ea029431380bb15a227a45358b4709ea2d0c0e6811b0222355c0738a8b025504467628deb1ce633440d9809f169202ec09b8b47080e2d045a58b431b5210fc5c080ad0a762ddc58682e10a3e3a1c5998dc11ed6029431385211db21abc1e183bf1e0a3d547c981e1167202d40108e7b028615e47bf8f810ad21c74196845514420924088813d0a59050659e856710aa17942bf412b9122050208dc24f075214b40da8986814b04dc5a380a5080e030416d82d50e1a2d0a052c09f16962d04003846d169229d458780bb026e3c1456889e914d637ac7c98ec5168e25c427a81db16863a1c5d081cb1b5202940c08129000220745338889023502967398cd1036610fc5c080ad0a762ddc58682e10a3e2ccc5a084f5169637047b589e903b61abc003846d14ea2c3c5688f550e2222cc10a885510a202946ab8b39016a05640108e7b1d1e0b0409585fd0d4e07142848b5f13aa0dec45a81f4825313d45a58ad113d209e415a86df09c61a24114876f0ee605e205dc00701760b6c16a881d168502ee5a5809f1682001c2368b491bd639cc66881b3167e35ac1b682ad05362e0442b813d026e3c1456889e914d63d547c98ec5168e101c672837d0d5e302c5bb8b0d05c2147c5a18ba104aa36a457086ff0af20cb405d86270a5a22144558ed9155a200453f82530942170477181711d9a355c1af40bb826e3c147aa8ec51bd639cc66881b3167e35ac1b682ad05362e0442b8b47080e0df46058b77161a0b8428f86af19ca2d0c12a86ff0af20cb473d813d000e2e845708da916822d2427a809f169627a47c98dc10252060476c815110aa355c2c4837b1d9a02ea0a8cda916822d2c56889e914d6001c23688ab04b104a67aa832d1b522d0427a86af19ca2d2c56889e91ce63344459816910aa355c2c4837b1d9a147453f8151025204ac55681c507ce094a0b4cb4b14d62d04003846d115608520a8cf551696255c185413796822d2c003846d01be2d2204fc09f000e073c5a1412f88ee0f5c48c409f800e2d1c0978b49026e2d0c0e58b410a9613d42368711007a25c40a8809f0c6e2d2a0a8cb3d00e621541ca871f166212c413c86f100a605a40008791139e270c53387d709521e9c4048b0f0b5904de5a3809f1696001c5a18ba103960734281412f80622d2204fc09f16922d04003846d01bf2c5453a409f96922d043458b491682152c16c8b47080e13d404f8b3f084218dc7aa8149092a29ac7628e7319a206cc6d4843f015a035c4bf86eb1bd62c34170851f0d5e35a41be8ce51b663c14568800708da27a4388897114ea076c0978f6b161e28f45288b431b822e840e5806508520d741008e7b0dfe13fc11f85791db20efc42e824f04920cb438e870302362f8c09b89c3171a190c19b84a705622af44488ae9165e23d41318b5910ce208c06f855c826f2d044b88dc1000e11b453a8a511ed627a4568812f0d5e10847628b471ce6334409b8b41082e)) (q (ReplayFast.packedGroup 6 0x2d045a48b43004e2d1c0388b3f0aa2022405d825e81132d2427a8027181e159a042cb3d1aae012c09e8857069a15ec0b28da9019a0d8c7aa82f91cfa147c17585e10dea20040428f93152e11f42c9408582661a7c1a38311145101c659f84a1026e17040cb8b41035a000442a86e709ea0d5c500406381860c9a011cf5f0a36008a030cec50a3e3a1c0f684d5065a24f42018ecd1efe3e0442c8ee30aa6018201ac47d15b2164a013c027168100be59e885515a6244c4e388730a4604445e24027804e00bc3298b3c805f2d14017803516922d0c31f803c80b70f14060813f1686099c09084a1027a0164051872d00c602243e980eb08da01c41024035804e2d245a1802f02a618fa017cb49005e00f4017802702a62d22017cdeb004e2d2466881b30d5e339406b8435161a244c10c84f510be0d4c02d8b4b0c6e3e4c00383211b822d0c26f8f5715a617347b58b3f1ad6099409084a1027a215c1be80a31b521a3c01a82f9005e27e42248a3716be3a1c49e8c2b18b20f92017c02f0589016e5a2802700b62d24489870f0f9617c459e8b491226215406d86e706322b4c10c870f14d229b45778ae900ee24bc57b80850e3e15dc371860707e613844e0869c810b2d0c4f4896b167a2cfc132812118f2133408181570b4a07ea03bcb3d10aa037a02dcb45000e2d24013891315a61c3c4f48153005d013617d8616805f0b1c5a1896b08da2cfc1328121094204f463c8065019213342e08533010a024c1e381ab02de05b404e82a901a60eb41794027968e2d24003802f00b62d045a1804d004e2cf2034c4f5093d018e09080590b5601a43ca404d81822d1416383c514622d2c41685a704ce02f40b2881d01160cd405c807d009a27e45898a7107a601dc21884d6809b2d2c29a8489168a0a840ee80f30c260132013c007168e00bc060805b16962d141e28095169220b45a18b41004e001c01880a4804f009c232833500c6027e0c98b3e804f01cc04f8026812b0f5c163854b08ea24440ae8094814b030441680bd0e7e119204ac2c70a960d940ad852a80b72d0402d89e9005e2d1c5a48a750f9602945a4805b14ea27a43e5828d012902961468007167a29b45a48a7516861f1c3e589e9168a2cfc13380c1058e0f146408887029e23b4550839a812b2d0c017863f1689016e0178b491682152c0608a7501f226a459e814b0b4a07ea017c02f1681010614a819c805f001c5a282c71d0e33440d98ce50d5e035c156829b168e0e9c7628deb16923dac0178095167a355c59c813516ee2c341c380ab0a3e2d0c0208b49005e13d44f4828d012a2d1c0178b4914ea1f1c23689e915a22cf427a8007168a0b1c1d3854b029203c41f68ad90b52016c0188b4880b70f241e78397125a09fc0a68517158609e402d84c912d22cc43a5404196963d5c26f80410c6e36a47c9842903da15e405280311691029678280a5065a3b647668703127a0e2c1c18dc1064a0b343638b5f1f162d6c0af8b64812b00bc5a48b45012a00bc5a28b49015a2d1c0178007169213d45a28ad114ea29b437387c7006201d403140ad969618dc03140958842018c5a38b4b105a001c163854b06ca056c4c88a6700620c9a03ac2c70a9604bc07883ed15b20f3c13f88c880c71c7c53989710a4a2bdc067402f968a3a1c66881b319ca1abc06b82ad05362d1c7628deb16923dac59f8d6b09420df41ad8b77161a0e1c055851f168609940908065028600bc5a48b47168a2d0c0a18dc11d8a33440d98ce50d5e035c1568d6b06fa0d6c5bb829b1bd62c341c380ab0a3e2cfc2508e87000e04c41a581ed02823c1409b8d5500ea3e4c0318b47168a2d0c5a48143000e04c459f84a1026e01d47c98d5502823b647828ec519a206cc67286af01ae0ab46b5837d06b62ddc14d8deb161a0e1c055851f1d0e37041a581ed0af204841328f6b15a227a453a87c71b5200d412d893d1d9a147477180c7134e3bbc778837506de079c10d808518f1018e5a58f57014a36a4766803504b624f2017cb3d009602b409e80a30b8224f40f68999034e3b34127829916963d540188f051db2018c7c9854b005d01d659f8265110e001c163854b0cfe055447d819d12c621ec14988a9012a1d3c23c807504ae043c086414388da02ec53a8b4a828300c45a44137967e099409e85c102e22662095cb3f04ca14a2088c00711d21eaa06bc67101ad03c6164867c81db37046e48b430d1e2c9c5a0801d106a0842056c8571bd602b2073c78f0b3e2fd206fc72b14a5036e236857c815b05dc066409f90aa16944dc8498802b271c00a4007800e2d12025cb3d167e215c6b586af19ca355c6f58cd11b5221a2011cf7307120632003c0071682008c3298b3c800f012c00381cf1685012e0118b4912262d04025862d0be2001c2368c2f13422e4a025c0071686073c5a4802316822b4c236891310122ba45778711009617c44e3897109ea036c6f58e7319a206cc0038b431b5210fc5c080ad00462d043298d5703c225fc58682e1039e2d2448984f503522b4c236804b007a18dc7c984df185a1abc04f8f051ed637040e681cb103e2e842f889c702ca20b42038ed9018a22240888ce502b202d425781e91ad2153c73d85a107e60dec175863315263d5c18640db8f5a1eac30d888f0dae0fcc2aa85a10b6219944288c510ec5) (ReplayFast.packedGroup 6 0x188c02a88410462012c05482f080972cfc0158b4b000e00043e180270aa2122409e803b043a061c5a1826516920b145b98ad30226012c5a24055800e00043e180270aa22cfc09e8b4909ea00ac5a582a11686099424487390e760bc45be84b1185e0b145908113168a012e08383a705422cfc09083bb00aa06841e6816700de0caa01dcb3f00562d2c0038489004e154400088470f862d245a1826500762d0c59f80270aa200043e182650242001c0158b4b09122d2409e8b45110e06840b58113058a0a7438a807d02c900ee5a38913185e198c573829d046e08cc10e8a8913ce083406e402b80021a2c5a44027800210bc01380010c462d2442387c3168e13ec0914027969200043458b4b167e13d431180070cfe045c5a480010d162d2c00380271686003c5a2402780622d22000c0011689008e42a80e68003009c2a88deb16923dac0038cd103662d0c0118b4b1eae2d0426f8b151e0a0b1c6d4803b187a2ebc0608407139e24b45a38ec30b9a17c456983d10ee2012c0138551000e2c54163803b080e2d1c5a48b4115a630f45d7892d0be2273c5a18a8d00561c7c01783d10182001c5a980bd0e1a11b400087cd148a167c513402b804e15440038b15058e00ec2038b4716922d045698baf125a17c41db897b12ee2d0c1338b0f160e2cfc31f8c8109420164090814b033200ac029404b967a355c31f80bd0e1a18dc0f0879901363e4c76c843506a636cc02d8b0d1ad2265c3fe82f90a3e1bd434f88011d0e07b2023cb470be20c145e283f8807736a4013802316962c5478284df1eae37042a88deb16923dac66881b319ca1abc06b843506a636cc5868dc9007617340238ec300962cf46ab863702b23e4c16782f90a3e3b6437a869f10023a1c0f6404b9682194c01d40478076008c5a08007004e2d2c58a8b430aa2003c3298b3c807737ac66881b319ca1abc06b8435161a0d4c0118b41169213d46d48007004e2d2c58a82c71e0a137c7ab8dc1168615447b58b471d8a018c007882d167a35540258ed9167205647c9848105f2147c01d871f00e62cc40298403091e096c3b28d68807720b426f8b3f1ad604ac05d84a104ca04844ce825b020a011c73e83630a29008e0138551162a001c1638023080e30f45d7892d168e2d042f885d480472d04011842100c1008e5a08b4900460d6201ac2c707460ff2011c061004637ac66881b319ca1abc06b8435161a0d4c01a8627000e009c58a82c71e0a37045a1855116923dac1d380630a42003c4c38af11db2046c1df8f5506620d140428a2b1ad2158c296837d049203b45a08da90e3a0be413086531aae153c01d8f93080500ee163847d01e201c41f6803b0a6e0c0417940619692008c01a86210c4e009c58a8b43000e1544030807516822cf45368913159e226431385f110aa1b9c06d8aed03f6181c0b18647163a280c4498af703c901d659f82650c4e1eec5a0846d032e22145df84ac80c30b1c1d38063130e0cc40444023806a189c0038027162a0b1c5a18551168e0e9c03189870662022c0138b15168e001c1638035074e261c19886270aa23b640318ec51bd633440d98ce50d5e035c21a8b0d06a63c146e08b4316923dac0078f55168236a429d8dc9010a2cfc6b4835d059e0be40118deb19a206cc67286af01ae10d458683531b82009c2a880350c4e2d0c0038b15058e2d1c03183a7130e0cc4515852d1b5214ec6e4808506ba0b3c17c8b3f1682003c7aa8ed90c3e3c145a48f6b02f605f4098807505e63e4c6138b5f00c1008e6ab80230a9e3e4c030408b811210845a04089967e065c5d94085945607642194041967a29b40fd8855107e167c4ba40359692009c2a88b15000e0b1c01a840706b22d0201ac041006a10845a0404b93220d92020c027162a01045a08007004e15445a1800f06b22d22020cb410082012c5a44071952e03c2025c913101a271c6148a92806b010401a8b410f062cf201acb4916820d6400380270aa22d0c58a80351f2637ac66881b319ca1abc06b8435161a0d4c6b5837d167e215c6e0835b1b92033417c8b49094204f42978da90082173478283211ed601c40078ed91aae012c7aa8e7d05d618cc37a832d1d0e24f420182ff012228a4188858a806b2cfc132888701e200d41f5850e80832d040138b15168e3b14042808b167a355c01180070aa22d0c0078c0f169213d45688a6b12e2076c0448ac515ae12c413c8b3101fa22842aa83e3101225944b48508804737ac66881b319ca1abc06b8435161a0d4c09a8b3901da0be428f8007004e15445a1800f1eaa0b1c0318ed9074e3c146e08b491ed60524020847d01e23a1c5a08da907da2b6454b81ed042e13fc1e48af10a5a10cc01d85370af20efc124824f1ad20c04196871d0a9e0bcc49e83431d9a3bbc28e8ee3134e29fc61280228117021404584211681022e0038027162a2d1c5a18551001e2d040138b47010a2d2427a8075181e2b4453680891481003e1638063074e05940078147018a00ec29b852106020caa044c89109ea001c4b881db11ae04a203ac6e710aa001c568871f14da2c54607863700ea16944d287d90f8e2fd43c781ea810b001c0138551162a0b1c5a380631db23b146f58cd10366339435780d7086a2c341a98f051b822d0c5a48f6b167e35ac250826506fa221c1ad8dc9010a)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c05b8011167e0094125842f0a5901865398b4b0dce2b444f4807d126e15ca017cb4b0dce14f2006c0b705b22ca403288ff001a0cc44c8802f07ae0b7c0e3808916ae141c012402f816e2cf411e8011167e1c7c5a586e715a227a44e8853d005e1674030402580ca1f741eb8085087601c408f8025079902261258b6a810b2d5c10783710111020e12882b281032174422823e80ef3dac5a58f5709be01da03ec68b0dce2ea4565407796ca026203ac7c3162e1d744858c2e80d726fc11c406380c62e34288406191222bda003cf6b09be001a013cbf700d5008e3288061004e008a038c43b09720464636401f80860ee45a580710656007c040808301de0362038cb4b05420cac1e38109031606ec0468413063900fe6e08b431ad22cf46aa803f1846171a031c063168d01ae0308bff00d501be517867680d7147401140678eb2196a031c9b10d0d013e41a88250f31012e3468b3c807f0f2c6b48b3f167a35542f18c2317d900d63ee83f4805f2d2c37388a514f6168c407400b857a002a014c41b1649009e400851d0b9a00d2002c32d0009008e1968a7f000d005e0148b3e8027016c2ff86ff1dde3bc41ba86f30d1d001e5b2858100e201f401f400590021c0c53f807116ca01f42fa4001800a00042a1800500020fa40808001000a0fa45a180131682001c33c8b4b168a03c421040139682004c59e8653168d004e00380050002009c5a24005969200040098b4b09be3d5c5a080051686370466880170d5e339406b8f6b0366001c5a28e87064200bc38f87330e6a1cbc39b8b3d1aae37ac6258023016a073c2a3867906a60a440558c2b168e3b0c57d87ef17ee36a42e683d515a635a415b8409009e2ffc35983810e06018c31288af11d602ba017c001002e2d0c0028b4100262d2c33c8b470b9a3b0c0e78007168a0c8474384df1eae33440d986af19ca035c156897f1b823dac21784f5023a37ac2a38b0d06a602ac01780471b520a443ea80410f7609946b482b7059e07b4204804f17fe1acc1c0870300c6189409389d9009500be0028b4100022d0c0098b4b0cf200bc5a340639e0a29fc76c806e809f370400b86af19ca334460085050a9d012e5a38ad30be22c544da886307f2233446586d6808309ac43687ba804706cc06b82ad12fe370414580b305a214c460b4013968a2d040188359168600145a0842f00ca00042a381cf13d22b4427a8007058e14341998679067216540318983070a145c0628a670e2e0d241418a0509e2004c515866b133e113c0858656802727a45688b3d00ee29b438f88550dce1f645458a4104f212c401188c503d607cc555818e800b2d240008547000a2d2c5a08041168e000400380130c46211c042812280270f645a1850d168a28bc1638b3f07de048424981cf04ca11fc009888700ca01ac101830f029e030c1df85bb01a20902020c0010cf22d0a002c005169100d67628bfe800b013c03a8b43167e000400380050a8e2d040338b470be22b8c020883b03462cf409e8247049e00d45a24041967e013c03a80010a8e2d040338007000a2d0c020813d048e093c01a8b4480832d1c57185f11686073c59f826518c20aec16e8b3d00ee29b43738729034618c43df8b4501ea07dc36983d9008100d659f813d1686073c090850d04ca080c2a3847f09420fbc03280350192012c63983c7013a0aa4069406780ea00042a38007009e001419983a70fae2d12027c06716822d145a38001023a27a45718b43039e2cfc090850d04ca080c2a3800707de0b1c02083d907e2299c0454041967e12845a38ae31686073c090850d04ca080c2a3847f00d60284047833f0186055c09e804f177601040cc40678002151c5a1850d039e27a433c8b3f024209941018b4115a2022c03380c50e2e2d14035cb43167e09940e784a107de321c4ce806a811722143dd8afb167a07ec53686e7134a167c306407580622d22037cb651dc601f44d3806f0ad60de47c3807480c33b64030408981ca038c070408596821f0c27d4065893a09a4032400d801a02c203ecf8b057d01d67c98c0280e33e4c1c5406f9f261b22030c33b09a9016e28f84d480b3316437a405586761bd2025c587167d009e2a28026808f072c60c400993b6002201dc2e71689005e0038001002e00ec1e08b448077151c000402b82c229fa013c3e901e1005e5a48b410002151c5a280270002030400b8b430002009c0e78b53168e03040038b45058e0f145bc8267167a03dc25d814b12262b4c5398046802f2cfc00b8b43167e0754044402796922d140008b43007607541f7809f168600040e78001004e001c16383c5168600ec0908b3d094201642ab8b4100562d2c286898104ea1334187402b968e17c459e884b14da01dc57186e700461b8c1f987f90f7e244c015403b878a001c1638027167a212c5a38001167e1c6c5a0800507622b4c4898a73008d00ae4498482804f009c0008b43168e001c163802b16962d0405e81cf18322b4c48983fb175e1f0c08a402b86b22d02013c54700032d04000842f00022d2459f802709ea188c003802b169619fc08b4027800e009c1638b44804f2cfc003802b16961224013855100022d2401d804b168e244c3318ae7185e0a7442387c316860994003813d030a08cc4468a888097000442387c3004e154459f8b4909ea) (ReplayFast.packedGroup 6 0xa456e8145159a02dc2438deb008220740e68da9052e30c43ea8c27164e3dac74380ab03da0092014cb4715a60edc4e3897109921b2c4ae8808804b137c002401b801e2d1c2f88ad318b62c543688219111e01b2007cb45001a093405b8b4900360cc419a8a2b0a5a1a2c5a58031001d006e05b8b45169203a416383af0fae0e7c58a85171621006600680b700222cfc3458487025900567438f6b1666005200bc4db005100565fb80058bfe0012006c011167e2cf401c8015118e23044618011167e2cf4539804b01ea2d0c5a48b450e3e02dc0748af7001a14344e58b470a222b4c1f989cf17f623644e289bf0f120edc267802f05e22cc420f86db001204940ef860b054a10ec42787e909c21134147400d802a23044638af7169202dc5a280e900222cfc59e8a7300961c7c5648019002a230c00688c1118e2bdc0088b3f167a1c7c00b8deb108a27ec1728ae509ee107c36d8066802f004459e8d5513662f746b4805700162cfc2f1801511862d1407a840719ca308c1688387015600345a480b701d23c14539804b09963a1c76c803f1856005c7ab801b002e3d5c00a8e8700222cf46aa89b317ba35a402b8b3f0bc6230c5a280f5080e339461182d1007e30ac0058387015600345a480b701d23c14539804b09963b6419088d700b20cb403b8a7f10022fdc7628ad307e60e6200dce7310c20154196807714fe20041a786511d8a3a7406a8ad3119e23443cb4019968e144456988d9138a26fc404878915de2cc427086db0c15005e0088b3d167e1c7c13740159686004459e8b49167e0054539804b002e19e402889c7168d005e0088b3d167e1c7c1378b4a802b004459e8b49167e29cc025848d002e00940308b3d00222cfc743848f15062a042518b4914e6012c2658f05016e2d140748d5513662f746b4805716863b6438f83ab0fae0cd400c89f907ba1d5c2ba8a57103e2b6c58b852119ca37ac28b8353161a00fc0558c2b002a145c5a48e9b1d3a035400d89070bfa29c42fd898b0392070c26c84e10105006e74d804d18a9005602c801b009202047ab8015065a01dc53f88010ca22fdc4308ec51ce612ac18f803a803702047ab8b4300222cfc59e8a73009608447438d5513662f746b480571bd62c3401f8c2b06a602ac6118b4909963b645a285e300b20cb403b8a7f1002194443080651ce500660128b45016e0eac3eb8335002e018459e8011167e123c2518a7300963c145a18dc116921c7c2f18d551ad2006423681cb1b52207c56d852119ca145c0388c231bd6301c00d88330842014c00a85fd098d006e59e8011167e3a1c6aa89b317ba35a402b85e318460b443478c2b06a602ac5a48a730096132c05b8b4501d22d0c76c821116be300402a801b167a004459f871f04dd006e7ab807d065a1f4c03b8ad314fe3b142de4019804a2d1405b83ab0fae0cd400b8b3d00222cfc743848f09462d24539804b09963c146aa89b317ba35a402b8b431db200cc00c801b106601c46f5877f06a62c345f48035058e207c739808105062ccc7ab8059065a01dc53f880117ee3b142d2845d00d100ce59e801700222cfc03880751bd62d141638e73167a004459f80171d0e35544d98bdd1ad2015c5868b3300161bac05582db004a3c145a48a7300960184040808514e202dc1d587d7066a207c24784a31686112407480330d860a1c42d85a503f100ee157803a8107183c04340659eae37ac7438dc106420164196807714fe20043288c0116be36a4603403580322cf40088b3f003635544d98bdd06a62fa46b48057161a2d0c5a2806110663a1c5a48a730096132c78280b701d2019476c8b29080e14846728517007e30ac02c803500222cfc59e871f04dd00d67ab8015065a01dc53f8801069e19447628861095639cc1578083006900ce7ab8b4909963b6415782f5096a3a6c1f980591d8a0cb45fb8032810b00945a280b707561f5c00b8061167a004459f848f094629cc0258f051686089c133807119ca37ac03e408180222cf459f871f04dd01d600b802500c22cf40088b3f1d0e123c2518a7300963c145a480b7168a03a46aa89b317ba35a402b8b430016178c203852119ca308c1688387015601c46f5803f00ea2cf40088b3f0e3e09ba03ac07d14e201d47ab8c2b0a2e2d242658ed905f6193474d83f300b23b14040407587ea112c03a853481030cb40f6803280fb2d0c517806f00eb3154143801480e30b9458b8830802b3d5c59e8d5513662f746b4805700162cfc2f18c2305a20e1c0558e871692132c76c803f18560164196807714fe20041a780151d89018659e8011167e1c7c1378b4a804b00c45a4401796862d140328b4900222cfc59e871f016e0b6424a8017169200c200bcb29001a073c1f489cb168e244c5698a7300961e242918b8d076a0cfc19e8991047a0224235877508e61f7425c8a05055e0c1c1fd87f10d3100365a280b705b22ca45a180651692004459f8b3d0e3e03a4539804b001a11b40e68ac9004a2d1c2888ad317f627144df88090b7e1f4c0178aef07ae138403a8017024a23e42628445088e2644405852c801b2d240088b3f167a29cc0258b45168600342464025839a2e8423680b701d20b64594806500222cfc47f83311322020403083d7038e00945388507101614b41728b1703a100961eb82d9038e)) (q (ReplayFast.packedGroup 5 0x940088b3f15a62c544d886a30c7218d436b80ff0be22652012c7d7074a029c00d882f0f4613ac1c78491038206fa00dc3a5014e073c05b850d07b21e8c43f849100de110403d82ab0305006605b81cf0f0203a458a89d90b9e18e431a82f10a1a20bc1ec85dd094601bc03d84e5080a060a007c0b7090e03a44e58b15118604b400d8b4a800b004459f842f00222cfc0028b49168602dc5a280e9001a09342968acd028a00644618bdf001d00660088b3f016e00145a48b43168a03a400c800f968e1eac27a8971111e1b5a002c03316862d2405b8b4501d2003c46088c715ee2b244618f051d0e004459f80091bd63b640068d69090e2b74566814517be2d1c7618ad30b9a17bc2e48f6b01aa009426f8035160e00b40178f57005239cc5c086ef000a2fdc5998b0d00ae210c4d9848d0f5616846ab88cf08ad00d600788c716922d1c00880b7168a03a44608af715a62cfc01e8aba806700442178b3e8053235c014402f969202dc5a280e902e500b65a3806b009d00a65a388db017d00960b98b4a801f003c5a140158912007a007cb4900322d1c5a280b701d2003c58b8a95043200ba007c0251e0a00645a38ad3016e2d1407485ef01aa00446b485c91b821734761800f1ce600341268deb090e2e040148b4b1eae005476c8033078a254c325846d1b520b5404d880905962d3459483b514e20ecc2918a2f1ed6000c26f8035161a18f402e8209062200b201ac2e103ae0012019ced91ad22d1c6f58ad30bde17347618ce5079617245c08057161a0b8406a8f6b09be00145fb8e87166500560128b45001a02dc00a8baf05aa192a00ac0b7168a00645a38ad3002203a42f7802500523d5c5a5800d1ad2003c7398deb090e03542e68ec319ca0f2c2e48b8100ae2c341708f0509be3b6400a402f968e2b4c0088b3f005e0fcc2f883b6805f27d4399890b0b2e180a016c4910ced00a600c80b7168a03a40b9402580322d1c5a28b15016e03a410c806d168e26c456987f113ea223c09d89590f3900665a2800d049a02dc0088b3f075600a400c8b4b016e2d145a480e9001a004459f8b150c6e006c3e1837715920092014c7d706620cd4515842f0a5900963e18733162a002443680cb0c760c2427e858c8037011c5a483ab016e2b341e68393162100665a28b49001a02dc345801915ba2b340a28bde801f2d240078b4715a62d141638c5b075e02dc2f883b700222cfc00d800f168e316c0b9401b80363c143c283971db2009458b8a9507fe21b44858138804b2d1c0088d6919ca0f2c02b8ad3168a316c00685f1076e0fcc59f85b10a2e3d5c5a58dc10b9a3b0c0168deb161a) (ReplayFast.packedGroup 4 0x6400b8e731d8a2d1c0088b3f000615442a3854b1692003c7ab8b4b1db235a467283cb00162e040188f05003e355c6118e87000b015c58682e11666004c0028021065a1a3c003801d0ba6057a00fc01100062cfc5a480090aa2152c539852509ea21542d28971007a08d460e801b8db610b407d8750800b2ccc26f8f6b10c20014432802280332cf45a480030a9615440088b3f00e613d401e8234800b2ccc76284df1ed607b40024017968a2d1c0088b3f000615442a3854b1692003c5a5882d0756150429c80b705420b1c00b824d09120cac00f8145028e28ac1e68281193a01fc27c80d906c20c7402f8097021225c401e8b7d02fe1f1c11a40178006152c0088b3f0aa22d2400b80030a962d242a88019146a13d4109401980222cfc59e80031692152c2a88a73007a157a00bc03d0bb9003e21e8a75118e230457b400d80f2060a002c86100b6009c19688330056001a001c011167e10bc5a48003000a00945a14005969200145a2800d00222cfc5a3800f1685000e5a18b49016e2d140748005001a093400b8011167e073c566848704821dfc134800f168e2b4c03180030052006400d87d680532d1405b8011167e2d2c53589e9113604b456281950fad009605b8005001a093400b8b4500222cfc0e78acd001e09043bf8269101a))) (q (q (ReplayFast.packedGroup 3 0x10c73980131692003c5a58037105a2d0c0c18009085e37aa004c2811e0a2cfc5a48009001e3d5c5a58ed9007a177474380051aae29cc11a88550035004e0188b4880172d24001854b0aa2004459f8b3d0e3e13d401e8212800f02dc00185390a822d140088b3f0aa2151c2a58b49001e001c39b871f167a09340098e730e6637ac6ab8b47169620b47ab8ed900163c145a18e87000a3394491800c800b35a459f83cb18460012009cb4716960b1c00a400b80622d22002c00b17023b140028b46800f004459f8007085e37aa003c019168a2d1c0088b3f000615442a3854b1692003c5a5882d000e248c0068b42800f) (ReplayFast.packedGroup 2 0x2c01b800519ca00345a1400580222cfc0048b490006151c0098f05000e002c0218e730aa2152c0078b4b1eae3b6459f87331bd61c7c6ab8e8700090026003800b006e2d145a38011167e000c2a885470a962d240078b4b105a00240068b4280133394001854700222cfc2a8854b168a2d1c00380450016)) (q (ReplayFast.packedGroup 1 0xc2a380050aa2004459f891304322b4c27a8971007a0dac13c8b1303e625641cc4005800e2d145a38011167e000c2a885470a962d240078b4b105a) (ReplayFast.packedGroup 0 0x5a080011692))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400000600000400000a000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400000600000400000a000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400000600000400000a000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 157, 159, 182, 205, 206, 230, 235, 243] 0x808400000600000400000a000000000000080084000000810000000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
