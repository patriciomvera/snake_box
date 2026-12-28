import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da39462865)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc8589310)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8569236)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x124898)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2b45288d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10915f) (leaf 0x122894)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x72064)) (.fork (leaf 0x1141a1) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xc157b2f4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc54839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xde19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121812)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x87)) (.fork (leaf 0x1822844f821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbd5732e4)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x104a07) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb4561234)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123896)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc4d82302)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d44c839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x420740c815)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3946686d)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xca58d240)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e636c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x2022043e879) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xba56d236)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba15426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd1d9c336)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c64859)) (.fork (leaf 0xf61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc357f23c)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdf5b724c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e43a839) (leaf 0x1378be))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xce595242)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbf57723a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdc5b1360)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb6565234)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61d439833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4246)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x12222408809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1171b9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 27 1 5 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1101f7)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x120890)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1181e9)) (.fork (leaf 0x2022043f879) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd85a9248)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b45288d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11e88c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12689c)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xda19416825)) (.fork (leaf 0x1762b45582b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcd593242)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11d80a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdbdb035e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb5563234)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd4da2246)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x10f1a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11f88e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea394718c5)) (.fork (leaf 0xf21dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe0dba24c)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee19c2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1161ed)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcb58f240)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x115197) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12581a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c437831) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d454839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xcf597242)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc05792f0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdcdb2362)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a433849) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd65a5348)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x10f18d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758730c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da39452865)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227c4e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1161e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8d6a236)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x116a2b)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd7da8248)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd0d9a244)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x79072)) (.fork (leaf 0x15629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11e80c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121892)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbdd742e6)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xdbdb024a)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x10a17b) (leaf 0x139842))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb4d62234)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2d452895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd45a1246)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11f80e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe05b9370)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c678cb)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x11318f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcad8e240)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69853)) (.fork (leaf 0xde1b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c871) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbbd702de)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c437869) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda19426845)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc357f2fc)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b736c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xced96242)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbfd782ee)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a472869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb6d66234)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd5da4346)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10714b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc758723e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc9d8c240)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x2022043f871) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xf61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd8daa248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x108a0f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x20230440841)) (.fork (leaf 0x15a2944682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc2d7e23c)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822e45a899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdedb624c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xcdd94242)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61b43582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5702e)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11d88a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdc5b124a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43a86d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb5d64234)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd55a3246)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1131a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc658523e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea39471865)) (.fork (leaf 0xf21dc39857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1141b9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba372)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcbd9031e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61b435863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7)) (.fork (leaf 0x14227c48821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e639c728e3)) (.fork (leaf 0xe618c29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x102a03) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11a804)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c436869) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d452895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x123816)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b452825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdfdb836e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234467891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778ed)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x122814)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x10e1a1) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc0d7a2f2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb7d68236)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124818)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43282d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc7d8830e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125c0c244b784ce12da2a3c125083d15165318541939e26e229fc10b0a7b0cdc19982728313062452b453994c627144f085308a6f1b942964535900a2c0c4044533939e2744185453194c626fc58a89ba8a5f23a447582688a5b2054407827c8a371eb44cb88008a330ebc26f45178c32294a28ac50509a51446447888714dd141e17982f504a513b630e8a52898b297c24684ab096f098412944b18a0a141c36844af94b6142404781ce895b20ac417826885db0bbc17682528957297c529848d071a094c108828889530b7c16d8252891b294c1c6848b8102034a244ca53071a021406942e385c60b84129439f90520e7a240c2b5057609ca23ecef91e110d061a08d3e88f30d0469e4473868234ea238c3411a71116e1a08d3685ef0bdc62b445585ee3152229c2f718a5112617b8c50888b0bdc627430186023122221c301188d11061808c44887f0c04621443b86023102182c305185510e61828c28883b0c14613441b860a309220cc3051845105e0058c1a863f0c7c5e44415863e2f1a209c31f1789102618f8bc286070c0c5d34317862e2e5a203c31717290c6618c8b8885ff0c645c342f996f20be417f8b6a880b0be45b343c7949a1d9a1d4ca4d0ce50e9e5288584874b29342bd43a390f62c2c43f43a1907e0e7e456887885d30ba41294361850216a441a859e868334cc0008d34830b061452b433f91da23bc134433b944a259a029ca5f0512014c148431b973e2e84183c5b514b102462e4809114b50c1660f828318410c0661e8c3f024f049c52b42fb985a2a5c61742f798960a9c62642f1981a302c5f18a9317c9002e0058bf91811002e19d833f063e2f2c18e8bbd06362eb418b8b9d060e0bdc17d8301060a0bc40058f071e0a2cb2005c00b16750bc61788b48860b0c145a9430186022d8217dc2fb16e10bde17b8b80860f0c1c5c7433f97be2f3a19dc31f063a0c0c5fa8bf717c62f945e78bdb17922eec5d38b9f151a2e8217cc2f916aa09fc5ab42f985f22d6218fcbbf050a2f0218ec30306362eaa181c31d063e0c0c17f82f916f62df45ba8b6916d62d945ac81a716ad0c7e18c8b8a863b0c5c5cc431b86360c641838b8c86370c5c5cd43199706000c5c2431797220a045c9430785ee0c0c5bf42f785f60bdc5b742fb86020bec5af4301860a0c045a84305860a0c1c7828f0316550c1e0058b38860b0bc45a3430385ee0bfc5b642f785f60bdc5ae42fb86020bec5a7430186020c0c7818f0116510c0e0058b3686030bc45a242ff85ee0be45ad42f785f60bdc5a642fb85f60bfc7808eff164d0bfe0058b3485f70bc45a142f985ee2d2c17c82fb1dfa3bec59142fb80162cc217cc2f1167d0bde17b82f91dfe3bf459242f980162cca17bcb4105e3293c59e400b94962cba004c00915a6002a165c00915a2002a163c009159e002a15fc009159a002a157c0091586002a003c009154e002a002c00514fe001a153c00514fa001a142c00514f6001a001c00514f2001a000c00114ee000a141c00114ea000a140c00114e6000a13fc00114e2000a13eca51149a29aa139ca4f149629a2134ca4d14a2299a129ca4b149e2992128ca3f0015093e51e800a849b28e4005424b946e002a124ca0b0015091e504800a848b269c00542439346002a120c99f001508be464800a8453231c0054227918a002a111c78b000d085e3c3800684171e1400342098e96000a103c73b0015081639c800a84071cdc00542018d16001a0ffc687000d07f6342800683f71a0c00341f98d02001a0fbc663000507d62ed800683d3174400341df8b2a001a0e6c593000d06ce2c880068363163c00341af8b1a001a0d6c56f0005069e2b38002834b001c2b280048323001c2b180048303001c2b0800482eb001c2ae800482cb000c2ac800082c7000c2ab800082bf000c2aa800082bb000c2a9800082b7000c2a8800082b3000c2a78000829700242a6800a828b00242a5800a827300242a4800a826f00242a3800a826b00242a2800a826714f400441318a720022097c51b001104b628c8008825714540044129895a002208ac4ab0011044e254800882230ea4004410f84a60012084c25100090416127800481ff093400240fd8496001207dc249000903e6123800481ef091400240f584860012079c241000903c6105800081df082400040cd840e0002065c2050001031e10180008187080400040bb83fe002205bc1fb001102c60fb8008815f04e400240a5826e0012051c135000902860998004813f04bc002409d825a001204dc0ff0001026607d8000812f03e4000409581ea0002049c0f3000102260528004810f028c00240798142001203bc09f000901d604e800480e7026c002407181320012037c097000901b604a800480d3024c002406780f20002032c0770001018e03a800080c301cc000405f80e2000202ec06f0001016e036800080b301a4002405780ce001202ac0650009014e031800480a3017c002404f80ba0012020c05b000900be02c8004805b015c002402b805e0002014c02b0001009e0148000804b009c0004023804a0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x1d96000874c8ec70afc4d4453b858e283a165c2cb0a75035e06b8a528c2b185452946178c2e294a383c70714b91c0e3818a5c841b000410642af855e232a3b0c7e114bd1d76141810087570abc1d54759850201ea068c0d114a5036e06d8a528e97034c529474981aa294a06cc0d914a50a261448a5e806309fc018418b8316295a3a3c28714bd095600282548e8b0a9c09d44b3857e12ca0c3c18714ad01ae001806a8ccb0a0c33241d383a6296a0eac1d514b507460e88a5a83af075c52d42918522297a147c28f14bd0a2e1458a5e8e871f6452f4741859628ea39fc7dd14bd1cf64dd8a628e7726fc53147398012290239bc9b714c51c263848a5c8d6f1adc52c4735937a298a385c9b914c5135626a8a628c6b18d452a47058502167a317c62f14a918de31b8a548c671c2c52e45438c66295221ec70514b910de3808a5c883b00242a14413886e10f45364319883a104c60a8c1705e22fe45ff8be906322f3a209cbf9082517766f985dd1be91cce44883a28e5f143409285fc8e3f21e4583887e8e3b295c08c8193031d1c6e168853d06291bf6459879310111bee1dd82528df3015c13946f392de2c244b346798cf22dda209c413180515ee2bd8ecc8ddf15ec765431b86362e8a32ac65517651bae52f803f00b20a2a2b9c96712d6175c3e385728dd326444b88245100d1b9e66e86df19bd1b966f988651be91b564578a548d9b297c14480fb05151b2e68c86851a2d1b266758ced19ba337c6688aa519911b1e6d288171b4d1b0e3668a5a851b0a3452f4429847a10a2360c125084d1ace52f829115060a32357c21f06151a9652d850d011a073a351ca5b03ae073c213806f0499160e2c18a548d4325f4310469f8a7a1a76168837d06251a5652c8a63137a1b0435d418d831a295a348c12114ad1a3e4e489c514dd16ae2d585a514a60e04069468d93a2087c1fc45158a2a298a345c21b08620ff2344c50d039d1a1e24d814108dd1a1652e872f14a91a0e2e3862e8d0300d40b4467f8d2e1a6413445fd893e17f220bc27f0ae50c7652c86bf15e61aea182ca59139a19a435b4303813603c41294301906a20c413442fb866a0cc453642f790fa2c3c43c400b85f619fc17b8301062e30ec182800b179e0c0c5eb841705e22fb2005c41705e20c745f88c070016307233fc66318c90bee63b8c750cfe0bec633467f862e30dc22184550873198c6314317887219fc2098c07062e0c745f9467f9832104c5fc8c0288270c5c5f78bcf06330be45e9431785f20c0c5ec42f9882619fc3408317063219e417c468186362e9233fc655176919e652a8b730b062dd2003cd25000e349a339cd5f000a3582338cd6d0f6635ba337ca551c5a230471746679d3a121c74f44159dd20b2c775431f9de20024779431d86062f7418f8655063a2ee2181c4150cce0c6c18146678caa2eda18dcb9f17420c6c0428a528cc7316452e869b18b5197e6a9823f1aa1073e0e78a5a8cb70eb42a5465994b2273433686b68caf046c0c9818c8cab2ebc0488bb08ca30b4c10883128c9b09f4142827284db08dc136820c8c97227c44d8a6e89d713ac4d584dc8c8f1b6c36c852c8c8b000412f86228c73208c53746319002202c2bf861b04fa206c53746298b4a16a42d58a5309d20e0410a830a8c37206430d462384260832310c96f161a25a230ec6bd14b1186e40f827c8c331e544bd896c859b0b3440b8a5e8c27183c373855c8c1f1bac377852c8c1b0b3c16282728c0f296c0eb81cf011a09cc0f081dd14d9181604682728c07294c390824b0ac90ba617282e883b3076452d44d989b2298a300ca6313e623844db45ff864603dc19445fd847a107a2fdc8d711b209a22fcc63d04f917de52f829100a610041fc8109014209ca2fac7150e32294c02180d48be7186c52945f18f4a1eac13443d188ee0ee41fc424d886210cc1394207845e081c1268a6e879f0f441e782528bdf295431981e90c5d17b627483b709bd0ed61d783b50676298a243c4871306297a2f5c10b07fd17a6219810b07f9179e11a84310bcb10a454d84228b1f0b542c745e3914e22c453745539092154a2f0c9f70a92296a2efca5d0e521c1a2eec86d10d209f22edca990315176651687068baf239447182688bab324c65345d3916622122e8c5bb0da1173e56c86388b9b0ebc2ca456793ca159a2cdc8950b35172e52b818f153606222e4ceb1057e3aca2d1c8950b4516f66f983391be902460488a548b6b37246ed45b19c760abc71e45999da616622c9c59314bd16be36a8a5a8b4f0edc26a45a38f26220458a85608b3b297451587068b3728ac3c9887c8ae315c476e45998ae23b6a2cbc9ed13c229ba2cac4e909b9164e3f787eb0fb5164650f89ed0e5a29022c7c4e909ad16361878aad0621161e4b68b2112d5161674084351d0515ee76384f31d9115c676b82c71db115be44a85608adb1ed43e088048ad728943ce887c8ac721142b14569943629022b3c9f114dd159630a8a528ac7210c134418f831e295a2b0c8b310f9157e0fa81ff04f91576408881314dd156e4f189ef14dd15663ba880087ff0ff455683fe8aaf200c58288008aab109455984268aa7211c13445518f2a25aa28ec2c70a39153e26b8a628a9b294c44a861484bb097412b82528a970fe420080a1086209ca2a4ca57024a) (ReplayFast.packedGroup 6 0x26164cc873892df08a44b78a6e93072164191496f848609144b54955932225364bb89709297294c01d80e90e91242e274890a929305ac54a8170928b0874199831292871b344a0c86302d524fe07680eb14d924f621b8af70e0d24ce2ba841692630244317474f8e9e1dac3b2492f87660ec412948f191e20f34531492d827a1d72494c1250a1a1cbc4048805047e128420f492785162aac147492584fa14b43b8880a924719ac35c49218ea61d9248ec7130d261c3248cc5bb0db6245e2d78af50da1241e4688906922b13cc2748734834314242898736833b06740d0853c897f12fc4854913860e294a487c6850e0d243610f83f90802028434f41d994b6075c54781d88bb7295c2ed8188921713cc38549098d2625f44b949078eaa1d3237dc3b90df524160f881f314d923e644f8863010616322e4c03b04990f1e52f822113160f1c2e4898c91eb084410648f3806a02ac09f803091bf08ec10645cd8b9a298a46dc10b02dd025604a809309a5232e38c871514a602a424648c994c6142426988c7835606a412948c594be00e443048c3842a0832460c685086d22de393870f0e0d227e0c981970a7922760a18436913707bc38348978426094c08383bf035221de08f875c90db0f2c1e4825290d3059c54e816890cb05c4431c193032e09ca430ca5f043e1214144485d8d2626043104851877e213e27484de909b13cc254837d0d5d212e01f819702d91a8634986a09087298c4e588d50e15208e13a827704a5207e46e88df04d120663ba87648ffb0e3c44b8a5e8ff716f470040db94a6036c54587488fe7294c07187ef8106035a238ce4f1c4611c23c3cdf91c191e0e6e78de88ef3373c6f1476d9b563702003c0071b291da66c08d948ce336046cd445b88b619c2365cce319ed19e66718cfc8cef32dc6664673996e334a21dc43b194d106620c8c848ccf31ac6424663883231fa32fcc6b18fd10fe20386cb1b59101e00386731b2d001e32f8407087e001c6a4465f8cbe360a203c663080e1e0c68746638caa1de467c46558c9a1db4672464d888a19e46674445888a199c65c44458876198c654443b8876195464a443b883211146404419887610646364639859e207441382c50c99167e42285a50502170c2cf45c991861da22c5c99d0ced16264ce858a894f28d4502447d946a162213dc4a704f50be617c878686370be45ff831b0c72304a21dc2f9087611f4600457b8b9215ea337c66f0af51f9e73f8e8e8fcb39fc74647e39cfa3a323f0ce571cd91f7e72b8e6a8fbb386423c47db9be2381a3eccdf11c091f566f78e048fa737246ee47d19b4236da3e6cda31b6d1ee66d08db88f6b368c6dc47ad88a636321a0cd0306811e7e68283408f1f336c677478d99b233ba3c5ccdb19e1002e0058ca08f13002c64f478797fe10ea17cc78705f22f523c3cbd117d50c7e770831e88ab3b7c18f44439dc23b9221ccedf1dc90c5e18b8c88880b0c5c643400b862e002c6454319880a31ba18bc787087211542218319062e30e23c3c40518e51e162028c70863f3b8c18f45719daa15c22bdcec30af51bbe75f86ee8b933a6c2e4466f9d321722318ce950c6111e6715847888e738a423945b19c4e16c43378e348b6316c472146cb9b2619ce32f8d7e88a7353c22944499a9a1122220cd4b088119c66a3843e8cbf001c33886731a8a197c6aa46738ce6358a338c6711ae10d0668a83408837344c20d44099a22102222dcd0d080d001e3c1845b000e342c3658d1a800f001c694478399ea1de6670876d999619e665a8667994a198e648865598fa111620c8c688877304418d44198c721954222843b1862303c20c46558cc6317231ccbfd08fb2f445f342ff96ca0bfa20acb6305fd0c7e23e831f082a3bba18fc31f1ded11f623e8639082a3bb231cc31f1de917262e48eaf0cce3a922e4c5c91d7118c63188ead0cce3a8a318c5c91d6d11e623c866f1c7111e62d88e4688e711cc3378e3688e716c4722447188e219bc71944718b623902229c45308e2197c6ae44718ce635aa229c6711af1112622484530cbe356a229c6731ad111263388d7688831104224865f1ab111263398d66888319c46ba443f887e110432f8d56888319cc6b2443f8ce235ca1a0c341087e1b2c691443f800e34c220dc47908361b2c690441b800e34ba204c47308121b2c68f4409800e34b2203c471080e1b2c68e4407800e34aa202c40508a60c6461a8440880b198c630431b8636112421f841b18650c6e3318c5e85ff102432a831b080e0bfc20286788c37011452942879182295206ac6d70db61b7436c86310ee209f42bf88050c3618e2069ca5f14a6010c06a80d3050e2a24306453f81de031c07883130a7e0fe2311c0010f2a1eb43118a5e8bb31a142ec474d80021e8c3bb874c8c5327344e8821f080110a6281842884db0004136410185060ecc083810085e70bcc314468d94ba28ac38045eb939a1a322c7c58f14c515a621985ea80f70a0404082d700f5002600485688d7f27cc4fb89f90a8e296a2c8c0090b211af61948ab30655136e52c86bf15be1af207dc0fb02120ff209dc2a70866046c0c9810b0275135e53184db1582135a053c285014d134e2698a6289bb137453146d38da6296a367c6cf14b51aee35d8a588d731ae452c47678d7e2962368c6d114b5))) (q (ReplayFast.packedGroup 6 0x1324266810712261a443ae4b49843a2a2a5a3c7fd111a0c3a5a2c9f713812abe1948aaf064d2a2e1898a8b06192d0e10e82728f031dec3c04b41843e0e341894b3f8e521b0a59ec7fd10f521be437853a9227051c52b4085810a244a59cc47b16712cee4e789c09673010c0b44b378242107a59ac9cf0d6d2cce05084229663297c10f85f6965f1dec3b24921939a270246ec8dd12411df63bd877c965b225443d4b2b94be0e344ce422184421d5418549218f3224823bec77d083d02c605882fa965307ac17d4b27919e27cc4e04b2580aa01440b64b238e0e1a140c7471994a61c6401d8748964304340b64b178e261c640b54403821610cc2014b159b2236bc6d886c71afa1da2587c9f50e6d01ce3a580730e9117e631d85f8961b14cc10f4b0b94be087c23a8288813f05a404f816a96131e4c583c89510f923d6169823b11e92a9e087827294531e9c55e407b811e01ea2d3ca6309d2169a506ce6f0fc619bc2b88a0d1cf23a2431886ef0b3228a45534b0587020e341c988810f26297a581cbf905e12c061848abb06152af64598878948b295c08d81930315284e153827c93a3088452f49cb844a2af43b24415882a272a18cc9d118f6295c6338a3f0632320c64b4a0d882a284a3eeca0d0fb911c65228a0d08e116c650685b08f0b27443c2445b941e116a220ca0f0881112650784488f5b283c3d6440593a2101220cc9d106310bfe17f89d108310c5e4e88316880f274450782ff080d001e17f89d1141e001a326c9d105fe193221fc2ff13a2283c21f8dc08cc70bfc4e886628cab0bfc4e8865519ed10ee4e882ff08750bc64e882ff05e111164e882ff088a334a337c4150cdd15ee20a857a8c63105431847e1948a1f823efca450fbd11ce506847288f3283470d847895ff29147294afd948a3952451c8a30e812bde091875c88af115c243858695eb094c174823b06452bce10f837d05a20c2a578c12503ad2bbe3648cb119751bb637886ed04f92bb606c8a8101ad2bae3bb8a1e95d320e441d826895cf0cf407e827286870b4429e858c806f294c1c180370e950cf619e834314d92b9612f826504a52b8653189f70e6d2b7e1c0858c95bb30343218c0a8ba3372c2de85d095b7296c286812503a12b5615b82b914d92b4e456888495a3223443d4acf824a0632528c4151cf629443f3857b0c622b362b886ef0b322a9a564cabd158719fc4b34abd8f221e5c1344ab187320b4419144a5893612943ce878992f625c2005c9d10f12002c51f8c78801710140054a459c9223c472549d1985a0434617441593a2295a17fcab105fe2914529857908292ac652f8415008e0bfa506ce1f1c3a2834555c38f14a52a9e773831e953f17043824495847a125420f4a99944a21ea54bca630a061732250c4a1092e25aa46dc19311b52a4e3fe838110f52a46520894504e52a364fa88e113812a26250849712e12a0e4598a5494ff08f41cc832c8b7f16fc52d4a7d944a23544e04a7b806a00c21c4ca53071203b406b4a79834e18ba31ec635036218ba2f9ca6313ee1b72183c3070b660c422bbca530c7a15dc2f98adb0c2d29de31f864114dd17ce2f98a5294eb0c1c2d9858c806700cc024803093e3125c237400993e20022491ca590db2248a30eca590db219ac30e4a7394ae0494404880b0b0612840c24a71842a22920ffc6b703fe1aea452c23904190e3e452838f14bd29ae01c803094d309342aa475b94be14b43ad827c94cf107c2138235014a09ca532ca5b13ea19ea045c50509bd01f6045807c94c327bc00449cb9cf61f9c4e58a518b0a3a22527c2cf0e8d293608d84330aa91b8666e86e119bd191e27882ca8ba3374c6f38dfc8637296435c8aef0d750be652d852d0c8e1742178c2f905e20c6a525ca41049a281a524c3ef084d0f961f28426948f020c4314a45882a011417f496392c6257c3854a4381ae01443a54a4181060cdc2c64a3f991a066c64743459be60d146fa4a3d84e6218c01d89489477108c55884269473143c28186dc946f32cc65d47818f020cb251ac76314dd1b8e66e86e319bd28ce072827283f71b440fd86c2801326640044a2d8476107a50fc7510ec928762508a56943709c41358252942f20145808806942b15fc4024a139cde16143f18e791d12272a507cd41044a350a506ce1d0726387a4e3c42f138d1cf666e86ed19bd1b7639a8b210e791b5e36b86dc8cf7296c36c867a941702142d9874a9413303460580e301d209ca503c23b0bc9281624e841c93fb068c25946dd8dba29ba03ec07d0eb127e602688f293cf020c1264115822a29b23b7c52d04fa1dbc405475b8eb61cfa4efc77f132e202a1a6c34d04e5274675384a11d51272e33786310ae21bbc21c859908a9271e2168a6c937f1dd43a988d70ec926f636d827c937716a438249b9885a124421345bf8db616fc36849b78b4a1c124d6c20103fa1b4a0efc75f0e86077c3b045f38aee18f42f949ab88ee1a1a4d4c5c30e09209631e855e904320944108a6e934f294c31d85ad0a2d24a629a89289233246452d41c78382071c0c249a5815202ac12949a394b602340e889a180f201d406c499f932225d44b847578eae1d324ceca5f08f6010c144499383a62a640ea498d815202ac436498b835606a44114905920a06324c4c5030a1e1cda33dc67b0da5) (q (ReplayFast.packedGroup 6 0x2bbe52d8cc919aa2bba629ca6305ce142460fca63183e134a628c05504e5313e285841c989b08544d24c4b807e0aec5544c4996a239e23d4c7a30f5209a2623ca63076e298c284858e988b1b2c22d4c43843e13a42004c41808e185261fc09d015e076261ec21f052130ee1958a8f065930e610f83f6986f33740f18cde986b294c041838d01cd30ce085816c98631e9c6144c2f84d222943b24c2d8be2285a581cb03179d2f4665e8cd117a130ae446830110f530a6459880c984f1c8c6ce45a789d20edc2d38aa309b930963cd87a104d1308e1298c21811e0c8a60fcac709b130762e3885e966f21b411e8b369687015c06d4255968614f4139824d04a9306e11f880698330a1c4024c179b4a18346d34c158812339c67d4c139b4a16e46d34c1185a6094a051c0a304e5303e0838ae495770c8c55d83249813042c21983f6980f041c1fc4bbd861601dc1894123805a05b2080c123020110265de840888b72ef422d441b977a106a3cfcbbd0f3d0d065de8340880f2ef42034007977a001a21fcbbd087d301627483af0801300e347870a980309cc29e821906212ffe44a888497fb1434046832697f70af41454bf7925e09341ff46ed810a1c1236dc6db0dda1b640ec46db84fa1bb436d81d897eb0b4c116820c97e71ff43d38a250ac12fc64708bef932e25c25f6c329064e0a1c11f880a9507160c0268a831009291e189830f0432291a5f5c4e309ce2e9a5f4c23d0852027420f4be785da153a06dca530076036a5a2c83f168901860308065039d2f86092842a97bf160c0c24bdd865a01c41914bdb8a06143c39d45a39166168a5ecc2d105b20e8a2a0ca63106615025ebc7150e1928de67586c90dce28da5eac2e709b92f4e3768a588e7b1cf452c48279b4a209c6d34bd199d232c433b4881911a1e4c4404bcd821a0fe25e5c7fd111a26725e4c0a108012f1e0f786b6978b04945a54b5794562d5a599ca1d132e2eaa08ec11d1665199633e866495a328943ce8ad0873f1e9c1cf4bc38bca295a5e0c49f17552efe27984e90e752ef668481ef1a0d0c5e18b8c7b19052eee6de82d91b752ee652c89cd0d6d2ede52c89cf0b66043438a86b6976b1924327827c896b13cc25a873a9767171c31e40f781e603dc1884bb1821e03fc18840fd911a1ff45a380fd0615122e5298253134a122a5d7ca5f08ea084c1444bad847e08e44004bab8a0a151a5d4ca57028206125d3c199032a29b257cc97115f2259a2fec5fd093e08f45628420974b297c1be821f00a52e8e0178055030d2e866338667192e326451f8c790cbd2e7e4fa89cd14f92e763a883010ec91b963948634834737f46ff86e51bbe1de20cfc19f034614f2552c83f115e21e23c7c729086d0f3628183cd0bf91e2e3c7878b19ba337c66a8cc9154a331a57ec2d905a21c7a507c88d10662212482c7b112d11f862c08a168fbf295c19a8331113e241223cc4790fc1110623c87de881310242204405880a326a18bc31719391f8657e87e08b632bf473444538b6237e470944498892283c2298d8e95ff11246c54723889236222d8c5b115fd11ce70b847283df296439181ef14a52db634987130e0529c60b18b6c93a3059447685f1139627443b2484d939e213216dc26b05b629c238cc7150e312d062798b4095d71e445754b9b8e2a29724dfc79b137d2e66393863f0a851d5e4688756916f22dc52e48e78b521c122cac8e114c6239c2ca4b97876208ec46146c18a0a1b0212bc3c904ad284e13083c311e9237642089a88b732074306882714250ee642388dc84db0ee4169821504d916862d085b90e09298645c8a60972b0ec4172823b0c8924f649e8a5c972703d408484208b6f16dc2d08704924f249c52f49079062241a333c7850ccd1fbe3f78a5294ff0b4453f4b918f621ebc1344b8f939e1cd25c6c9f70e692e2e1e183c504a52e261068252879f0f3c1064b878ebe297a5c2ce1508e5151653188ef0a892e0e02680308be717cc5314b819186094a2f9c82d139e17ca5bfc82d16fd19a633486648dbb1b745314b7f867e273c5a24b7d877a0efc1294851909e21441de82528fbb1f743ef4b7b95fe38442d84b798c8629524c9c99314b52dde3fe8891112a0c2410f8a5e96eb007400d8a0914a62b7452a4b738f4e22cc43c4b718e5229524ebc9d70e812dbe3d3887896db17ec5b5c7550ec92ae63638a5e8f0f369455c8da688e31e1c2384b699cca29425b3c7af0cfd28c65188a5c96cb2954459862e91cb1a5c472896696c722cc448888496c31e54243897096bf05c4542816e95db229413487af10f1039e5768a5281c3271c07080e704992ace08282729227296c66386e719a2339a212c497084a2acc4894657809e172a033c7fd14a601cc033804316bd019e5298073010600d4576808700ce1632077c65714ad019e077806704a52d7e4468a5e96bb0cfc3d7876496b7107c07c8426914b20f4420826885c321042e2870484af0b84108825711491b2667686c9198e33425acc2d50a1217b25abc83f115e1c7a568c83315a12d561e188de8dc7084414946e18dc21b8c13e4b5399ba1bb466f4aa994be0a34554828a8d5f1ff444a88910d5e297a5a0c9cf16811bae36686eb04e52d4657e8e66969f126c0c249878e2e261c3a04b4d95520c3a5a5c497083d244e24b84268d23) (ReplayFast.packedGroup 6 0x23544b64d739aae296a6b8c86302d9355e52c8a5d142235b41738503143a295469b869918ae1e9c52f8043070632d46ab872911ae29c444d8971047e121c68e8747013e0dd41b187490eba0cb26b7c49f14ad240e48188fb12d935b65298cb514a93526531833f1aa1284652e8a55145e28a249bc8f1075e3542451cd4919cd1d8e1c18292880f295c63d8a3f080d016602c832c8e4328444bf87211145066e0cd89370ec535ae2f38a3c9ad3094c6b3cae514d534863ea8deb1a4135963ce8a2511aa1e2268bcc0d1816345c50448a7872a29b2200c401152a0fea443c887114e220a6b1c7270c65355e6ab8d618cfe1e3a6afc23f19450e1609e8c808597120c272838503da0b2a62ac13d18a93576021848507062b941494d5b835612ba6acc08304e5355e2e088e6943f1a5c33f8c25143d18ce31987069aab1c5468f863395f618ca6a9c5d70de535465318a2719b5353e48c867b04f9353653182e7183d352e53b8c5a9a931b9c66446cb8d96116a6a3c005176935160478ae499c71dc46714d4399ba337c661c1e3198515f609e857c9a8323240d583029a7f2c5c35b4d3d80720a3269dc05d0e9534e63d38b189a6f28bc3d38b189a6b297c52984851a3a097c02187a718ae2bec1c18729113631d404f8ae5134a034c1408ca30eee19fa380c7290e0133de0ca8cf69a67011c30a43a78b060e9a365c6770d952b1e1fe8ac707ed2f3e6d28da7104e2f3a0e6c1cd0c29345611f8aba962b319c52b8c7b147e34523c3ccab0f0e2c52698c03514a534be6cc8d189a5b2dc421b4d2b944e287446a87950f1134a62fd896c9a4f22343ce887a98e7010c6394d2585a20bec1964d2381ca0382690ce010fba2e145a88a0c8817103420584331a1d33fe67f841a9a3f1c543834d1d94be010c670405997ba01645594c97992e329a14ac29505112c664b58b1912cd308e57288de98430ba461142ef85de308268dc5a9153d34666d78caa9a2f0a9c5da4295852a1d1a59ecce1167a0a2268ac65f0ba9344e0378089155d25b64b68afb12e134464bd88cd1a0e2bec4b646198f2a1862609c5d519791db652a8bf915ba111233bc5d50ced1816168853d0c09074e04e81d282531b2c22d876918261db2089c113025205ba67dc59713811816196832904621812204ccfb0811343e1968bdd154d343611b83229a1718c45664a85950a297a684c2370419341e46687889a0b0d7c1444a8585222a141474619919a18644cb8afb0f1118664cb86189a07125c52b4cfd9baa379c2de8dfc99f328bc45989da89c313845dd8ba719ef07ac0b54cf58cfa19a2657c2690b02105a307c6bb0d7207bc657457d8352315229bc60f0a6d11f623e857c951b273c5464cf199ca1de2677c71314b1276e446879d110927564ed89d514dd33b61348b3b8b86239a488c8e1144e27cc59d466b8cd62442672c7690ed91d463a88b2e99c720746514ce194be0e0c1444cdb94c6273c3854c9d8be2327266cca6305ba169a669ccdd03ce337a667ca5d144e1a4c3814ccd94aa22ec2e38634992b10041fe84f31929118652e8a2f0d261c0a0e6c1cd0a2d113652b845d08b2113422f846113e1332e4488614903317c43aa88d7103133163aa88189987079c13948bd92f61e544b94739917a1ce24cec829133925865c888af110925764ae89610e1532e62c08804996f289465ac7a716c52f3662d8bcd0a2d2496492827c800f001c3b64caf821a05ba656c5750c29328e4038ad91015317e2c08932979f207413e46ef94c6138427a84dc8b331bbc2cc4bbb89c213945364b6998be2da2506cc5f1419105662f841494a3317c528476d97761db23e9cbbb0fa516d65dd85b485ff2f3c17f4007979e328c003464d979e328c3264663979e198a32acbcf1946195221dcbcf194610ea178cbcf05e1175665185d4888b328c5e784448017328c0058caf198915c662f85708b33317c2cc4cab97763712654cca31959329e6518caa994b2eec6e34c418cfe25ca450c8a114be310414848a1914215e430a499d8f4e2672492c771124a2b644034ca18c4a189c40045cf8b9e18d264fc8bb0afe1dba64ec8bb1037160440040d581aa1dc456c88ab100e206c36b44db863a136a309c4010816137229bc6130a6e157226aca6309ba2a8c26a4c41871e31024dec6d91379326e4488a2f10f52f361c7828889b71aec26d84f31799325608686b6933b22445178ad2825728bc386411587fa04541fc812b07f910fe52f83831339101e6518bbb179e101c3b68c61087d2b3662f857b1599324e4be869312d13246243816a9087298c4198842991714345e24c89943a125c19d4c8791661e9c43e4c85808a105a33cc6790811220645988809903010c63a4c7f890e25a263eca63139a1c2a63cc11b085531de55a874698eb041c639c48502d131c64bd88d512d131be0878c6d815e09ca635c729123931a601780550b951d76043805715650e761ce841c822f296c09281d88143029405081708207045c081875c98cb297c242874698c7298c4198b8e98c31e1c6c84c5f9d9e143c76846c999ae1b222afc55f18b5067e3428706833b06740cf82fa98bb13a453184f312162c7c39a4c5b8a2e2b5c276474194c61cec3a0859683cf1b7c0f38a5a98b328c43814c578286295a2afc6b70abe1aea62ac10710ed)))) (q (q (ReplayFast.packedGroup 6 0x17ce52d8a590be6125c52b4d7f90c6183a631ca631456318a2f9ca630be620cc04a49b3936a26cc4b34d79802e35de00a8019147935d66d987d29ae708fc4004d6f988a1b9c52c4d6d8d8e35f2099c45d026617cc04a4bc792922c845e34b87970e1d0a6abc26b1a1135566c886c719c9110e04286b6863f110c18f4d398f3a28bc4b5412b8e2a04aa4b0ca2f12c10ff651585d2814b042c1fe80a502d9342e2d98a52814f020c0534d01835204023b1c0430ec533162968924995337f42394ae395fe36722d7cae30b5d329633988a28eab027c13944558eaa2cba21fca5f04c610fa21cc43908a9302e59086b69227244c2044bb5981a2ed46054a7994aa171c45d8a79195d317e46b8cc498b30bc432f4bc39b6632625cec5070a2928ce606893f1815277e68c82ef104e1da45a98c44826711740998a5d19f229523f0c795143a1bcc47688ef067e295c36287e0930b37b47004819847e1792270c9ff0e710dc651980e0858b27fc4c2413394ba287404a81331462297c5ce8a53008629644ef869718ae295c24f8491073e14841c18a55167619fc40c85f10eea328c1d7848518ca0b1416782c90bd2347413984e106e201cc654840093bf296452f8b9d14a6010c52e8a1d012a28c462f8383194a295445d8d39075e121463285e91a3a1e9c1b8896713be294c52f84851a3a0dc402187a7075e17a41c18a311aad277e52d850518b207bc2fa807301a6015c126827313be2f0a654c1eb138d2f0e07a8bc2994b127c52b4c5f946228a452a4b9d94ba267404a48198d2e206433f4b3793ee29f23f3c5b11cf2161474487e71a15291e1c68a46801b003c0068b3696bb1e640b28b9c8f3f05740b18b5c8f2f1e5c62f44498f3e11221a0c34108911eb63cf87ac8ae30d043d644438ae2110a21cc57108711f4e65287d2994f32946ec4c99994a375a202c40519510c5e18b8ca88837340420d44e59932329a270c4e509c1157e2af8a5285c70b8c531478f8f1e2972307c31b0c1d2fb65578bec9a3f347c52e47018e0229726a3cd5514b932de4198cb6998b20ac6624cad995a294a625cc4b14bd169e2d38a628dcb1b9452a4a7182ba29c24e8c16313a1272e0b181651395346e1d6814108ee27c225fc8f1097d09e63d9827884a3094452e4cf5906a346a2bec3bf0af90b2e29082ca98df234c67a46338c66297262dcc5b14a52fd61078bf485b70ec416d4b99973229525cbc2d3172d0ea608683a890ef0224637445b90ee116a612c88d15a52cfe33f8c2512d519f633e8b3e9a6b30346058d4714112dc65b88632967f296c2e38b3e845708ac1064d27945e349a694c1ef0e0534166328a5f058a121403980d310c6042c0b34cab835206ac57249bb8b8a26ea527c03f149d327609f813d04a5195632a845a914322845294c0f945e1e9c4b34ba185ea2e825e8c1cf00de075a5d0c50716fa15f2450c8a1051919e667386789147228c5e842e389d20b8c26a4b6f8efe3272535c3751a0928464568b6e92c322bc4ed45d58baa19ca43bccb10ca91c26512879d115e221236ec89112c11b163ca867f195e1f1c250409594ba025467c8a54852b0a5458c469587c20f9c345c16f150205b226dc1ef12910c6618c8ca6870b2e8465342ef9b6232aa14ac97b0d2e1a646128d2884a31ca468f409594ba28bc52f8a1114ba29641288a5f1422297452c8a1d012a24dc24282ef1a3a1ecc1c28a5f090a28441778d1d14b2297449b8b9505ce295c52a82950afa2694572808f035602043ac429594ba296452f8095090a0bbc0218a1107060a5452d8d1d09b61ecc5b18a5489b724dc2f48b950a06287426d8a5718ae297c0218383090a07bc58b8c811a6a065c4d285e714d5136e3948706870b259c52a8a591a5a296c52f84851a3a1ecc1c18043052a17a45ca8503143a21dc52b8a9b0afa26945728c0f03561c24257425194c635444e78a3911da238447888d50dba12141288a531a3a0e1424285e914b2315c33f8a57050216a42f38ae51902041c0f784db0d890e1652a8a5f11aa12145298d1d0f660e0c021829511e217a45ca8a1d14ae0e146078702870b1c0c4d281ef0709151611f8c2084a3298c52c8d5111aa23c424285e9139e1b7447088ed147215142d98715176e136c35b81ff0d160ea41238675094e1b14386869504a2280a362cc570cfe295c42589bb04e6024436281e7121e2b6a384c6850e11355e281872917ae295c3848c0f94be12143a381ef0bea01cc0698057194609cc48f85e694d701cc139487794b21c5438142ef94a632d452a4183981e212a04aca5d143a34dc5088d7314ba295c6ab8a9b14aa1a6462b8a591ada297c0218d6f07060b9c2818a1d0f4e32d46ba809506ce0d8c68e8a85090e25b447888d50bf6237c2db88c914d6060c54189a30b7102563d38d7514ae29544598cb50d32315c52f804307060b9c2818a5905de23542fd828106c216dc04883230bfe08fc65188010c56226c03985b910c60a3c0b88373012a2b92177c7a71aea295c34c8c5714be010c1c18a5905ce140c4b884871a3a1d1c132825f05de07bc2fa8b17013e015438a81ef06ea0d8c2fa80730eba09cc07a8c3a85df35dc538823f05de308443681a910ee041a6bbc67f05020d844878ae5012206a40e74d7585ce26341bb80ab06ea347446f84871192) (q (ReplayFast.packedGroup 6 0x12ee35988a08747296408bc11708ed05be0278272822f29541d18a5d099612ec266852b146222cc52b8a29106605bc52b84970282297410c88810e0e177c3428a5b022e3294092806f179505be52f85a30f26294c43e8d3f03de1c4c6d18035007605bc19b8b4682df14ac2d18a5314ae05040b784cb09761a44129808101fa09cc46d4da394ba1c4c0f787fd1066050458b809f032e2a4269fca5d0a5628c45c187029797218c0c648818e2a22045294b8394522d3634b86990aa51d3629782690aa61d32565c8330e6526c603a8b4c9257020c07348a3866e01dc1874881828211ec0218b170cdb227c52346078326181a32cc553173d181e08c818c8bef19fc3dc45d988ee301a2cdc08101cd11a65ad8272874714ac518846910661ccc529859b17960e8a29fc193032e14fc431459b946214ac23488330f662af452a453f846a228a234c46b14ae11a452a869102de28c42958a5d097614fc52a88b30bb2166c38f8da314a5176652f847b00722fcc366453f84a61334459853f1656368c38f453f94a61c5412885d914b6023c6524469946214ac2348a5314aa29743dc8a2914ba211c424867e895b0464303446994ae29740b784cb09761334295851f0a4a2b2c5188a8b1656067419b83390f261a4452a88b711662af443e89b10ffa0c2c0408253006a11a40128a5d14ae05042e58dcd08ed11a601a8889112629544598793028229ec0198b830b0609cc23482a714aa14d4409852d0bde1a14394872d187e14dc2ae8401125612b2234c497149911465de85f6841b1ca452a416f946214ac292851f0976132c4408a59042a2974106845108d205bc4598a5482df295c1308a5f0f66166c5298a8b06660cdc0ce866d135e21f43fe830b010a14fc32c8a81007609cc0b786b70e26236a29fc3d10a7e043401d8d3e8cdb2af452a420d9596132c10a820c82df0434336816e8cb32c5c35b8659164137360cf8b170282295a106c23b04192c9e4e6883f164d1c9652e870f0e4a1c1a6e4c5a314a92b4652b81410936366a440cad104222202568c52b15a2297a440c52b106637244408a549b93132c00980111596297c25b88de9b8f1e4c507454f8a9e298a1c8c3911b252c7658e89689b8b294c1c6807280ef01dc03483289b87021c0368328960f1e74583887d14a62d1e0418b46969b02245a68dbc9b831e1452b8c7b1906341266bccbb15de335c51b4b078f3a2c1a6dfc8ad0f4e1dfc4004dbd811201d41864dbb83de1c0a6dcc25114a6297439481410bbe24f40f78a3d08ee236a6dbc21f062936c6286832e9b5f121c4c0816e995f17c46574dad94a6297c02180731285228e68785e4888b2c0c3c28c83192e32f422288a314b10f0e11d83c3191510e67448631087136ae52b818d16b6218a566c7c70c2d2aae66486548af735ec6aa44398af62b342cc8a3108710e1e1c38aaa9b53298c2a98a250e152c3e63e8c38813b02bc04e81d096172c3c531435994be0df45854309861a0b64186830916ee0d6443d4c519292027c628460194c6289441f86008e13225441f87089b470b641998a8a9b4314f45454d9b832e012c2ed4c338a7a227c6194d978efe22ec4004d57890a355c52f4d95925e17926c9c4830c8d355e3ca848708ee2fc2256c68f09591f9e73787e693af223c4eb454f8a0a153a612c79318491a2652d81250d112f265e483f89a531a14694470d8e521c32172c2e51aad363e4fd8738935b04641394201840216bc4d64d8d905233b21cec1f307391156468845483bf077c52f454194c628ac2a04d8b94c6273c4134d898a1a08f45f04b8d971a298a69cc0ff01e610825c7cb8f14c50ace139848100960aca1bcc9a507060de2676c8af0e3d12b629d8a6e829312b467641478292051a694c1270309341651f8c9697d3140c5f444ff89fe29b224ac50309290e7627f839c99cf160c3174ca594b6141409281ce95e3296c2828af098831c4c381468788f61a1a341c7290d052f9e2848be6801b140c0064a3b823610cc51d4147828e094a616c7130e05308e3ca8b7f92f623346204a79996232ec6528a5894d723a457548278e6a2c7c38547b98e2a1c0a370cd910fa21ee46d28da7104e367440e87230dc2245e673841a841319fc6a941339846094a088ca5b14ba04cc0888a31106220d433f870114a904ce0888a5b02662962088c1110412245a33eca5b140219f248bc4851b0108261048829122d26ee51388ed11de2cfa48bca5d022208242428a5f145e3092104c7a70222082452f84848413044450e8a5d1a060254243896d041220d433f8d38906f25ec3ca896c876b20c441a867f07690e7e33f88d90bf629543948a788223287452e8d0302220e7c309c831106a17ce33f8d36873f17cc1d78a1d14ba340c08887a7073e20dc27486128ddf245c52d439f907620e433f89b28223340c04a8a5d133a22b451787a714a6362452f80431b1a287452d8a5714ba17cc6818095093e12746c48111133a294c52f8043145e29644e78b4511da23bc1cf838314d626ec5bf867f1a5234146c58c2c8223267452a8a5314be010c3d38a2f075e1ca42e98a29113a226c3fe82cb14d60dac0b587490e8e1bbc0884d8d9a3a0a243fe8882822304445d34d8b8b0229526c4cd0314ba025451788ad13b5360e11f87170aba328a6c0c79514bd) (ReplayFast.packedGroup 6 0xbf4091885911ba30ba091c225145e0a0c34c8553034206a439b869314ae01dc194827310c6048c0db867e815f36ec46087b90e0230b46388a53015e05640ae888111c21cbc28680891b5622cc4c140af945e295c2a98cf91c1e117c12788da813b29741b58373089628bc52c836306b60dd43d980af001e0a040d583ff10d636ec3dc874b14a6374452c8a5d0f660dac1ad836306e6112c057800f050206ac1ba83ff10d6295c04d87b314ba28bc1b58373089602bc140837506b6296406c81ab07fe0cfc2a0834303261634047800f116e36ec21b88c10f721c044b3896901ae364c3968a1d090e090404e88a910e6300a04eca570232061c2c1833906c60dcc3d985e1107e21c404e868f0ca62044157409d8a62144c04e81d1184210740ee823f05460bec25986fc8bc322142f0870a9307160436289289103259c4b48a1d090e2f7c6428168849f36a44e48553145e33e44858737090e11fc241896d143a093c3ef831307c615544c78cfb11521c6222fc08511c20cfc28588dd0e0a143403b8091137209cc5fb86bd149a117c09d486b867e28bc34b867f0aa636a439b81a10a6608943b2823f10b23082259c2cd09651c662a98da9110a1786444868e87ff2974517815b02ba1a646dd87b90e96294c0228cae815f297406c836b06e6112c5178a5906b60dd43d982530606026405786991b7610dc46087b90e96294c0228043082e297c2c1862d0e3a283c1a140af812602641418a5d013628bc52b835b06d60dd43d985530e320dcc1b581a9050621ac2a98093012e02645178a5706c60d6c1ba87b30d2602bc470833f0a1614344dc85d30a3622344488b3b14be294c07384851b861782057c09b06e60dac0d4828310d6024c04b809914ae0d6c3d985410686006c00f813b036a02bc05183ff143a121c4b647199b7623043dc874b14a6010c52f8cf90686163444f86071b5e28742c345e190c61a2a28dc3430b1a293409d856908bf12740ee848305f506de0498097013202440db89b70e8a294c1f1868a82470a0c2a98a570f661d9411f8859064606dc09d40d986d60dcc225809b06c60d6c1ba8a5501b229745178a5914ae1ecc042805d04a60c0c1418099012e024c464812311c223b4397850d037e22cc0208c69143a1c6431987030d3219fc2a988dd0e0a02443158d730645048e52e8a2f14ae06fc0208a1d12da2be42438b25032e1c640918b2281b329745178a5907761c0c34c86970f66154c06c8281011e06ac19f867f1b521cdc0d08533044a1d9411f898281b329745178a5907761c0c2308c5714ae065c3d98253012e024c591802d005e05b406c85d3090a2202225cd4114c5026e52e827704ea0dcc1b5844b14ae049404d444b94c60f0446443bb83de1c54521409b94b228ac52b835b06ea026c0a083bb121e1c6402a8051005e2c5c22585da8777295c04d814108be01020dfc0170d0a243c49e81ef0e2a35dc529409b94aa14343d9836b06b60d8c1318a5f0776296404d8a2b037e22cc5078a5702820d0c28d84f315222514529827304a2022228dc3bb14561ecc1318a5f04de22cc507835b06860174411828304ee0c0c29e8a59116e262c52b836306d6178404682730a16209c41f85531876160411f851a8bc322cc515832f065208fc41f85d30e6a222444985e10ab6160c409880890b7265c45e41bf945622cc507853d14ae06f40df890f06521c5441f8a531c1d026e137826314be09dc13a83bb14ae05041b187b3054e064c52a88b31c221a140df809b0b06117c2ed409b8c5e17bc29689291012026c11f885b1841384652b8141092e181a707ca41152209cc62e84bf0a1714342f343bb94ae142c1dd8c549c1b1a644354c23932e308a285c26314be0dac1ba87b31046023c3ac8a57010a383452a44fb8a1613ec5d34e0d811e0a0451588b300f6294c52c889517fe1c54423890f195a09a470687290d11383652c8a2b0d2e2f5a705c53d187533ee3478cfa8bc715742f185349bff297c01f8dfe90d7298c43588d51b51381e46a8c7c89d7143c2754e0588ea014a627cc4f05f5310652e8693188137fe15d89268bbb0a9c2ee4dfb8c7a09f2051c18d0082028a6fcc82714c537de08b89ab876e26aa6fac5830a9137c61bf837b174d022603a806903a101c6044807103a137be1bf837b138d0d3610e8400868b37d41a2834c9267011c145459380960622070c3eb02160f9c5458bbd154d037e0708d2301be09322bac0db0fde09320abc9330aea164a0aac15702aa1d2a6f4c38101020c2a6f2cad70e7d1e863d0867f12652dbe4cb8b6e87f708541fd4961905225826f1ca5d0e2a1c0a4d6c5db031a012c4d64de1847e10825a3c8e1168d01060c680410309377645982f6963b2c744b54d299a52376e54e81869bb30cdc1874dd7824e061258dcb1b14c537564bd8dd18086297a01bc9a5006e094a6e7c28707321c7a58dcb8d16362b821e7c3cf04a52b2e5158aca987b297c23a8c3c9b9b21b4119c2331781368e52d86d70ddd34fe2de8e00968f28944cb87a715f121ae27989cd09a9219e433886b14dd134e28789f709a51d4e3a98b2e8aef294c44a857687170e2c278821f06252cd62a4818d0082299a222c44508111566456855891431ea455e4881912a297a348cb3514b1168e12984cb842a0fe208bc11714b1))) (q (q (ReplayFast.packedGroup 6 0x2fc4243825f04ca0dac5298a59019a010c2be81071b5205b444f8b40819b01ec12940c794b2049406640bb94ba02ec4768a55144a008c52f801314ae031c140808f0cfe23043c7868881770dd41b58a570026008c52f8a5d0176031c0478759010a04945128a59139a01ec5298715019902ee0118a5f06ea0dac52b8a5d144a12141ad80bb0d0a296448e8437121e1a5c34c81ef0e2a315c2a988db14a606fc7078043126e2c5c039850b10c5036642489b6819b243c35d86890dbe076a063c26515ca24bc62a40bb8046297c52b801304ca02ec0478ae5125e315205dc02314be0dd41b58a570026295452e8a25090a04941b1868903b61ca40638759019a1d640428a590dbe0264086807b01761d9a066c08500ea29645a286df113a17fc6bf40c784ca2b944978c5481771c54529409989e617ac5628c3880472954009837318a629743d9809b00462894470805100ce265c5f8896711ca25fc34c85530ba622240158a5880cf22d44ca859080a3263c4a6402b916e33ea013c0cf02d1008e0118a5d0d36295c286812500461ecc1b980130056314c512802714ae143409280230f660dd41b58373002600ac6298a5d144a17f44598dc706b623c447688ef027a0144476828100f60cfc52985810f41014612980cd140e025c02a8433093a02645ff870314a607bc7078d931a4615d2013cc89012e04f4129808f11821c040e7402380260dcc6298a5d145e1ecc011888d1066174a011c37514ae004c52e80230b06009c02887b306d60d6c1b180bb0aa628bc45980d914ba28bc0338c4114b1019e009837500f6008c0138a5714ba28bc092850d06c60d6c1b581010482290449782530a1626e406680c7140e107c2198695093a28f4033831281b32ffc52940bb945e295c09288ef0d2e322446082410319025e06680f1083d019e0f68b2880a328bc092850d0f66056c0ac815d0f42294c2fe8101116601ec129892f019a025c20f402386e6004c1ba8a5d145e1ecc028802318a6019c4598001108e2ffc529807b04a60402033c0670d321e5c2c0861b082d019e3d983730026295c52e8a2f06d60d6c1b180510046314c03388b31b8e036424e8491049e32242e586970cfe07c448781010aa60a040f782531216364c06380ba81b3295c1b9836b06c6004c6298a5d145e0d6c4598dc7024a062c12040bb85f60c4a033ca5714ba28bc09280670d26260425088c10309019e46a8a5711e21cbc47788ed14ba22cc5178dc70a1a040403385db0b96025c19f8553121e0a045ff81ef04a6294c6bc8a4a812f05644c140678a16143409289b910c6065c0ee851a80a30dcc0098a5d145e0d8c1ad836b0f6622cc0288a0f18a5014652e80510a1a0ebc427405194c628bc52b82410b961a14487893d09b5004e04d836306b60dcc1b583750f66004c13f802b004609c4013826514be29540288a5714ba265c4598a2f11ca02bc03388f112aa25c457c8b6112fe296408a80d916422c5c0b683dd116e1c1c18583130e5a021419c8bc70ece092429b85e314de1894091406794b2265c51788e5116602ec53188e10b22255445b871880a32974517805104fe295c52a8a5d02ce019c52e8a2f14ae049428688b314b2065c0cc889f036e061450e8a971aca0ebc260850b0a360364431815f0d2e1f8403b406794c6093a028c5cb0d0a243c49e81ef1291004e1b98097002603c4171809b012e0334078825f14be031c1b1835b06d60dd43d98051012e097c52f809b14ae0334078826b00aa359451280c7002600043d9833b12d6238447784870a1617a42868125140e107c52a8a5d093a28941ad837306ea1ecc04c8dbb0f6622cc2e98bff00ce294c2ba864706e1093e51782418a1a065c0c9889f06860774431850b128a08d461d883f097d077652080770e12294a0dbc1bd121e36c40f78715046a01cc431416794ae295451781250a1a09fc67c8961015e1a5c3818701118229645cd89a30b96061450e83b50a7d048e44482ae822b23c427984bd1b51036644f8193032e2514548886314a602345ff88a50aa60ca42848a628177265c51788e51166142445b84e90b2a13544aa89710aa616444bf85d3111233ea057c30119f102762b9892880a3297428680130002004402886970d3219fc04285530e0a024457a88dd14a90266512884910e6154c52a86c51971015650e89970a1a151a028ca250002036452c8a250002004452b809914aa0eec02a802f1166243c6e3831106160cc429984c1013a295c028805511c2235428681251b2a13c420f83e707c2127408a84610176059a04ec70b0e7620fc4248513064619fc0e180af12cd02665128001002229544598dc706220c2c299853d098202744708099151e10cc6ca40d994aa22cc52c80e70e2a2ffc424867f0e0502be50e8186813b289438588490cfe259c50e899714990266470850d1b623654043824c812f295406c836b06e6112c04d8a5d145e296452b836306b61ecc45b809d00ba094c18182830132025c04981a9015e06a404980990506021452e8a2f14b2048c34c8553090a17ac4138da90e6a142c19f851311ba01dc13988630276078c3074123813229745178dbb0f7230b45298c80815f297c05781a90126025c04c828300ba0c0c0428a2f14ae1ecc34c8e0d0aa633e422f87371216251412783f9044a) (ReplayFast.packedGroup 6 0x296c0018c3704e502e6471824e816b02e405a830a8cf728bc67642f9923219ec17c8924903f295c0c68a87031d207647187af12e11f8652e8cef0e051ee6531852717a91e8652a85c7115e1ca431a406d80da01e40e8479f94ba28bc380476794ae12740928ba28df301cc37c89268eb309a43ba8c2e8dbb235436e413194b2273c2d986ba825b02dc096813114d91d4611a8333064d046e051811b04e51cd6459879317fd1cc61c083428e4f08742188c948e331c64531472185aa1c2a38cc81f0dbb273412045bf8b7e1dba34dc56906991a1e23d84b70a611a0e042831c8cb7205429a41738326042c0b9465380f6094a328ca5f08f6010c3664647902a285230dca5f111a2e1a303cc57143a0f822ffc3ad14d1153e53184e9075e153a2f6c7fd14be096c15e8c3c8bd701b44c945e991c2265c4b345e394be20044068417057a24ca2f0c15d02b216be4708997158516564f987368b2334644ef881d1b49144e2de8dfc89331e9462f442f875e0d36139824d069903063ce8c70817b02f4060830a884b1c5448741cd9336073220ec8b31b8d0e8e2c18a44870f14a420e43558b4a316a1a9ca5f04c62e920e6c8bf0b21029652b8497159d01fe02b8a530e2a0b4424c895f15f606840e6894f12b2259462b8a570d321a5c03f8225043e297c0df8517014a25944a78a53044a087c28b8a5f102620441688499037e1c544af8afb0b5e1c1a052c497075a04943978c8b084a08fc2178815101e2744134890f0b4a15240c68dab18b6157c2c18df1138a20042c68595050e22e403b407f85a212644af8afb034211dc62b8a5700fe31f41d183b70a26262c4f8407f95f6015c529871518ae295c487807f092e0c2203fc2d112be2bec485831314ae01fc1a983551a3501fe4af8afb12161a7452f805714a61c54168830d010a0c4c1c386150af2295c487849903421a4c23b8c57075a02946038273011a36f403f80771046178408b8d1a8bc3295c57d8ae115b516be52a872d0e4e33ea2cac55d040a1c1a28bca5f1bca1d82184c1250081073602b8a5312be2bec18481cd06120b4424c86990d2e154a0e6ca590e2a296419982d1043a242c1868085128a0e1c00c801f0d3e297c24c8005003a11dc0e6855f139a196a1acca5f04c60d6227fc4ed18b613de0238a5e8933298c29585a686130874199805714a6257c4b286990d2e2bec09b8309010a126416c8945071e21f452c87150e0e145c3138a54893308741998477165a21ec52f838f0ca2146c16a82d7091e1bec1298a5918fa301a247ca5f04ce231220ec39b0839015e02b82d105aa298c1c88a5480af1a4c52b8c5708ee151c02b895f0d321a5c57d813715221ff41c08c8714a90b3627b84fe826f13cc2748da880af1a4c23b895f18ae295c34c869715f6005400c81971af21a2c0f681eb14b2041c24785531216165402482fd095229541c082cd1b72015c44d8a5b026e14a424c839b0d0a313a2cac69314ae315c6bc8afb14ae065c2e586851135123e53184e905aa1a4c1d68a5718ae065c6bc85950096123c52a459594c613a416a8693075a295c62b8477032e1a2c0838d7912b2259457d85950b06012452a88b311362004394823f14b6311c26a81ab08d62e022cac69314ae065c62b8d79075a298c16a84e914aa123e62b8afb11361a14394818914b6117426a42fd8722295202bc69318ae11dc52b85471522065c34581071af207ac0f6894f12ca0b3417d848f00ae020417e80bf104600cc5aa82528a8f042c0c9868a859b0e0456f8313010202fc10a88230066094a02bc10707022bcc5808a5f044a08541f589a513fa0b3402b87610e7e2b5c073453f94c62ba466d4531828227c20c0c19103022ed452a42ad850e0ab42ab451b86261ff41be887a8a27045c2f644e18e2a297226dc7e114b910162028c8d062e10646338aa1191d13662878a02874b294c02283a482af055c52f439f91ae0e7a011cb67004512fe4d68a5685d31ca444e413385d204ca259c8290db9117e5e68a52888b19fc6574037806e294a21dc43b0889112e5f38a62886720fc59b43ff82b22dba1f3c1590f410f866cd8a56878f181c52b4391944e2e0a100c8d10ea507f60fe820086e3127c6c44345985a297219dc82918490c0e3418a5485c71ee452e42af84b61a1a151c72917ad093e4158750849720b44884249879606a457b424194c61cec589870a841707b41c841dd90922a7a0edca5b0b5e1b4a0ecc27113f1073e41c8a6a837f272439041b78e6213820b3c82f1675048e0ae8b5c81e3211c3cf40cd868a37ca063ca5f06fa231205dc8a71a49026e52e87150e05008e34c867f0d2e0c045b540138d0a1ca40e7400f801e0dcc1b5801314c6142426c84f30046297c132825f11920dd4436808f0eb201ec0428a5314ba295c52c8a2f0e2a031a007c50d0046297c12c8a550136097c132801314ae0d6c1b9836b06ea1ecc05d80cd14b232dc5128bf1168e23844cb833b14ba239434c85530ba6092c2438a5f0e2a03c45128715121e265c47288e106761a642a98cb717e22d1c62b8487023e003c10f88511216041c5858313161e212c43b81d881e3094c140808f0eb21d3413480850eee328c122820b078e23fc5dc40cd813628940118a5f0f66004c52b837501762d1c47089970676315c52e88e50d32)) (q (ReplayFast.packedGroup 6 0x296c0f981250ece01b412640d794a60e4c06b4bd58c1a3192597c7a5165d022e4c5808a97a7295c34281271a51114652f821f05ba1142555cd6f1555168e2748547027e2df42d14877820e1a2a0e9c3331691068e3c181a2802f005c0858ac710ee074a5e6c6f9021621a25dcca5d0d32026a599cb3314ad2d663498a27068929e663d840500160c64660878b16062c5465e86c919fe11243e887d31b66367457f8a7908112c6e515841c93070b546d047559bbe174239ec21908f61d5232acc450caa1cf44c145139b961e0c289459b94a626942cd41b3836620023c3c7871a311da608b8b5885df34641778c610ed108e611c8bc0908b298c4228b1a8697280460e434786960d1c5d3446f84c614ac23747b78f6e1f1440244958782125258fca630a822c7c6314bb58202094a4b9c98f12ee25ca5d7c1a517a52e7650e849716312e3e531882d171d2e6e1c7837d190d2e1e6ed8184876b21d41da499b93361cb45118d8e88732d4421c4b4f8f4e2fba5a2c7151a612cd652d83c10f99283e0a08b4e8aaf05740ac8a0e8563160c15885568a2b231c28a42c58dae2cd41624aa1996219323f6caa114ad17763f68bf0819b177406647cd94ae1b045d580f900dd1ed63da87cd18c236721c2cbf905e20e1458a8b44970732c466b4b8189c6139c53642ed84a60bb4686465f9606197a5bfca2f190d2dce51887068c3b14842938a6c89d713ac30e476f8f2a1dba1f5ca2f05c50f8e1f183eb0d152c264568b0896df0b742e64b6b8cfa22925afcbbd0616218c067816a96bb0c042314b5599e633fa5a2ca7919e6102259dcebd09a23aea59bc2fb15152cd639586d6966309cc29e8235062603fc2f24a678082299c0c64749803a007c00c84e9085d1be63a486cd0df112ae6d6813d027e12aa1cec527073924c61968327050e24c2596cccb14a52cae52f8383175d0ff63c983fc96530bec29e81eb01ca036a039c74900e63142592ce0514bd2c862748a6311c22462589ca5d0e5218ca006c49f001924e666a8cea926b24d449c8a6e90ff27ec43f884117212c464f589ff040d046e4bd811a961f36443638d2e952f298c16a8a96872f0e5c1988c3a936f289c4db4afb85a2382a4dbc67f136d1b96048808d0dca296a57bc9970f4e25b257ac79d1a0d2b5e3ce8b7e959f143c284873a954304640c9881e9533001400f801914a60b441be821918021a7c52c808509e61c540ff86b70bf2043427f8868951f04344344a87842204ca1d5c3950755196e2bf865a948728ac552428f844a0a3a08dcdd5090e290c52f406f94b604940208af1194a01bc08d4a6b807e065c0b54a69824a160c4fe8549163116562ca8a62949729542e38729149506ce0d9880a94971e8445781f51bf507ee52d87290b8e07ea521cc77140508ae5ce8a62841f083c1154a1591e2113c63f4a0f8cfe26b2435c2b510d5280e2438dd5051127f62c18a1d030927ee43e8b1110f527e63ce897b1639277e45788c915d9274634b8c6e932b0864542473993f61cb44ca87388cd3375c33446dd8dba298a4e5cba716bd26de2f885e8935b265c60746058732181225ac50f096926a63d385e8930730dc69a496b890a25aa4c0ca2f0f4e0e442f4496b91b6227c29e803f12911ef629782690eee1d943de8ca292c723a43bb89ca92bb0b5426249598aa62cb24a6ca57032e252401685ca8a3313a428c47978d321e5a49ec68f048124ce42289a8924b23bc19f85631351247648c8a590b3e0cfa48cc4f309d20902071c0e301060342488ca5f071a010c430419d833a12fa47fce5b16a11d06347874091a311d424d846e88bf13fc22f459394ae065c2c948cf843e1a72172c21505c923262d288dc8ac31e4c2b048bf890a297a351ca5b024a1a8a453ca2f0f4e3772439c6850d191ec63d884168fcf2e145bd84cd88f21f9a262c4e91521118e0418dd8870f1e74638436d8cda05aa0d0ca5303de010c3a5407f80fe11ac52e8a2b06da2124423867f03410db643984cd14be11ec52c8a5d145601fc0d08387043e257c485846312ca13145988bbd06da2dca262c35d0ffa2a621c3c9cd12c501fe52b8a5914ba28ac52f8141117e11ec03f826704c60e446dd82e314a6010c59c8093096e0194262407f94ba28ac52c8873034201fc45341a194be29641718a531656087a03fca2b14be259434c86970aa6045410f88c915f6295c02b8a530e2a243c4af8c570342125c0528387113e01fa464c87b0ffa123c580805d0df522fe52e8693068916466cc8d190b22369a339ccb10ce622e65818b148007334c00144cd94be06a40d584b709a21334453ca5f14ae11ec298487394be21cc52e8a2b1066220426684d114ae11ec2984873906629745158873116629646c58b8f0a1e336c47889cf14ae05045e2823f12be254c4ae88c11bea2002440c7b304c62af2439ca5914be096c4198a5d1456295c6fb8cdb1b1623c439747e586ee36b221cce790fca10e2435c219051d0f0e1a48ba6848720041218808828f295c0928497078602340a38b3490b328c449e464f94ae227c40f46498c92193c3ad485194aa22ec181432f85aa14f4197482f96fa094c17682131a111466281851889771acc68584ba80ab295c11d80548bdf295445985ee904f0b74427482382421552127ca63119e31f2001c6e716a6) (ReplayFast.packedGroup 6 0x21430a84ed111606c431281f516f2197433082e30b1206b41d3478983ee154a183c7890e2a1e4444f8765060d1e4617181430d0a160c2e5461f912a021430f862514a91e2617186850b06050c10f8307113e172a3b2ca5f112a087447c8a750c290c3610f84e906150c1e38a830d060e13cc35d46b9943a2be404a444b8ffa0e04441431b94b2277418e831b08961ae2332c26f1bed0ff644a855307f9198e52b87951632050c2e54643907e0592233c8f118ae119c4b3444f91e2113c24386208aa31214243855114bd0bfe5fc8a5317c6295c17f8add147e206c6098c7b0cc517ae41989c085ff294c5f18add05fd17662958cd889fb334420444f589fa13d453641a39ba6068a21cc5d10fcd068e3c181a31c0611cc2208438899b380c6fe845308e613322d6ccf314ae28fc18c8c130ce61022186c31315160c345298085071e1c5430a442b88ee151a1b1c9971b7d08661d785e681ff28bc196836314522952079c21901fe03cc52f878915ea23c428185e485870e043fe8b7e8583007c00c883712da297c2438dd504320e3467b874705820b0c08480f5085612745c0898280f301e42f545658d2e25a21aac71506a903a632180e914a513860cb804b00d5137e64e8a5688a313a426a432b876e2342192c325157e0caa21fc2690cfe199206bc0850c22035a207c4770a8e13121dcc0df01cd0576520805717de28f20a5c8a102ba297c23a83b71a06052c237427794be13a41be845082bb228416e879114aa05741db8a570eee045c4cb8ca304ee0ee40e784e905ba0edc000884712c6176461643b9908e294c407881509d21e44474877700021d944b187bb0f7e100452c84e10aca16b413e83b9081e137a1dcc8c714ba296c3948a6484ef045c13b8d1a82cb225451b415d8772296c0b2815d0aa62e7c52c43b994ba28ac450877707721e8c0b2815d0aa61d5c52b8a5d028229645e48425087e294a5e4ca551166265c40085830a9122860ae816302ca154c52e8a2b114229520d1c1a30a252ece16b8c1090d721ac52f4bb18e522eca412ca530d761adc4128c5a975f125c5f046cf8da22f4c3674ab988f611ba47fcc1715711f4e6ba88ff0fa51c463888d62970f297c1398481007b0e0c01e46cb8cbe1b2a581cbc3160623fe6308d988df723fc50646b394be11d461e8aa90ffa34ca2bcc2530df6176215aca5f056a1aca146ca5f056a086c14644f78af213da333c685086d139633384e518f6197a5aecb8714ad1026658840914b12d6611f88088813305420486e7199219da5a5cb1718152a3e2428bc690bf2ec407b84208a030d1c431444b83de2a3a1fac05b1949037652a874b01ba190c2e743dd844a265c4b38af90cfe315c52b877710c61d94345883307ea0f7422544f989f2140456a403d807a249a0cec19d14ad206e51f8c9684630e6400c823115f5067619b833303391ea66a58a528e7f22a444488848b2f1a3c2cb873a8dab065c0c98604888f140c3a8441f82b21ea440d42238daa339a10bc21704461cfa19ac31715dd052e0a08a56828b22b4420885e827322b442088788197032c0618b4b0422032c52f8d2b083d04d60a281350272052c19a8b37042a094c0198a91088e078428e4aa798862f245534b2f824a155222bc457090a3602032c0651a752cae5178c3885e30bc42728c7b18b12a6600583170f162bbc62948d3803a2a62334c8d30cd12ca65948a5285ff313c17f4b039b6a326257fcdb5194d1f4e6da87d2956f36cc65347b595fe1ed2543caff1b3d1c8e39187b4883733a420d440999d2102218bc3171981002e18b800a8ccf2c0c333478596061e12178c2f10ccd29a65348a5681172adc04547cd8f9a296a008c011150d01be0378a5695af28bc56b4147811e051a555c0111555166e008859a8a2b14545314a0f85b22d72468c25b11a11d663d48758905f097441748e391c62cba501ca0f14ad1da63b48c4684eb09d459543eb87d629721cec4a3073927664bd8a0283431c540d0451985aa14624c3c9d9130d216e466885a9617317c5314a219616298a3b3c76714b91e6e5ac8a5c8b9f173c52a42b1943a0ac239cca210e7102e63cd80b887ff056c1ff43e782ba0f9a156ca1d055907f60fe8a5a88ab20ac22a417582ea2eba637c2810bad31ae45788a51109318e3c9888d0602174a61cc8b90e261a4c3814c03914a33b2569c2fb155d08063cc883d040128de3c98ad2880b218c2ed434199e631ec2028a5b198e300c58183411b8228da2b5c8890ad52c5618c8c7b080a30e45818b1498ab315445c4c5f944e381a616cde904a522e663d8405063230b4679834119fe22e461c4959944e1e744ac4c5594ba2d62629ccff068128de51b8cfe98a3314463d840498a3002c6588cbf0f1633cc2b84c4f85e21e1261cccc1197a1b2261bc3c10a6117f609285fc9273296c66386e7127130be5178c6a8d67086c3594c2d801633043c54173890a05ca2b1c56315c12c2e51388e1161528de6608cd5146d309652e8c1d8e52351a601ccc714b6002c3c6878b0dce32cc65f4c0185b62692090c283024204f41e585f1173a36aa5fbcb931a721d1a5f7c1ef0e052f7e1328bde955721b446f469194b216cc348464d8c9a2aaa2bdc57b14bd2f9e6c88d990f0d2f7e1c0825f17af010c24547678e26333a1c9c0df14ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1a04fc5010a32294c04f8a5b14aa06ac2c188a7001e23cc43688f5118d140652f897b111a1e743af861b0ec2069c0ef80af11b228bc05787eb0d2e22f20efca5f0f3a25ec30d81a70ebe22343b08a2f0fd61fa40ef88d90c7d077e52f879d12f6186c0d3875f111a28bc48481de813f027c52a858119ea17ea04fc7f51122027c52a80238afe224417385030f3e008c34b85008feb229c52a476b945e1c5c4bc89d6813f25ec3d38a2f106e19b42b287f90c7d0166517828106c218ac38588968047294c52f88a7070616043d38043145e33d439482e9185e17ec44d879f0cfe008c3b5823f0fea26f44b6848702d6027c02c8a0b063501661ba836900b20a2a3fbc7a70ffe1fdc2f9861314e11956245821113b1194e5d88a548ca32f9432f8a530cee1952232c9a50ca5116652f8043071a087c4888ab518c910160a0846508b2194420248d187820aba450c8c11056259a448c49710f9220e40a8b1690fb0f0423e466d835a24121cbc2d5047a127c1ab83970d0a07cc40a85db17d619b23f8c7f10ffe25c2029ca2f14521fc43ff813900a51d0e03c80d08cf7265c56b4669945e19ec42086688b4322942d046698cfe09a446086688b8b28bc45681ad0d2e229438f45678b8a0b8435586ce8a03126428043a7933e0e9c2e9447d82822ae21d3c88910e2159c49043a594a6010c394898d07960ba444d848d1075077e0ef8743074e11f41d2483b9ace21b2415c583143a2d7240dc49708ea11ba40aca2f0e151efe01387150c651e8e01387150c651e66515855310f51e4601387150c651e265d08c1e8ecb298c4708a27035e178429f463f8602276a2cbca630c8218fc2cb47538b06049c0c545a18b4209a22eac5d508111b7651386dc8e17050c21b43bf8f3220f43a942bb99920efa01eca5f04b20aec01e46e583b22e8205dc5b3017513b62c684ed06251b6e5158b268d4f28bc34984368cc3198437389168cc3304c0fa412b8d2e04aa137c26f0a5626aa1eec4e907b912b652f848514b637fc1458273056e0ae4256465d86fa13ea321c10f080114762e5819505ba296c0928505060e2d743a4849d09d2218c0448071061e37c46f781e583ca1472316c9971aa5145e112821f0a2d187e51586428bfb22543ce8c6a8ac725ec2fd8968810f021c2c6446d88da1522261c33f0ac5110e6588cd6820b297c1be821f0be216245d28ab31509014e41e85f2802f2b0452d857d14be005c1be8cab15ca0fd4186401794be0df45608589061a17c410f848504ee031c5428053098e130c5be810500b6005c139441b861a240c47e844283eb332466881f5083517de03082528867273421945f1843e13a45de4579871a0204186422d9b0a08b22afc03304e514062c0814889fb20ac47144fb843e13a42c48bbd0a010f7652f821f0b1230f45928bbd15650efe60984fc877b050c381437f9816010c27f437b8a1a17f21afca5f001e3474479835b18de225a1adc213043615f44d288f3112e231c140807d0be20f721abc125093e2d72183c1250a920c1a172c3bd05c90cb60a181410bd10c1e6958b5c859b289c4198a8c845b2a1c581420394c62ba46c541f79076362a0faccb10ced06c64528164835f265c4724027804e2954316862b06c21e9c5178891110a20c42fb416994be121436682890426094c0838d708177010c0238b2c804f1e9c01382d505b2298c51582d110f218b452a403194be087c2478578804f009c0b4837d14be1e74013816906fa297c1ae8031152e28ac3214031804e05a41c0838f06fa297c1bf835f06f60d6c1ab80bb113e06540cc81b114aa28ac44f8a9d0326065c38a85830c4a1ca43168bff06aa185c52d8847034e13dc57d84fb04d200c41948283011a023c0d788628363298c1668329065a08d452a88630c4a07d20d7c22d04a505a63d38a2f004e0e3c43e862d14a904561df8c068177160c3428a2f0406172a013ca2f0b06009c52f811502d206bc44f858d01761ca452a40bb89de13c453186850b06296c2868a5b032a06640928b5d0112127443182350c8602ec6e441af81f61a142e54169804e297c38a8169035e218c4a241af81f61a142c185ca819f033c0bc858c822b1c540138a5f035e064c08a41af81f61a142c185ca82f333dc0f682fa82d30cdc187808508c6316c3128a54822b227c0cb8a75098a316c3128a5481f7050c1714027836206bc0d383070c3e197450e8179004e0c1c44f8588804f298c0138b0b108e21242f940278e2a227c33084f3153a13dc3428485043e163453a86b70d7604343538169004e1b9443180050db6157c6dd8c6503ee045407d46e58d0a1b943948a548dcb01d40348ada8cc30c4c10f465d8d0a160c5ae812514b61ca452a461f860e2a7434285830a92296c3948a548b13087c2748312860f1a142c185cb0407315c17141b18e2a06c452f861f0406227c3b2831084070b8c0a186850b06172a0d8c20314c61c54183808505c606b42c481b109e61adc0fb85530e16295419f862b0e09162617181430d0a160c2e544ed810a13cc62e87890d6d0c1e183889f0b190c1e342858305c6050c2e542038e2a080c52f861f060e227c3b28310860f1a142c182e30286172a101c203036213a2013c043004d080e342858305c6050c2e541f58c5a1b920d8c89f060e080c38a830f148e) (q (ReplayFast.packedGroup 6 0x2fc4a441ad835a0504060c00914c606b45138143018206b400481df027a04fc0a18a63144e071c52f8bef14a6010c1c18a6311aa21d44b48bdf091608544ec41df8012027c5318a27038e06b475d8be50f0a38244218847109219fc1c38d7d165629541748c7b1992320c682833518f616f46e58ddf1d2228fc3858cf30f362fe43128cff18ce3034391843b08b616d46c2822d0ce21f546f582ef1c021d544d487e6838f002458541c3948217fa0decbc31ada08b20d6c00914c62c2c42488470b06066c09281ad0a9219fc43941ad94c62c2c42388490be619fc43989fc834f331c6688a5b0dce19e465886768337295452d80090303298c3948b0b108e212433f868c82bf0eb45208d6a81ff020425b40f5908a1c6204fc6dd14c5014e37f88848013027c029826f145e027c029849b0282146407a8aa3001223342c1815f15a2176c02c819301fe0efc52a8669035a23041ab415f82be027c02980f50a32294c2c18a5f055e0e3426784bd08c610120b8cba717d6218c041834f061d057e4538a5480a7014c4bd851901ea2a8c04f8009119a294c2c18a2f0f3a2bd433684a513f2159430381430bb6064c02c815f03b2231c1cc8237065d057e4668a2f094a01640a185db0326181c5518a55180603fa02cc1bd03862d72029c09f0a3203d40d481ab14be09745298009119a0e3402981d9118e08444ec8af680a7294c04f805901ea29542c1805314be0e5a02cc51901ea002452a8a5314be027c0d481ab04ba016207ac0f514b6297c0048a53013e27444bd8a2f0f3a057c0b8885b00ad05c652f861b034e09bc615415f81ea297c30c80088253224c4c340f594b6295404f8a2f05d20cac5298009013e186422c40cb85aa0e3402184850b1235e4619409f8012265c51780f5013e297c57a885b14a6015a04fc7a70a32032c0d481ab0012265c4668a530b06010c242838d14aa04a4007809f11e6231c10886e313b2338457b88171abe0f3a094c519019612140d481ab025212dc61b41298a3200240658a5505aa2a8c46689ad0722173207ac009120e03d400489070a32032c529858314aa229c2c0800f11e6231c09480af02be19ea094c8a700b2010c13a40f594be077c33d883519f101662c188a711e6265c24289070c3217cc02c8d1c81e7010c2a3821f17a9032e0048a5b13a229542c08659152d027e17a850715ca23ca01bcc7b17ca197c203867716ea0604094401183f616fa004c00914be1e740798a5b024a004452980f30a32296c0048a5f006e17142c1800f11e6231c5cb4037813e294c02b80091af614645178a5516da0e1404f8dcb18ce13943c280f3066a2d54116800b062e1e2c3d687230b6a16f43ec8ddf1bd6296c0928cc914be25ec2c18e91006e0f343f840378b7a380416a8ddf147e32c45178b6d18ce31ec32f867719e6049455183851b0a372c5298d910b22374c3aa8de7006e003c5fc88f30ca2231c6aa8aab0ef2032c07a4011945e199c00840ff85aa14f455740f59d7a1332079ca2f14aa1c0452a8c7b0b02002452f86c7013e372c3c2800b145e2db463384e5062e1e2c6bd86e717061eb45aa87230b6a0e1411687291b0a1e744bd8a3f0d2e2fe40798a1d093e124424e8497151234ac1d782951b223a4446b85c11b3234646e98ded0fb603d460185a1193e1b642588b6e81eb372c6e98ebd17ca294c6ef850305aa16f46f384dd099a139c2718779146615ec5508cf3188903ce52a8a53013e0b0c51782e90b06291407a80f314a6027c02b40f58b96065c16a84c481e7146452a8b13145e0ba42c181c70d2e2b642c087290012297c3ce897b013e03cc63588a50f420b144df89551322204c33f88f111ba159c355850f03b6049c3a9819b084d03ce5898717145e22dc2c08dcb0f0a002c5b68c6709ca0c5c3c58d7b17061eb45aa87230b6a0e141168d8514be377c2de8deb0fb203cc3ff8d65152d03ce2de8e011d221a5c52f86c7145e36446cc8d190eaa00dc54b80938f3a28bc46a8553074d00de70483911d7a1f9a008ca2f0b062e745ae400994a60e340218a2f0a32160c3d38a5516da1fa40a1800908f60f04298826104ce231c52d8729113601942808b388013146452985830ebe004428c87a714aa160434b81430ebe0b745178b6d14a60e3402185830e520e9444d800911aa17ec4a885c10b9e038c01b8c6b11ba02142d580d106d22dc407686ab0962137427384e3012603a43948ad903820b140ed82bf024e24fc24e84688127172c5028bea806f294c021838d00ca1d840498865006e34dc52b86990f4e28bc52c80f305aa05c4309820705aa007c00c853d090e25ec6ea8a5f071a27643a380f50a0603fa103c9710bf60d84048844682e3295400f801905860b5426240379a6e1a641418a2f14c623542a98c7d14b100260048433152d002604f8519145e29543d3899f0b021d7c56c857f16262a5c5298043071a28bc394889b00ca0b740a1869716da1e9c4e684c10aa6002453e84630ba6279410385cf012216ec2e084470cfe218c000874f02e209f404980371245004652d81ab035232ac47988c710da00423f4ca2f173a199c5ae81250f3e296a234c3a308d1038e0718a528ec3294c5ef88f311ea094a162c22f0b8e1ca40e08b130e2e0b1458886d0806f021401b475f94aa0e4454b45018126) (ReplayFast.packedGroup 6 0x17045b2409394aa296c513809303de177a049c26b14b629541578a5f0b7a377c6798d910d8e29e43ea8dcb0f0a319c2728317127233fc6bd8c27178637ac7008a3f18f6197c60989131b0a366468c85d101263aec13a8a53144e0ba46bc825c812711cc23c8585144e3a445068b510e02024c72d425d87020b4426283af0a8e097452640938d321a5c13a8a27025222dc04942af84d6296c52a8275144e0a5c0f785de852f294c0218b95090a0b444348107134a0d0c0704275944e0e44380426b94aa296c6178a55114e296c11bca2705de1c02086cd871b321e1a040cd7d19c9001e5138007004e1c543834077843e1214168871511a625ac53588db14ea0e2c2c6869d04e613cc27784b50d6e01dc086839b072a272a003c081168e001a062ca8103da07ac1cc82d107c2128c24982fb15be30ec062829709c108c61188272800f289c04088e1000e297c52a8581132e1e544728bf100a225fc015ca270f2a073447085530ba62224015422d81220bb20b9ca5b011a344c17681ab132502fe1358399144e0b3452d88e1139e2b3c34b869915d214fc2be8a1b18420a0411f8a1e800f294c2c18275046e23cc040899714aa15fc0b98cf317ca1e1463384e5062e32c466b8cff18aa28fc5138bef18f6197c65d867308121ed405f8dcb0b6a377c2de87d505a207bc1de822d00860e0c74884851482151c430821f0f4e23fc30c87631cb612043068ce31b22328c5a98ae3047e1ddc0de867f1bd60a0444d8b131c022fe43128cc9088219446068d8717ce001c2e8877908e6114c5a88e6314a23aec2be8b7d171108de0408a5504ea003c11640bf94aa289c529817317de1a6434b81ef077a09d4040822d11c2160c574853f017e0b9c33f8a27039e12141af41738102289c4d4858304ea050c11b8172834f010c1b6417385a2294c021838318ea35e40b98c73034e2f7c54888f307b22fd4245419982d606645298cf7128636b4046833d06ca0ca211bc27501022954116800f090a294c13a8697144e1a64040820314aa22dc47089cf0bd627844f682e7159e2ba40a180430706160c4cb835f06b62bac3ca89550c960a4c33f8bf1102e06142d487cf0122214c19c8bec845b289c52d89f50e5215fc6a78005045a07bc2ef422d944e0bd40a18d2c834f23e44a44081944e02043498344830b2ba447341818322007c68b4113943a2a241608487128102fe473862b1135020613a8a5314aa289c0c282d1030216040898a55030216042868a53030a09d41c082d11482160c5138143010223c419f850b0502218c2e58685113635e451e8949049a04ec01a8a07036a2ed2040c1430f0a319c2728317147e29540c0837b18f6197c60986c90b0236440c285bd1b9609d42c18a271bbe02040f78cf3117216b467f87b515c616d40de87d51bd638040d381430d2e04dc05f41a794be35ec3638d851b3234642e8847308f2177c2c28a271d22243c28e8307034d02062868a5307020b4452085831af202c41268081045a294c1c082d114820e1c05f422d94be1e54157830f147a08d42858d9507b20f4c340411397de044c09f813d03ba297c3ca822d11e20cfc1408c9d042a003c46f422d944e0494450411387020b44520811311e2142c11b8a3c83bb294c1c08b9517ad069e75d86fa830329545138a5b0e02295452d8a5304ea06141c082d10b06289c34b81430d3206043ca8397074e0cfc058808503b906063c28c6709ca0c5c49c800b0f1631ec32f8a3f198e304c66886610892050c52d8a53030a09d41c082d1148216f46e5858514aa3a446ef8a5f1afa116424281a70e4636141168d9101e616d46cc8deb1b4e1f5468c87fb0ba211cc23c818309d23aec5068b510302396a1a1ca53172a010c2468c9c82270e041688a411af2093431084870a8e28f45488731046a12d40408d950bca00d41ec8868816335e41c082d1068616340c9810b0a8e291409d85cb0226120c24e80b0874f289c09b82ae872f07bc2ef42af9af229040e98a9110c6042c1578a44870f12142a38a3d18e60f642f340bf94a612142a3821f172a0e041688b0103a62a446f482f5109602fc0838d688307297c2428547043e24441c082d1152237a40c1434f846a10c4210432f94a6297c1c18043001e2f32187c3a30326042c157cdaf151106164e7827514aa160c5138833126e28e42f3818517de0abc52a8a270b0609d40c28bef139e20cc51c89370bce0ba417a841d14bd0abe52d88c1024a20ac67c82af14be0a045ca84df05eb2e541624185939e20cc51c89370bce294c513814305de296c0078125137222cc67c87a7110a297c3fe8b95008612141628b3d0a8e33dc0f781ed121e2c8c0c2819710c6127457389a3011a0da41b786bc85df050c4e78833147224dc2f38a53144e1ca467a889b0cfe0004162841d14bd0b1652983830086121464089a500e50afe1d88054838b22a42b5405980b20714557427594aa289c13a8847109219fc15f8a55144e09d442388490cfe1c0215fca5b1182049441582af8b020cfc60740e194a635e42a3853d00860e346398b4100e62a440708bdb046a0f642f2427594aa289c514425d943a2d820d2c547090e28542508a4c82eb337c0ba8cdc803f007c00e88fe832306440d28bce846f151c5268a1d0aa1081e1d78be912b9077e58080bd038f))) (q (q (ReplayFast.packedGroup 6 0x4c2069c24d084608fc45981308033049428682970922127450e8a530a8e034c00c823501c20952069ca530a8e0e044318273147a172c345803b18d201240f681eb02f2041c2cd804f01a6094a070cafb102e3062069c92f140d013e12680df138e013c1d540cf9a560d3c43180cf0d160f5c1f240cf87be2922049cc670832002c27283170f16294c51f802d14be1e546bd8a550b7a014c0038a271bbe38244538391190e28a445982c31b9631c45f782d91482024c2868125069e142c4788c88812701dc1748aef19e61eb467f8c7b0cbe0aec0d38ebb075e26d449487c10c4101de0d28a3c805b289c0168693068900b6029850d024a289c049807701260b4402980cf005a023419b83690d7901de03b809b01a501de0298a27013601da069c37d14a6010c5f7808301a234b4460806c80ef289c5298bef00ee2a745ca8c81134a034a03bca2714a62fbc02180e1015601dc09e81dc81c3294c02183431291034e4318a9d0a1a04940be834e80ef05ac242402d819e295413a8053144e1c54487814301261434092821f090a0944030802d11e22354285856910c609cc2e5884b0092041c099402d8b7a377c6c8827514aa289c1288c7b18ce014c5fc8c59063228fc67982bb090a01dc5f18add1992116c6c38d9905fe106418b8aef03ea2b8c0868aff1bd6380445c87b50fa61f5434c86970a1a00b443182190a7e1744135402d890a014c092850d028609d45138715121e0a5c04985cb005a034a067c485000e014c52a80930d2e1a640a1827501c20cdc1688bfd047e023435e8287026204945138715121e006c1688337011a1af41438bfd047e0df410f8a7503c6087c1688337011a1af41ca839b144e1c54487837d0a1a049406782510111078e0c68a1d082210341568801100618a43d981ff0c720a42098c95112b62002070c48504ea014c5138715121e050c34c80930a1a04945ca829702fa172c016816d01a6041c08588f1067e142c14082730092094a016c491093a087c1be82d1005a00e412680e114ea04b411a841104e6325409d81e3063904b62868327011e3652070c21f066225ac29e813b03c604b40988c090d062bca069c053024a14340a18275144e1c544878297043e024c1be82d1000e079414382f501a6038217aca1d05261d1c3d988050f922a220f2c27500a6024c092850d0286289c38a890f052e0df416881e5043e0df4619889f0b96013c007829283cb29d461d8235082210344318629151d038653a80e082fb0b44286886302fa142c3a883b3011e359c49740e182da2a3c5db84f30625034e619889f0cad033e18a831117d614fa03bc04304ea014c5138715121e050c049837d05a214340928297093a1244067850b11e2295404982d104ea0df40a1804300a604942868a270e2a243c14b849d0922033c11a8007066624c43948a7516821a6434b8077143a1e9c0a186990d2e0df41688a2701a6038469585e501e6306a03bc7490a7e1cec0f28076819f151c4318a3d02da2edc0674297869e2f2a0cfcb17033d09d6513800700a6295404986970d32294c3d3850d024a22cc0078553122222143db87c50dfa287414b892881c312142a383af07b60f7c29f884b1521034e2428547043e0df41f783e91096279c38d4093944e2954514884905b2229c6e5839100a621cc5f98e09147e319c2de850d024a36440038e911bbe12145fc809314aa0e4417a409394a6034c520804317de32c44348cf304ea31ec58a810b19fe33240308c5911fe19442d68a791b0e2f9c57181bd0faa17446f58d3f0fce3aec4da83af0196024c26f40d3890a087c45987a717e6289c6438391114e294c0218bef10d2123408580d3125223c41d884df01c1025e529804317de37142558bf7091a025c43184df0319034e3e280d285eb289c17142478f4e221a0f2c1ef11361aec0ff86b70e5a091c1d484d9094e19d20cac863032a2e9c4e38bbb03c90a5e5628de0812708ec311800100aa2b0a029c76700a6296c513825114a9014e5298a5b144e0a5c049845911c21e740288a5500ce1c042ef87250d2e1a6438b855319f62224454805285df0ebc21442db85b21c8214bc093093e294c52d8a2705de0b440ec838105b6295439482f514820a5c52d8093047a0bbc1688399000e0bf214bc8f1052e2934174889b050228f4129843110450bf652a8729144e1c0434b869916ca154c04889890645018e16d8a5303b20e6411e849f001a0ebc165850317d210a4600825314fe2aec21680631652149c28c42f594aa0bbc11b8a5a85df296c13a8a54852f289c4768d608127289c04988e1132e0a5c3d38af885db1dc4374429794b6289c14b825114a90a5e14b8a5b012628844708a271352155c34b8552852f296c0498a27059a0b5452989f511c2355c5df83af03a60a5c2b482ed070223e42628a5500762c4c1748b1685db289c17e89a8852f074c5138d57139a186452f8911043e010c1c687b3160223e41968085178d069e2c28e5b1b223a4414b409394b6024c52a87291a8d01de1688715077a121403b8a41034e12d41c342af8e2a0ef40658076852f1ed457181bd0b6a3482135c47308f209ac5a683ea84d716145138e911d7631f437d409394b62954617809281c3289c242829701c20b64514409394b629543948007144e024c476878f0cfe) (ReplayFast.packedGroup 6 0xe0416886d5032e064c25a84630461012655886d505520622010c01b168e014c00c801b14aa229c52981d90042289c015839911c2273c567899700ea1e5437981cf11ca17843b280490cfd01d652f8043070607641cc8d57124e347415a829f0536084c5ee82b3184204f42a34021803229544538271004101262be8281045a0612010c019003629544538a270f6609642f480bf14bd006e00c805306f5006600c8b47144e006c07d802080570b9c1758d8a80431e9c015801b0e2a00644cb88e1000e289c5f888e5009229540e6802112aa25fc2cb8355136e1ddc40387c11599008600c8a270bd229541c882d1003607340108d5700561c54470800714be087c5cd807500ee13cc4e489c50a661a7434f808518660a9c27f8a7705da17e203bc019144e238402485e1132e23946d4407594be087c5138d57132e2e94425807504be0994083880704a61ddc14085ae80eb293c52f4049944e00642f0899711ca2fc42f480211aae00ac00d871511c2014c00385090afa13a452a81cd072201d44e689c5135e01dc02485a50f7901de4cb8a5f043e2e6c34e807714be087c01f8ba50e8e2b94167808f003901de604853c80eb00645138a550036265c4728bf111c200ac38a800700ea006451385e914aa0e440e6801b084a13a45f880211aae00ac38a899711c2087c5cd8af30d3a0abc042889f16960dfc35d81ff0d6e13dc01f81610bf2240c301853d121a0fdc06a84d1187d01d652f80750ee21ddc56485a5104901d640387c10f8e185c6508706809f32ac13b40218f4e00644708a27139e17ac4f089ed05b6014c567801b176e2b2c2d982cd1aae00ac38a899717e223942f0876515d213a42128a550092297c1be821f10961ae41e3871b00421c544cb89030d21008601083f9011a01d426881d4809325544bf87a8804315f452f884b0092218c139816d0c1e046438e83c70042330c0eb80950426231a024ca5f04362b1c087810901f212ec6a2832680571e9c51380190bc2265c472801b00a6001c0158077144e23844cb804907fa2952015ca27003600645658bf1090e265c47288e1139e17ac4f085b3059a1c542a3804f14aa0a1445b86bb03fe1a440f386f512060ea42c586f68037294c00c8a2700f60cb400c8a27000e014c470899714a6006c03b80490bc223944aa8bf112fe00ac52a407b8f661e5448840499aae151c16883811482297c0c18911009212d412f82650a6a201c143823f15f63084083884a80ef289c4d4839114a9012652f838d01e5007629a8807050e345200dc019144e006c0a189a88037294c00d8053144e006447089cf159e355c03b801d011a01243d987950f56347452f8213058a2fbc34b820305ce01ea024c05300ee023400c8a27003623844e785eb13c227b45678997000e2fc447285e10eca0b9c52a88b7009201ee2be801d139e289c1668d5714a6297c1af800f0706010c68e822504260b144d281ef1342243c0e88177151e16a43a640778032289c6ab8a530a8e006c4e7804f0f661e543d28d1d14be086c0218a3d10c62fbc54785a90cfd013e00c88e1144e273c2f589e113da014c6ab8997000e2fc447285e10eca0b9c52a88b7005a01264aa897f0aba29bc4558534805b297c1af800f0706010c49386cd02dd006e4538a548033289c00c8693068900660168a5f0f2a289c52a80190ade0b4402984250e2a0ef40df8125000e0124142808d066e2ff435e823f050e0e6c1568b991002090c404818d13322044296855d0d1e0b1c00d81fe8093014c513801914aa109438a83bd000e00b452f83e70a1a049414b8a1d0092295400c8007005a297c1f3869707f9012637988ef07f9006e6f88a74803300b452f8a5514a6024c168838100322c6c5204019944e014c0168a5f00321e54638801b14a62fbc049838100ee04fc09e8049143a119c22b856904e600ec245800f172d0126513802d14be1e54529801917de014c00d8077027a04fc04983810a1a049402488f1145a109c2e4848a8093289c0168a5f0f2a294c00c8c7117de014c00d807719e604f409f88630b0a396c0498381147e319c3638d7b0b7a04947378d911d22377c3798c7b162a29e432f8cff0faa309c15f8c9d091632c42d6803b029e36141398d43049a1d144d2807b1b3229340dc88c71a322cec6648aff0cee37ac62285410af6372c0d1401b8a1a04941a7850b143a23c4379401994a6024c168802d14be014c00386970d32050c00c808d066e2ff435e823f050e0e6c1ca82ad0262020c19b801d003600541c082d10a1a04945138a4115d214fc485893705961b0438d89b9032a0f8a00cc053024a14340168a5f0286024c3ca8a55000e289c00c8053024a14340168a5f14a6050c06780930d321a5c1688a270d0a012450e817b009e2a545b088f1067e142c487889b050235e451e8949049a04ec5a28a07036a24b4129404f94a61a2c2a3804f06661d24285821d11e20f6429f8a8a809f294c51e81ef121d01260f981f10d0a050c34c869714a60e04168850d024a289c1a788630bb60124241847f0fbe013c2aa83af07aa0f4c54588f10a7d01265298a270a8e28f444d4019852e287400c8b6111e2034c0a18a5f024a143414b8a1d0f2a00645b088f10a16218c2e5848309221274529838105a2253402481eb05f6013c096823f1166)) (q (ReplayFast.packedGroup 6 0x87c53182e7075e153c0d58132805b01ec011803f132e020452a821f000e298c274871505ce12142be8509001e1e9c68e8763102e328c11f8777011a0ef400e802d01c101ee0038a6301020b9c01f8997090a008c2be8a53001e28bc10f807b12221d8c40b8a55194608fc3bb808d116614d2046c9970b061604479820905022df43228252805b1e9c0d7800f05ce0244047808d06c200b40a18c9d163a000400c87d7088900b645987a70086003c1c184850a8e00b413f86990b02105c0748168805b1e9c0d78c63005903a63e58534812b22cc4cb8557123e107a040c03f090a319c20c8a3f19e6001c5318d911d7a3a446ef8e09145e1e9c0d780810e2a0b5404a8dcb0b7a13a410f8703028631ec0708be3063222e432f831718261db43648a5517f219842d68c1d15ba15bc5cd87b500ee332422d8d7d0be216d46f5810d0faa38042e88b8516f611e42d88b69075e100c23888ff19e1038610f84850086074c1c68b5e812b1e9c05f4081945e382401f848518ce106451f8cf3004636440038ebd14c63a446ef8a5316561394658831719ae32ec67f85bd05aa13a410f838d012a33240708dcb148229545fc8c7b0cbe19442ea8d87021a2b8c3da80770fa617446f587d516f634fc5c284790b6203945b48e6308e20ebc2018e5b0ef223fc30c808081c3229c52a409594a60e340038a6309d20b540218485012a229c52a4095928a23e40708a54807f12140038a63004614241d78a55007e2e5404a8715152e0df410f858f1956231c5b98039118a009c1498795102e22cc49440d5945e1e9c5b18835106219fc6f140c594aa28bc3d38b63106a20c433f8de2812b00fc5ca800714c60b9c0118509075e04944dc8219090a15f452983830596003c4d284e9043e163c3dc84030356231c5948c9d006635646db403f98ce10645fc82f1062e29540038a63075e008c2848219090a28fc6798d911d7a3a446ef8e09114e28bc3d38dcb190e0b542de84e9043e31ec45c87fd0886100c1c28b550f6a16242f88cb104e623fc03b85b5113e00fc6f587d501c2380466487e70ba2043468c8651018a366203ac3eb0d2e02fa011c0230e261182011c0070046025463385bd147e3af406a8cb11bbe297c3638d9119e6331c52d86e70832002c3c68d7b0ae21f442728317127233fc6138d750faa186472d8dcb178637ac70084411d2232ec4898d851b3234642e8847316a2039473184530ef201d42bd40e594a228c420a40d58046025452f8a5b14aa1e5451781af01a5025652d8095183a295204ac007012a0354529804306fa298c1738a5b090a13a40e988f914aa03863948b131105035652a8a2f0046294c03d809514b606bc3948a531626034c0f78911102a32045ef40d398c61a6438040cf84be006204ac0950e261182062cd850ade35f204acc67083228fc0118e091b22001c75e8e911bbe33cc63d8319068216f418b893919fe03146798c670832296c18c8317127233fc2de83410dce331c0038ebd1d22033c52d8095183a295204aca5b00460254529838d132e34dc0a188cd15ee001c53182d50f4e106c0f780ca819f396c63d8cf3147e319c5178e091b22377c32f8cb10b5a19dc3da8ae3188a361c0868d990fa62bfc3ea8deb0fba38045c28b5114a2398c5bd85d1114e2952062ca5f1af618643638723184e396c6ba87d50fba106418b893919fe36446bd8c2714be1b1c5178e091bbe197c60989131b0a366468c8ab71bd638045c28b5114a2398c5bd85d1114e295205fc3eb19361a6418040958f4e265c2428a2f119a241c309876b133e17cc39982470b5221e452988b100861b5c18d402394b6008c6178a5481271c4c23040238046296c60e8a54804728bc011407598f61b2a011ca5b00461c0452a40239d22001c52d8cc70dce319c0118a5f0b7a377c20c84e5062e24e451f8c7b0cbe304c66889171b2235ec613800b0f1a112437086c71aea1f5403a8dcb178637ac75e8cf3182a36146cc8d191ba6379c26687790af63114658867680eb008c52f86990d2e02bc52a402380ea294c1c08143000e298c2818093000e298c52d8143004629543948a531136032a049cb6f075e0b2c10f8485172a13a42938c43180e037c4d2859b026630d457280330a95008e34c869714a6010c03a83810286001c53182e70a06296c52a8729015e2c4c459802303de18bc2a1809101c625243a8886280eb3a440038a3f00e901de6c88ae3037901d675e8c6708320c6418b8939198e296c373800b0f1a31ec32f8c1319a2245c2248a2f1c1201d44538a5480eb33cc6338dcb0cbe16f46c88ddf182a1ed457181bd0b6a37ac3ea8e010fce17440868c45196219da029c08d066e2aba024c48308fe0fcc1f88b3680430764172857d118e119200dc48109c209ca00cc043090a084c670400780a6143400d8a551302006451380070e2a0ef402984250daa049440f400794a6006c4708019144e024c513801b1352289c02980190036238452a898114a6008403a838105a2001c0a1804900a61a14529801b14aa26041c0802105a2006451381431136355c52085471af208c2024c7ed009212d423180770461024e42e845880ef03146bc40498fda26041688399144e181402583e1007601242518493053e0aa404884e1187603a407282fb0c6e07b464885dc80eb) (ReplayFast.packedGroup 6 0xe40df83e712be19fc2a98355040a33ea016c0070936294c38a8141005a298c2ce86850b26298c58f87150b3a1a1451582e3007200344708699129e36a42a984f3139a288439b8a5b0a1e09b43f686050a7a21ec4ac85ed071e2ddc52f85170062017c28d402d800e294c01c802d07d61a6408b81410cca0cac4ac8a5e805b00b4529871516262952016c2d5000e296c51781410936294c38a8c4704da169c46385250a3e243c026819d00b2280a006c96507d5001e0038a2f1881002e51789f8800f018c016800b000e298c00682d50a12014c1bd845909d2074c5178863006e233457a89f9094a050c30384bf04e607c40f980490a8d00de031807b001600b40038a63001a1164517879d05aa13a40e9837b0a12014c01b8143102a2c743428487010215f408c810b1ab6168a040c27300960d5a01bc2d50a12014c01b407b801600b452a800714c6003451782d509d2074c28480530e520ba444d8a3d0a8e1fb423f848303e207cc0e58ad280c7002c5298715000e00b45178a6305aa1424029806302861c0a031c49f075e0dc41f0824c806f127c1f08036801b001c53182d514aa001c531802d0a12002c040800d14aa018c453400d8e5e003411e83c9114e0e640ec8c208037297c24282b50a8e010c00d8481147a03244934063945e00b40038a630a12002c1cc808103b215f4031807b0126023421b868502e602540258356812b00b4005800714c60ebc126837081270a041168360811b1a6433f85d700021514091407b94c614241cc81d90afa05cc165800f073a297c00c804307061214463807b056a1c2c34284ac8103295406a8a5280f7003c52f8485051a298c2be839d073214244178173011e06ac4318aaf132635340b580b7025e14841ae8ad5124d018e0038a6305aa002c016837b14aa229c52a8c1d00c633d4517879f0cfe000458981ef05d2002c03a406394aa33d451780510bae1e7c33f80010d2e0c0460e8a5305d2001c531802d0a12002c6938a1f1b9e076411f878118420c8c08f81cb0c9d00b65178a5514b6020452d8a550e5228bc44e800b000e298c0168503075e28ec10c849f05de08f416a84e9183a2c4c529806303de35e451e807b1a1d0206040825114a5020622c800a80f714f41438b06805b28bc01640518d321e3a01bc4e9093e08f428183af006e0d32016ca5514b6307452987290016001c531879f102a226c03d8a5514b63074394881514a6226c3cf8b130e2e22dc005800714c600b416a805105862902028c2d509d2074c6bc8051147901ee52f80cb19ea19fc00088a700eb294c52f8043090a0b1412c83830d99014624f823d0a060ebc01bc24d18f100b63ce86990d2e296c3948cf5060218fc2eb873f143e373c45a805113aa29bc36b823f1b4627a404886d3064a246c437401f8f4e01d2005c0930015000e63d8d910ca2339400f8d9119ca00dc0c8800280472f94529810d1a32060422d400b945e002c2de802d14be1b1c6bd8c67083233cc6c88ddf011a025452a8c1d063222e418b8aef0fa233fc6138d750faa35ec6c88c6708320c6418b8aef19fe309c63d8cc914be186472d89970b7a1e5451f80071d7a3a446ef8cb117f2316415d86771b0a16446cc8aff1bd6380422080231b9617442398b5101ca398c2298779116615ec323807b1889008e52f808100450256046800b0e2a001c53184e905aa00b452f87950046142452a83af152e153c3cb87030c660ef434b8027001e22cc44a835d06ce0ddc05780950046001c53183af14aa0e0438a82d50a9e1c0c34b83bd121e1e5c54b81250a120864274800f11661cd4062836706ee2e5c50788f9118e0a5c0c78033081620641584095972e24a445189a70aee231c407827d00660a9c598408d801600b452f87950ade2952005ca2f005a297c0058c670832139418b85bd0f2a1b1c6bd8a3f19e6008c6c880071bbe06bc52a8c7b0cbe304c3648cff184e32c42d68d851b32346457f8deb1c0216f46ef8d9114be1b1c53c87d50c32396c2208c7b14c60b5475e8e910a9e1d245fc803f0af633f42398b5101ca398c22987791b960254057408191661e540d78997015e33e40ac827f0d3216041da809c807f2f945298a3f18ce19343288a09007e3322005cd91005a297c3638cf31af6319c20c800b17ca139418b878b0ae21f44529800714c613a416a85bd004615f451f85091d7a3a446ef8125075e2a5c2a78443137228bc1c281ab196233fc6c28c271b3235d468c87d515fe37ac3fd8a5501020e0416587b901a6294c74880071d7a298c27480230a1228bc0168a5f0d8e36446bd82d50a9e0e146c28d991a3216f46ef8cf318ce106400584e5062e1e2c2b887d1088633fc6138d750faa2bfc6f587fb035629540408381152e04943ca80e1145e00b452f808d14a903860078cf906ee2e5c41a8831118e327433f827f006a00cc0d288c10ac6268c21740d39b96374c6f384cd001e0ddc3bc8b9718f615ec64e813517f228cc326408d81a61a5c3cf40819bbe3824453843880f7337466f81750de2331201fc1b9027500e634b83ea805b28bc040800714c6008c2be802d0f661e54063808c805b00b403d803f132e020452a821f06fa1c5424280e104fe099401c88c50526205c651877704120d5431980270c4e14d2070c0230102001c531857d011b)))) (q (q (ReplayFast.packedGroup 6 0xd5c15582a1054a2f0450a828a8007364458c899714be28fc6e58ebd17f229543c28c7b1906341418b8aef14b633247488d7d18a233cc67f87230b6a1f84633865f0576361403b8d990046374c6f68d3f0fb61f9c2898cb1000502963d380a50d2e001c34c88a5145e29544578878814b1e7c52a406f844a1d6200ec007013e295400388af092e297c0a0804308f61e9c51782d513f6377443c87fd003a001c52a8a5f00de0f043d38141145e27ec3fe8043092e0494282809b0139007652d83030f42007400f83a30b02182c535816b01c622940d688630dd61cf414185250a3e0d1c07f8310813b10dc34287291b5636ec041806d05c6034204ac72d144610da00ec00714aa22bc181801d0f7e0022037c0070db6298c04a8a5f04b6126c52a814100862344517809b086e1a143948a5b08da013452d8a5f071a095c43588c700dd026e4578a2f0d2e259434c88a510f1025600387a7145e295455e8095000e29540a08a2f0f4e19f434b8363118229a204ac3ff1149024e517816500722292048c79512aa24f2047c167145e04ac259408d94be25ec44a8165107a210433f85f302ae158a040ca5b0a0a04944638ca50f9a01bc436805b10bd005e52d850514be005c24283af009e213a03fca5b03522f44090407b94be0df44ca40678f12298a025c49f00960f841ab86850e15018e026835680b31a644ab8c6a808f1dfc4cb88cd007230c42ab8485057a22945548a85008e1d5c464844480af059c01c84b280a7285c404823f166500de53182dd08a100ae51787150d320f9c013843c80271ca417c4007800e004c3cd400d80da1fba003c013144e00ac02980070026003452a803700a6001c0a0801300fe0404015800d14be0e340218477075a0494286849706b224442478bb30f6637745208b5b14ce218c0cf40379166125c1d68a4d0a1a05040928b1b00be2bf40af8a4103de243c533402b8056004c3b3402b8026289c00384770282014c04081250a1a125c009800d005600dc0218a13071a295402b809b17de21cc3808ba900e6320401285f6806f00ac00380530102004c0068a5f14aa016401b806280b30504215838105a20572015c00708ee014c2868013001a016452f804314aa01ec448838304c600ac4708d5103ee346c41c867f00ce1c0a040c3ad0a1a08d42188bae80b3004c02c8a5480cf001c29185290282019a03dca2b0f4e3772033c1ef0e2a0662031ca2b116e019c02b81c50f3a2384381853912e61c5c537403794560b5402f803700ae2fba02fc7fd0702158202cca2b0839014e009879b0026289c0298a550026296c39483910d19014e003800d0026014c52a8a5b00b1014e52d801314aa0944029823680b31ca4346805680a7004c52d8a550e52001c006805300ae1a32029c013059a296a009c0130e261182024c5370df9007639488588027298c00383c1003a11ec0248013186e098413382d50a29004e531801d000e14940298049001a147c1c68a1305aa050468084fb0af213a4009821f081e077c25b803280a7001c531801d092e21f44538a548093298c00e8a2f14b62954003849710fa0504006801f114e032a00ec01d152d00c62c18548803b00c453180070a5628c452f800d0092297c0038a63003a2952024ca5505aa13a40e981410ac21ff401b88f903de243c0524037828235e420740318062296c0038a31001a295402b87008063297c0038a63003a2952016ca190251007e394889a803b28c429587931bb9004e4638768801b001c00e849714a61c540a0801f14be11ec0068a2b0b3a1a140778a5504a2296c286812500fe004c02086a5011e051c13983c5171634e45c984b71a7900365178a6314a6007400f8a5f05aa001c1e0849708fa140c0a087150e0e1a1452a825114b62cd40928147035206ac53381d10d0e12e401c800d017e26c200fca2f14a600b45298793003e001a016c2e300721a641fe8a54803f298c54b852b0ade295200ec01d14c61d9c00e8a63163e294c51582e3003e02142d2803114a6007453187150b3a009c1f3802c806300c412788470cfd00c651582e30d32001c51580310a5e00dc52f8af3007204da01bc039001a04dc3578798805b00745318a5314aa00e41fe401f803a298c5298a2b05c61a6400e8a6314a61c54515801f049e0c142a9401f94a60074531801f005a2c7c52f821f14561c542ce868505c6001c0a0803114aa01241c784ed12d600dc1c8404994a6185427b835916fd00c616c82d705a62f6462e838f006100de52f821f08ee298c1ac835310e2058429e8df918ba0f441fb8b0d0062017461f402d803a298c0168a530e2a16740138895195a153462d820514aa1e4c44a8a6314561c5445983fd039a190429a88eb10261f1c3a0401f803a298c5158a530e2a177c52a401d945e007c01b8a5f043e13a416a800708f600b45298715001a265c024859d02960b8c3c8867f0502212406c85a50a36024419b820d14b614242be801d096e117c35981e90b71012600f82d5006e297c003814114a61c540248a5304a22952024ca5b0b4e11ac22e890f078e0f745cd8a54803f00dc52f8a53000e0edc23d8141089a11bc00f4037945e00b43c9800714a6295445987910a6a204440980490296073401b404994a61e4c003856f0a56094452d8cd8806f294c17187150b3a) (q (ReplayFast.packedGroup 6 0x1c3d3802f011a297c52a809f006a2364092850505ba01bc14081591082237463585b7010a14b4153857d09d20bcc56f803701fa094c4d28c9d00e20dcc2af406f91e2236446b81250a0a0e042fd82950cfe111413f8bef00fe011402a848a80b3014c0688581105614841bb85fb1946237411f80850bca039c1c94035800e00c404f8003145e22b41c0805105d21e3c2fd89510502237404283030b060344331837306ee0554479824904a60bca016c031005e297c4bd80070f4e28bc0468a5500be049404f850500060b741c080c90c422a2414088dd0286021442f802d131a21b407380350b5607bc00f890f01b100b60188a2f0f4e267c0178a5f000e25ec2b2862114aa20dc02c8889133200b404f800300be032445b8a6f13a6237404288410b6e050c544808d115a0e045998b2f047e24ec03787bb0cd614b2037c6fd14e603440f9852106ee0ee2017ca55000e00bc03788d700f70fac464867e80df28bc3d38007013e000c02f802f0072295438a81250a0a0b741c080fb07d6232448786990eb20ebc48085f1151236aa017c00300be00bc46a88f100de0ddc01b406f80be03a4017c007013e000c017898d01c6017c0928505145e0e040378083014101be0038031013e00bc1e5800300be003c4c6804314aa1e9c517838100de1a1448788c1102a226c46586970d32122441d88dd0b0609a407980a480df001c018809f005e000c02f800f01c6010c52a81250a0a1e9c51782dd070201bc13f813f11e6160c03d8a1d173a2a2441b8a830ab21a5c2438269114a2aa42db85b880f706344318b9310be01ec04288dd019101be1e583c9008628bc3d382dd070221b4075848b01020a045f78a890d2e1a6403789d8814b1dd4069402f80060e04003809f05ba00bc2f840a1986a0684487806c805f010c52a805f00621e9c00388ad145e000c1c0809f005e0dd41bb80d100a603cc05580eb01d900be0188a2f0d42010c02f8125000e027c28280030f4e0e040528685121e205444d85f502262cbc5ad80a110c600bc13940a5800e00c404f800300be28bc52a86a10702049407a8043145e0294064868511ba170c44d808501b903d63d380430a0a03d424e8b9d0286044c0f680e081eb36ac62b8621090e025a079c8ad145e1a1446085ef0c5e1a5c34c85b90b860324147875881db22b43d38053145e1a8402181250a0a02946d58a1d15120b04400848710c608fc554868b023a1832075c0430702315c09e862117de1952017c02f0315038e0188a2f0d42010c52a805f024a001c04f85050f4e22b40018381003e0ba418187a10b06034407183a506ee044c4a584688127001c0158092814b1e9c517897b106e03242b2882b02c61e9c4568a2f00a61f2c3e288851082229433f87b080bf296c52a8c1d145e295452d82e9003e001c2e387290f4e22b40018381013e2c4c3cf80510e4a1c5c34b8c6b06061e842c1819b045e0dcc1bb8a7b00be000c1c0800714b629543d08031145e007c17488ad0606066c1bb87f3013e14842c18b13185e1e9c02185f5074a122407680eb017e23742488a9b073e13d4089405f94be25ec052828105c221b42d586ab01ae02fc02286d103b6287432489ff13d607e402f855d146903263d38a2f12f615940648620817f296c2e3872911762144666863d0746252c3f98273000a26f405f40e9800623c4003809f05ba0e042be88fb11ee13a418684850af2162410f8085080635743ae85f50d6d03961e48238814f0494282854f075e07040dc81c90d822d6c6d5818d01be05c41a480a681c3297c16e8911090a15e432e825f15ca327443b40d980da2f2a018c0030062001c295809e806300c400383c1013d00c6003809f0062000c2828d1b1316209a06ac6850101034e45d880881a31efc0d640318006001c018852b013d031653189f7171d02fe0ed84b1024e2d6a02fca5b03fa1cac49a4031945e296c0038a5500be000c1e0889114be1e544bd800305ba001c52a88bb14b61ca44288653199a06b431d86090e2a00c43ad405f81ea1604428403194b613ac0fd40098f220022001c003000e28bc05f8a5516ae33b4531883d108200c402f897b0f3a19fc14a896913f2158c50e88f104fe1b041198239024a141402588c701861a1421b40c394aa22bc415830317a231b40eb405f800e017c0018a55145e33b4420883d1845017e00380bf000629545ab8a630062049424a4031800e000c5178a5519da210441e8b5714c622bc05f8793006225ec33f89690ac623c42c080c500a500c60018007145e2954676883d108202fc611800714aa0094342809b086d009652a8b5714c60f042828497024a05046c6805f161222bc01885491b560c0c041806d0186009407340c98d320292062c79d12f625a42b188d90f621f0c43f40c38f2622b424b812502820e8438f89fb14c60b643fe850507822eac0408dab0186020c0388310817f28bc001800714b62954057cced108202bc67640b781361c02057c83d0cfe1c02052c8a5137e09a2026c18b0312049c34286c28007000c34c80070d2e22945178a2914a9000e3d380028047296c2828357009a0074030806507ea1d2a00ec86d0472094a001ca2f00061c543814003803a28bc05280071c1229544578aa513f60bdc3fe8a5f00862c6452d8007013e265c21b80030d0a) (ReplayFast.packedGroup 6 0x13e0278a5e809b176c026408b8782022a00cc01914b901460288a5c814b11dc2a840a382b6107a04cc9cd0131025604a8a5c814300e452e409f8bb2298a04bc71114b902361c082d1038502061c08c57027a2fbc245407f800e27bc4f188bb116e1c0c26d87170d7e15745ac407b8fe6173a03cc8f1125e246416f8de880df1e5445d89970efe18b42c08573101901a6003816707fe265c00c806901720822034ca5f0706003c242804305120894005800702ce13f433f8de317de0cba02fc3810ae901660548b71134a32740f787131901002652f821f09d22444242800880af190c5a440139176196c52d8a01002501565f78007117604942828003075e13a420086c10846085450e84db047e26cc14085c30562327437680b0808f0e4c2ba403580060b74003803102860ebc274802f12a20972018c381148100be45d87950c8e0d3434d82a7090e2d843b785b7137500463238010804708544634009822a2b92001c009000e000c3d7807b14a9000e51780090062008c46680070006297c4bd89690d322954517879d0aca17f2001c031004600d452a80310012001c001802f04b20e0401187a3008d00d64cb8d10805f28bc01180090e2a001c1b180270e0d006638986930e0500263d38031004628bc003800908aa00644728b190d32052452a4019932e008a005ca5f0afa00644d24009800e00c404f8003005e008c1c08a55006a07640058a5f0086096402a83770012265c3bf8c29090a2fea02ac03500060e040188023005e001c04f8a5503b2002c52f804304b221ac4668a2f19260b7402c84870236312c14584ab042207bc0f581ed003e231c27c805510c609cc02b8b190286243c3f640598062008c4668a2f169d015e08c81d9118e0ae415b8259143a251c21b8685078e061c0eb813d053a078430e83788017001c04f800b040219fc46e82810afa0bcc129404b8152076416e83810afa13a45be89a51436083c10a80bd177a0c2c43181c6806b008c018800714aa000c04f88cd0c32265c6cb896d001225f4290852701c100be0118a5b13a2000c0038a550e52171c377802f10ea2e4454f86ab16e100be52d800714aa008c01889d1119a00bc01a8a3114b601442e387290dde1ce44578b1318d62dac38b86ab0d521c1436b843f044e1dec1a54035800e027c0048a5b115e0c0a017c8cd12ea263c4b6402d945e015a011c023005a26740034023800e008c52f802d12c22952011c02f093e00b4003809f006a14140928a5502ce20a4011867f16ce29c43be83ae804700bc01a80310006001c04f804304b22954517804b005a25840ec80e5118e04942828383093e10dc342835700b2000c003809f005e010c01a8a55145e10dc3948685005a059c092838317220a0c5f7802280b32c6402c88f10466030c3604059893e2c644b484870d9a0a2c06182990841015603c89a101ce01a44c9403594b6295439480070b8e00bc457802d02ce00c43fb862e805f001c0168031013e1264517802f14aa059c33f803500b21e9c02a405994be25ec3ca89690942158c4788bab04fe10dc342805e80ab0154018802d000e126452a81670cfe28bc5ce809f005e01640218003070600d4092850506e610dc342806f0792131c2278bd115e22fdc05184af193901be0168031000e126452a81670cfe28bc58c809f000600bc21b8685173a0e0c01a8b330d8201bc2fd827f00bd01be31089d907d9017e190823b118e1a2202ac0070062027c0168499145e00bc52a8167000600d433f8b19024a141402f898d086e1a1403f80551349017e018802d000e126452a81670cfe28bc58c89911332277402f88d5105a17ac4f187030e1e14442e9405f800e00b4018809f093228bc0178a5502ce016400180350cfe2c645ce8383024a141421b868500fe017c478844f1926025a02fc1250a0a017c09f806f1b5602240d0406f945e1c0a02fc22b00aa231a02cc67f117625ec3ca89690ac623c446c8581088a1f2c0294035800e12640b3867f0f1d00be01680070932296c52a81670cfe1e7a016c007013e000c1c082dd145e00b40ec849f005e00d452d80e50e2a03ec4878080806b307452a402f805e236446b88d511e228bc3d38a55005a127c00181d9000e027c16e8059006200bc4788a2f14aa00b424f80030702001c04f87290b8e007c1748223148a21443d080c106ee252c3f98035017d016652d850501ca012c5e08233118e1454155837706ae1a14460881511361a6433f8a4518d62374139807901ad00d61198272805f00c451787a714aa001c457802d093e000c0ec809f05ba0e040178a5b01ca0164001802d03b2001c018809f070229540178a5b01ca231c517804b0a0a127c16e804304b203ac0408685121e226c01a405994be25ec06489690fe2170c0a180d50c5d00d6465848b10da3734081827301061d0a017c031145e1a84001800710a2007c17487f10182121c4bd83730fc900b6018802d11b2235c47880070f4e28bc017808d14be295404f805f0a0a22b400182dd070200d434281f103e6243c460889b0d32254433f88a511ba170c2db80850c5e18d464f80d1054e14841bb83bb0fe60e24139841301ee179201ac02f000e00c404f800300be1e9c517808d005a23c452f8a55024a14144568381006a0164001805f005a23c401888d5145e))) (q (q (ReplayFast.packedGroup 6 0x50c09f813d077a020401a809510e612a438b8215122a278c4b7802f06ea24444618889047e156c4c88ca2805f2fbc01d83bb006200ba01ac0091456295445b8025032e00ec003883f0022005c09287a70ba628a44578b05028604fc09e8081012a2fbc43984a9000208541858085126600bc1ba89111186222426d823f0122061c4778583088a1f0c0694033819229540048a2b004a065c003883f0022005c0928a290f4e22bc5828d7903de07ac0f68bef121e2c8c0208c690b062874248849d0ab219fc2e186ed01ce0dbc17d858c8063170c376402f81b62d0c5d184db18c900960038a55001228ac41f8011002e1e9c2e98a29115e2c1406488b7004a0ddc1ba836f041624444498889005e13bc48c89150a1a23b447789ef13c6156c2ae89771322328c59f8587047e215c3768c570d7e17942c6849d049a0f0c34a402f94aa00245158007107e28a4012836f115e2c14520800314aa00245158007107e28a401283751222004400b8035005d00966e580c918ce139420c8007000629540048011145620fc00b812500660cd46798cff147e31ec32f82bb00ee2a6405e85b517f2332451487a71d2222bc58285851cde396c01884f1155a13bc48c850d196226e40128651084e17946c38a1d093a08fc5f38ca3014606cc6e98925067e03344c280850b8616dc3ec844101ce1f8c49f80b90c6a0c7c34280b100da18c47448c4919521e0c2bd800f090a010c2dc82928063001c52a8009145620fc51482d1000e29540048a2b107e004400b8a29115e2c14001803102862fbc01a8083010e1fba018c0230d3600fc2428030805f001c017803f824a0d34126813b01de06ec2134035827e1a6c1268a9502a60fec0404033945620fc5708b8d0bbe014435a89248063297c017ca1d005d005e52d89f70e52171c5708b8d0da21ac4356870d0d322492008c007001220fc5158a550f4e174c51488af160a032400184e905ba00440cb802914b604942be88b7002e0dd44d289111186000410a8893111208fc200830b151610d42068085126619fc04a8873030e160c0298243009201fc2ae868f10ce14ea00bca5b0a0a04940cb803b05ba0b2c2748017028604fc0408bef042a011c20040179af207bc5f7890f16461a6400b818d18d2160c50e80e70ada02144928a88802329540048a2b000e20fc51482dd059613a44578b05001a14142be8011006209340128c4d177900c60048a551456001c41f8a29001a00440188697000622dc28282dd01920b2c27487a70ba622bc58286c10802179450e849d044a08fc65180e101e2204440988930d8a00bc2ad85c301820512018ca551456001c41f8a290006141409282dd0f4e22bc58280c910e6005c03880548053007c1748d78804b09341c9892a802329540048a2b000e20fc514800305ba13a40648701006200d445f869a801b0b7400184e90012001c52a8a5b13ee1ca42e386d100621b7c09d834c8013003438a800314c6001c52a88af145e0b546128a5b0a9e06ac38180930142232434c800915d90036531800714aa0324006803b0022125c0a08d79145e007c52d81250a0a027c161809b013900460648a63001a065c01d84e9000e295451787a70022029c55e813905aa20f433f84370d0a1ca452d81250a0a01846dd8d79005232740568215016602d45168855172e0afc13d817f194609e4167806a80231e9c52a82c3145e0324531800d0076001c0088a5b004a001c0648a55145e0b0c0088a5b0f4e065c53188af00060b2c16e803f143a2a6c01b854f06e606ac0198a5b0a0a13a40a184df01b2029410a8047180900ce6bc803303de231c59188c30b062eb201fca6305ba000c1658a2f09d200fc09280370a9e1b0429381ab01be017c44d80d901a100fe52a82c3145e001c52d82e9017d00960928abd190e04e416a883d0a9e19fc0d58bef0cce35e406d8b4309be2e8c10a8a1d094231943e08855194500463d0801f12950036008800314c613a423b869b145e125c0038a5505860034053809b05aa10dc2f886850e52297c0128a5a8023000c53184e9000e295451782c30f4e00440538abd02720b5441e867f14820354061869a80231e9c52a82c3145e000c53184e9000e003450e80dd001a127450e8bf90f4e29541618a2f1d220324633841909ca0c5c0018a630e9213a46c88007115e16147378dcb1cb60b2c16e80e108861b1c32380cd0022153c6798cb116aa0e1453c8c7b007e01dc3ec8d87161e374c4c284410fc602ac18f80a90c623a246248ca90f0615ec52088cf043e121455340118f4e29541618a2f000e22bc52d87290b8e007c0db801100f6143c4f5824d0bca1c946c18b1281bb2af409c82d5107a19fc05280230d35029e1bb8a968047020c04380e6801b1e9c52a82c3145e298c003800d14aa0b0c5178a63000e0b2c16e8023017e14143608037049a149c04180a70726039a006cabd02720b5441e80230cfe02fc09285050d8209346dd86670e02003205fca5b003e02fa011ca6305d204fc52d86c10046093206ccc9d02a2053426540d78896290206aca4d152101c6126808300e21632068c6850081008e53184e90a9e008c5de40c9945e2db2061c4870941030604183510b1902f66c887d11ada1c8a05ccebb0cdd02c675d859881573af433740a99d7a1662023c04714a5) (ReplayFast.packedGroup 6 0x297451782e314b100360038a588013295c52c8009000e2972004c00914b2294c52a801714b6000400588af002229645298a55002e296c52b8125000214140058a5d01421c54517800f05aa005426384b916e61c0c009800d119203ec0138699172219fc2ac85fb173628743ac8dab0112088200ac00105aa005c52d80090a9d00461d78a5d0e2a28bc00c8703119200540508699090a00440278aec8033005c52d800105aa153a007c009002e000452d850505aa1732006c715035206ac009800e8013295c52c8009000e2972004c0010032132452a800b14a61c24004883f115e289446a87a7133e221452e889911160032004c009196e0dcc24282768033296452b8019000e297200cca5314aa000400b8a5b0a0a002c3848019107e29544578a2514a623543d3899f110a2264445800d14b900661d78009196e0b544278485009d003600c88d5001a025c53740198e5a298200bca5314aa309452c4015805a2972006c9c313c62702000ca59002a29745298a5714aa298c0068a27084a167c00588af0e120b8c0508bb90cfe1214576833f0002005c1208099020e094c426805b00ba1a22006ca5314ba29540068014802f0994063401594ba295c0038a5880271a14319400f94ae018c00e400b94a6296452f800f14ba0fac51786990015004652e80a1145e17f2007ca5d000e295a006ca63144e0a8c2cf86970d32130a005c0a10361002641f8a251421000e0018a5c800b298c41f8a2511c21652001c003000e29540b388af000a20a4005800514aa000c00488a68017298c2a0800b14562c6c4788a5b1b162e3c52f850f08ea22041c68bc5047e1e9c6a4895f12a616042f14009876e001c51780088017298c51580c48013050419d881b14bd00160018a55114e000c0038a5512c2297c5178383000a121402180cf00121804125800f0afa0b2c00586cd124e01a401682b903b21b9415b8253118e01f45c38119001a0014001800714aa258452f84850706010c0048601001e1b3451780690dca033c0ec88c7001615f4129807d170e046461786a70d0a12ba006c32f0036007c0f5881509f21a1403381d703c21872004c0090006001c414893714aa258452f80cf000a059c5178011007a076424f800d0006001c0168a54801b003462b869900ea35240f7801f0a0a231c48786a28023002400281250006001c52a896114be033c02184850706059c4578a2f10521e9c65a85d3111e003434b8c570d3219fc2a38d490eea15f4165800f134a22dc68e89270df208940f7889b0eb2243c396813114e6160c164882116ba063c163849d174d003600480050006001c52a896114be033c0218485145e2fbc4348107134a0cba004ca2f00310016001800714aa258452f8383115e28bc4148a5b185e1ca42e382e9011e226c2428043019e31d402c8dad00e618bc1b9836b15ca001410d85830afe01940888937137a134c36740038012001c30083af00120324003800d08b2005c0a08a2f0f3a180413782d5000627ec00a87fd081d000e00b80c902820034001842b002613a416a801115a209ca00bc00714aa22bc0068459001228bc30084e905aa005c0128021002e295400380c9001a1164004860105aa004c1c0804b004600ac51780390bf9009619b8b068043004c00380090c02005c52a88af145e003422c82d509d2008409f857d09d20e045de8215118e269403e8c9c80430cdc58340178006032400380090c0213a452a8a2f001a11643ce82d50022005c6768841107a19fc58e848700422954003800d08b228bc00b800919da210441e867f027e01ba010c5471b7628f200bc0070012180400680210027003452d8a55002628bc00480070c0209bc05b401394b629543948007001a171c111800914021b440fd867d115e000c22c8a2f0f3a2c8430082d50022292c00980d7108220f433f8436802700240038773019228bc00f82e900521e742e388af1402218c139804d1292042c50e8043008a36bc40e8217167e21041a54011843a015a006c009000e1dfc3d388ad132e202c5178a551336004441f89f31aae23841968a430ba618044e08229001a27244e2802517e222dc1228a6e802300240038a5507fe1e9c1b18583132e28bc53184e9001a00445318a55001a15f428284e90012001c1b18583006e135c1b981ab11e62e5c1294011945204e416a883d114a135433f88e5118211b2006c009000e1e9c4cb8a2f0192296c009801f05d2032c52f4009800e295400483af14c60eb451788f10f4e0e8400888b70019004652f8911043e099403c400d8f4e298c41f873713de1cfc048400980121cbc5178a550192002422c879d000e003441f8a93093e296c00b8029040d0036004800d0e5e296a006c00714aa171c00488af0e52339c51782e90192007c0018a630e92116424f8d1f015e29141c082dd147a029c011400994aa03240048a2b0022125c0a08477001a00ec0cb8029162e296c4878308801b001c008849714aa002441f8a2b14520034092808c801b29540048a2b000e20fc514800d002d009627482dd022e022c4f84011800e29544578009107e2c1451580c900061e9c51485d300221c5430f80fb0c22297c488821f090a010c1b5872716be2ee448e4011804a00ec0038a55001228ac41f8011002e04943d385d3145222bc58288b70066)) (q (ReplayFast.packedGroup 2 0xdf410f8001000a1a5c34c88a518ae28bc5298715121e1fb40b2800c80231a5c34c8a2f14a6277c52a400f94a6297451782e2801b002c2428a530e2a003405d8288801b0b7408240098002294c38a8363004e18ca003ca5d000e295a000c00914aa294c52b8a5d001a003c004800114ae2244005400f8136) (ReplayFast.packedGroup 1 0x2964000800314ad000652c800114aa30945294001800e2974007801114b6002c52b800904b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080080000004400004000000000000a000a000000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080080000004400004000000000000a000a000000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080080000004400004000000000000a000a000000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 85, 87, 101, 103, 154, 174, 178, 207, 219, 235] 0x800080080000004400004000000000000a000a000000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
