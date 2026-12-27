import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1d9)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122814)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xea5cd252)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdd5b324a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x12e8ac)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x124818)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x130830)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d459835) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x123816)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11a804)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1da2f45688d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6789f)) (.fork (leaf 0x16625449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de39c578a7)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b9370)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12f82e)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12589a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12d82a)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1a233c668cb)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcbd9031e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459833) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f1b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd1d9c244)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x110197) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b45288d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12a8a4)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdf5b736c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xfbdf025c)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd8daa248)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb9d6c236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e470881)) (.fork (leaf 0x1de2c45788f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1288a0)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c6989b)) (.fork (leaf 0x19a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd55a3246)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb5d64234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec578ab)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe25bd24e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc658523e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xff5f725e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b124a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xf85e925a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x129822)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcdd94242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x105603262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3746d8cb)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd0d9a244)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xeb5cf252)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x12681c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xfb5ef25c)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc588af) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe45c124e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x120810)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x101dfc260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2cc52835) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16626c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc568ab)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x106a0b) (leaf 0xfedf625e)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xf75e725a)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc8250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x121892)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x131832)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x1722d4598a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd259d338)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239452865)) (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb2d5e2ba)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394568a5)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744d895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xfc5f13e0)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd9dac248)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbbd702de)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c460881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xf55e3258)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1de39c678c7)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xcad8e240)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x150870))) (.fork (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1822844e899) (leaf 0x142854))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd5da4346)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb6d66234)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xf15db256)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2544681d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf95eb25a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762bc558a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe95cb252)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xced96242)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x105e04406)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122894)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x148860))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdd5b3364)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xfadee25c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124898)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb8569236)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc5382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c828)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2d459835) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123896)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4561234)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0xfe5f525e)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbd5732e4)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x85)) (.fork (leaf 0x1de2bc5588f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12d8aa)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be36c678cb)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x121812)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xea1941a825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844f89d) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c336)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x115197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xecdd2254)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f636c5d89b)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xdfdb824c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xfbdf03de)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x16629451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14b866))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xf4de2258)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4250)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xca58d240)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x102dfe260)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd5da4246)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb6565234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xf0dda256)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe24e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xff5f73ec)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x5b036)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xf8dea25a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xce595242)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x105e04262)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d85b)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722d41c835)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd159b244)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x10d197) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb155b2b4)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12a824)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14227c4e89b)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))) (.fork (.fork (leaf 0x107169) (leaf 0xdedb624c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef3dc)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227448821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd85a9248)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb956b236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2c45782f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x128820)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x120890)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d459893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb5563234)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12781e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11f88e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xfedf63ea)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xf7de825a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ba36c6a8d3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc838e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1318b2)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb355f2bc)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45288d) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12e25449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3945a8a5)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe05b924c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xfcdf225c)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc59873)) (.fork (leaf 0x16629c51883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12581a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbc5712e0)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238460881)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xf5de4258)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x202384688a1)) (.fork (leaf 0x13e2644b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5388)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcb58f240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2022043f841) (leaf 0x1035ff260)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd65a5348)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11b806)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe35bf24e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744a81d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdcdb2362)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12e82c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1d239c728e3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xe9dcc252)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcf597242)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x13224444809) (leaf 0x106605262)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c7bf50119c6a3912771cee31925403e7718c90a01b3b8c647500b9dc63232804cee319153ede7db8baea00f3edc5d650059f6e2eaa801cfb7175140067db8ba69f4f3e9c5d04fff9f4e2e7a7fecfa717393fee7d38b9a9ff33e9c5cc4fab9f562e127fbcfab17053fd67d58b809fe73eac5bf4ff19f562df27f7cfbf16e93fb67d68b2a9fd73eb45944fe99f5a2c9a7f3cfad16493f967dc8b089f673ecc57c4fe39f662bda7dacfb515d53ea67da8ae89dc32b6c7708fa915993f867708ac89fbf26dc2424fdd936202827edc9b100613f664aa846b0c313f5e4b686ef11793f5616482b69fa7171c51d85c49fa313044c6867a9f9f090c7bd4fcd8aa217127e5c5170a3227327e4c6d7119e22627e3c6d7119e1c1a7e2cf8508c61e1422b4fc3994a1bc46534ee3990e3e246444e6383ea398c0fe4fa59372166c51885989f3f2c045818fa188da01644df4faf8906017c4dd4fab96f23e1c5bd4fa7972a15745cb4fa397622ecc7d8c57713713ede5d18f8f17493f065b48b6713e22d127dfcfbf16ae2d927dfcfbf1f823eb45968fbb163e3edc5878fb315fe3ec47d18fa71f563ebc7d08f9f1c8639045474f9f9f3e2a727d0cfa115553ebe7d78ab49f573eac5614fa79f4e2b4a7d1cfa315c53ec67d88af09f833eb47dd8fb91f663ed45a08b4316622cac58d8b1d16262c2c57c8aeb1f823ea47d28acb159a2b1c55d8ee315713f0656d84f715ad3efe7d68fbb1f722d4c5aa8b451f7a2cf45958b1d16122c044f28b029f7b2d1459789ef16613b867708ab71f062ae2770cfa515753eb65908f8d16453eee7dc8fb716193ee67dc8fbb1f5a3ea47d28add15be2b5c5658acd158e2aec7708ab89f773ed45764fb99f662bea7dbcfb71f6a3ec45774fb79f662bf27dacae51f162b9a7d9caf31f0a2bd27d8cfa31f5a2b827d1cfa71f462b427d3cfab1f4e2b027d5cfaf1f562aca7d7cfaf1f62390471f8a8c9f633e7c54d4faf9f422aa27d6cfa31f522b3a7d1cfa71f462afa7d3cfab1f4e2ac27d5cfab1f5a38fc71e8a8a9f5b3e7c54c4fab9f422a9a7d4cfa31f4a2af27d1cfa71f462aba7d3cfa71f5238f471d8a889f533e7c54b4fa79f422a927d2cfa3155a3e947d38e391c6e2a127d3cf9f15253e967d08aa09f473e8c7d28e3b1c722a1a7d2cf9f15293e8e5518fa1936a2a7a7cfc9b115213e760048a2f00153e6e0048a2d00153e660048a2b00153e5e0048a2900153e560048a1f00153e4e0048a0b00153e4600289dd000d3e3e00289db000d3e3600289d9000d3e2e00289d7000d3e2600089d500053e1e00089d300053e1600089d100053e0e00089cf00053e064db89b313913dfe4da89b1138d3df64d989b713893dee4d889b513853de600589af00113dde00589ad00113dd600589ab00113dce00589a900113dc600589a700113dbe4d1800a9edb26840054f6b933e002a7b4c99d00153d9e4cd800a9ecb265c0054f63932a002a7b0c99300153d7e4be800a9ebb21bc0054f5b90da002a7acc86b00153d5e434800a9eab1c140034f538e06001a7a8c701000d3d3e37f80069e9b1bf40034f4b8df6001a7a4c6f9000d3d1e37b80069e8b1bd40034f438de6001a7a0c6c500053cfe36180029e7b1b040014f3b8d7e000a79cc6bd00053cde35d80029e6b1ae40014f338d6a002a798c56d000d3cbe2b580069e5b15a40034f2b8ace001a794c565000d3c9e2b180069e4b15840034f238abe001a790c53300053c7e29880029e3b14bc0014f1b8a5a000a78cc52b00053c5e29480029e2b127c0034f13893a001a788c49b000d3c3e24c80069e1b125c0034f0b892a001a784c493000d3c1e24880069e0b123c0034f03891a001a780c45500053bfe22980029dfb11440014efb889e000a77cc44b000d3bde22480069deb111c0034ef3888a001a778c443000d3bbe22080069ddb10fc0034eeb887a001a774c43b000d3b9e21c80069dcb103c0014ee3881a000a770c40b00053b7e003840900093b76003840700093b6e003840500093b66003840300093b5e003840100093b5600383ff00093b4e00183fd00013b4600183fb00013b3e00183f900013b3600183f700013b2e00183f500013b2600183f300013b1e00483f100153b1600483ef00153b0e00483ed00153b0600483eb00153afe00483e900153af61f280089d770f840044eb987ba002275bc3db00113ad61ec80089d670f5c0044eb187020022757c37f00113ab617a80089d570bcc0044ea985e20022753c2ef00113a960f080049d47077c0024ea183ba001274fc1db00093a760ec80049d3706bc0004e99835a000274bc1ab00013a560d480009d27069c0004e91834a0002747c1a100113a360cf80089d1702d40024e8981660012743c0b100093a1605780049d07025c0004e81812a000273fc093000139f604880009cf7023c0004e7980da001273bc06b000939d603480049ce7019c0024e7180ca0012737c063000939b603080049cd7011c0004e69808a0002733c0430001399602080049cc700fc0024e61807a001272fc025000139760028023000d396e0028021000d3966002801f000d395e002801d000d3956002801b000d394e0028019000d394600080170005393e00080150005393600080130005392e000801100053926000800f0005391e000800d0005) (ReplayFast.packedGroup 6 0x16728f2c5510b85478e7c491e2a3bb1d848ee51e3837206c28f0c4650c31477e8cf88950da20eac4df514585a60b248a284e6a3bb1d9c7c051db9ea63d2c44b51d9894a105c20851d78f16118422b51d589e6139a8e9c55d1f5e18a409851d1a33a473e25184a51ef947364dd847509f63c4431951cb88ce3e143c5846f219147267a38f432389471e2e091bd1df23e028e2c9bf237e29e43e051c3913229ac44d51c19e123c4c27d51bf8f7226fa8dec5bd1e4a17028ddc229043e3dfa8dcc6ab0aaa16f28dbc9bb07a246c48dac9bb22f246ce02d8f7ea36326ec053917aa35f351c6a491050ff626fa8d6c9c1127229e44a04fcf847e3f3a8d5c139137546a61b8835aa34f0e4c4e051a58d4613e274fc28b1d3e0a428d1c597137146864c289cca33f254c1d689c0a33b13f4782919b8a123e028c6c13d027e050c7bf821b231a272a8ccc0e901d63dea8cbc94f10e6250a8cace9d1efd464e1af8363139546461d88143024d463e0558130a31b0d7c10e81fca31703ac024518980e201d47bd5187862e0c547bd5185937e1b6c41687832307253c8be5181937e1efc53587c09e0b13f478284f8a2ff404c0fb517d8f7626fa8bdc13f026d45e609881351d1245de0a08f7ea2eb148c29289cca2e7234446688cb119e3e0428e851f139945c66dd88d31b7945be3fb87fd1f0145b64df8f8108ba40bc3e0516b824a27840945169909621644e650af879242ba8b3c46109c545962ef85e11399458e7438f7ea0d71e648355161937a15e43018670a2bf1c3c7be515d9376427c2ad896f208a22f28add0e1118d456670583d31c19453e4de8687229d44e61b89138a2af171451b85c2a2ab26f434f85fb0ce9454e3438670a2a31fc43f58f80a29f26f42b984a70d46426a8a6c3b704bd452e32489cca293235446c89cca28f141c23384e5137e12a487d514588ce26fa871c85d21c5450e5f38bfaa28330bc0a28c30a27f15c4829513d8a161434870513b90b6209289cc1d7041d446e2ac911aa26f28e428151358d9a1f02899c9bd0ae619e2898c30b06e20d42897c7c3137d44b648191149e333bf478c8f7ca0eb0c0483a512b8dde23fc83d512986160dcc1a8509f93761aac23d8601213d449e4dc85cb0ae214dc2cc51258dde23fc46451238dda3df2890c45920e1447e0b689bca23b0ebc094511b92de411478bc8c114da231278dcf1b1e2d44662bc91178a7a14d2871c6b121c544063b89100a22b0d445108354a22725b482288c0a2233c0c78584fea21f37b47cb8deea0a31a1c3499051137a4436501816ca21714f47be51099e1241f2845c9bd032a422a883c301072d44166a3829f1a91440e6dd8dbd11ba237c7c051018a1a21c2843c687210d43fe1178392a1fb24f45328942a1f70ae450b82b4a1f3346469750f79b063e546c250e99c1e43a287ac85b21e7090415a50f186160e3a877ca19072943b631b89baa1d70c041c850a78dd63ce446150c7a18e429c46150d38dca3e0286ac4cd09a6435486950ada15a3862874d0ad1c2d439e46688cb1399439625484e4a0bb15c42ab905ca1c7261c4d250e192d625944e650df8d561a8c359908b137543761cb8a01071d436e86a84fea1b326f40b789ff20e5435e34384a709c9435651b8500a1a7133426984fea1a326244b586a71349433e4dc85971e521652863d0c71371433645f8a831185429e85389b8a197219421a9098a13f427c4dd50c98946115a863cf2f1e56164a862c5431f01430e1d590c181da0e4a85fc4591ef942f62f58534a1770eac1c9509d92ea427285cc5730d2e17342e250b78b9a17444e650b59b760cf46de50b3920e0d42858c75314761d42857c0ed073142b67098f991c2942ae2ad88bca1531aac84f50a79e463c942c950a5886a425a851c6050c063df2850d0451271427e4b7909d8ab618b2844c7952111426e3398a650cf1426627c8a4709f5425e35184a709f1425678a8f80a12718042ff8f7ca1231a1c25384e2a11f286c15b508d895e138a845c9bd020241ca78bcf170b2942263c98f7ca10f26f434980f502d942162de8a550b7d420e3ac875b139942062718a4709c141464de869320a141fe4dc859514aa164a83ac9c101da41d283ecf551f0141ee3a58a710e91418e3439062a0f31b6c4a78894a0ef05bc4de5031a06226fa83ac3a9072941ce0b589bca0e31e6430084af08ad41be3518672a0db26ec2fd896f0c5941ae3cb8f7ca0d317ec4e050679f320f7a832c1751379418e41b84b509c5418617c8356a0bf0dcc1ba85bca0bb3e1c2f9853b0a69416e4e085f320b3255449d50578ab23df282ac9bd02fa03d40b850538aae16f2828c0e702e9413e14e82991efd41362b8902ca0973e744c388fb12d62692824c74d14da1d42823c9c1128229f449e504590fe22047be50438eba1d5c7c0504192da270281fc30b207b0f1c1c7503b909221544e65039879625ec4dd502f8fba40ba81bc82f104e273281ac2d1056e40ce126824f1ef540c67a687bf205f1f847c0502d8aae220429a502b8b8e29442e0502986020c644b19020a04f26ec1e4805d026140965038618a0470f241c750218db2233c44b501f8ef61dfc7be501d8492091c7bd501b937604e44fb81349e9b26fc3dd8f4d0f7d40667ea9017847208d47bd5015847a08ec7bd50138422)) (q (ReplayFast.packedGroup 6 0x3fe67d18bc2a0032db48ff4fa3a4123e8c8008ff917162dac7f84fa39f462ed2904cb591fcb2ccc5a34fe7958e3f9a902cac51fcd404680892051fca38aa902d2051c65404680892091fca38a2904d2051c61443e8878deb24123782887d10f1be948469088de92412377a908d10f1be53f867f08de7241237727f0d10f1be13ea67d4920b1b013ea687b8d8c9fc73f8c9058d7e9fc743dc6c54f9f9f3e482c6bd4f9fa1ee361a7f9cff31f3e3f0c6584f9fa41a32fa7f9ccc119953fee7fd8ff31f8632ba7f9d20d19793fee6608cc89ffb3ff47fd8fc319593fee9068cba9ffb33046635005a00a3ff47e18caa9ffb483465c500599823312771cee3200a48cc63b5005a41e3212807d00f200a48cc63a5005a41e320a806d00d200a48cc6395005a41e3202805d00b200a48cc6385005a41e31fa801d003200a3fd45c78ffca0073e8c5dc51ffa3fe400c7fd8ff3171947fe7d18bb69fcf3f9c8ff8f9f1fc63ea47f09210a5f7378c4808de4a32b3e240fe8e63232a06c28a3d14721014be60be818123e226e2799c69b09fa3ccc2df5179a2f226ea97bcf87017602a404c522d9a8e35248d7922ca5eb3e2438986eb0d8d4bce7c2845d08ad47962e591e4a5e3187c30e88bca5df3e140258048a5db26f43519224a3d73e248f552eb85a245128f3c9b90b9e479a8ebcf8523ad441e4e083a7220d47667c191d8a5d306dc4df86dd129e1ef288bcf87222d45ce7c2805d0091462e7c2918aa32f465c4e0517b937602948bd5175919623348ba9172a1c73e1402682310091459e25691669f3b3e7487150f590ca43d2973cf85219141c67c29070a1a33e7486852e593760ccc19b8130a5c7270412590229f8f3e447e3502d9f0e40b2826cf87209940fe81f89c0a5c3131c2f68fc4a5bf0ddc7ce82eb07cd4b762728a3f09d54b6e4de911f13f205c27cdc2cf1f360d8c1f152d988d23e3432987f909414b5e3588f9d120a218c4d252d5872e270278dcf1b13714176440905ca137426c4de52d39f1a01ba968c39513814b3e1c789c0a59b0e5c4e052cb8c6a26ea964c63313754b1e31789baa58b3e4c35b52c38b3a26e2960c25f137d4afe7c486c6a57b3e5c48452bb9f3225fa95ccf910e0d4ade7cd83e2a56b19d44de52b38ce226f2958cf8d09414abe3e089bea55b1ef44df504b90b2412a955cf8903613f7e7d78fdea5531efc4df52a79f161132952cf9510e14a8e7c38098a54309744df529f84c226fa94ec263137d4a6e13389bea5333e5417b529784ca26fa94acf8f0add4a4e7c28048a5233e0c013528f9f1e02da946cf9707054a2e7c38534a51304cc4dd5287826a26ea942cf9303454a0e09b89baa50316644dc527f8b2626e293ec59b137149ee2ca89b8a4f33e6c4cc5277927a270293ac941138149ce7ce89a4a4e324e44e0526f8cee26f2936c943138149ae49f89c0a4d324ec4e0526787222702932c1711379498e0b989bca4c33e1422b525f8cf226f292ec6731379496e33789bca4b33e741f3521591de467c44a4ff59fea48545b88b670a1e2da290acb57242945466a391511a91495e4de867114b219d292ac9bd0d0e4582929c9c112de17ec8d652518d0611ac273524f8846435a926c98d0569492e5f085d317c5492642d870b0ea1491e1828f7aa48b3e741f352439f061c3421984109f9b172c7e65241a05646f42e78f80a47f1fcc3fc89cca423484456c5215a42a2d7a903d2071c1148f69038e069f3f3e7c58251ffa3fe2c528c6c141027e3dfc0e0918d03f947d603d80f323e948ee09389f3025548e667a821919ed47d67c2823923e948de617863f186148d66a387e31a9148ce6368fbb18d548c661e8c3f185e30c46118a09183548be67a875f19ed48b63fa89cca45718b44dd5229856a27b415f52278d4619ba912c4c10cdd488e3408670a44307f44ef81f8a43f40cc1cc521d86e60d4290dc9bf04560b24133521984560aea90bc7df0fb6273281ed03d13813b861e892029fdf26ec09e81369f7b0b0c7d6c2e3057d3eee35489bd03321abc4dd4fb98212041c7bd4fbf890213e286ed0dd13813fae2ad85bc9fdb3e0c2084fab8a9226e27d3c9bb0aa618ec31850a9a15226ea7dbc7850f023df27dac29b052e272a909d2131f6a3edc7d38ff717263eac7f68feb1f7e3ee47dd8fad16ea2ddc7de8fef16622da42658b029fdf2c2458e8fef16622da42778b129fdf2cac58c8b29167e2d3c5ab8b609fd73fac59c8fef1f822d2a7f6cfef1f823fb45a78b631f7e2dda7dacfa31779484e5df8bce9f673e8c5dd4ff79fee3ecc90a8b6324263fb45a84fb396e648545ab8b5ea42b484c5a68b4b1f7a3fa459a52139fd23fac59d4fe99fd2484c90a8fb31f6a484477052159f3e2c1a909d1ff162d484656a843715ad483e63c8f9318f548366598f911969482e6bb88651af148264dc8dd911e2376a903ce05233e380a7f2ce251f36389a902ce2d1f3a38ba7f6cfeb167e3fb48ff8fbb16353fae7f592051f3e3f92902d1ff1631480e09889baa40330bc0ab8c30a3ff2c447d78b12a3fb2d9c5b485270a423e028fdccef1a06341467a8cf719d2284c67051f98e661cb446351f79376156c34e906ca3eb013c02451f3937e08b40db8266a3e3105c27151ef9f0247b67c68f7ea3d707440d851e993821e0c8cb51e7883a) (q (ReplayFast.packedGroup 6 0x308aa2ec46324c1516e1b9943aa25710d4895545988363df2a2bc85f090210d427c545588be4982a29c8951e562272a28c9bb0a9e18ec965544f8a06290c27e544d883e1424274544ba05e3e0436a92aea893141c23b84fea88f270407a94458756499aa21c9bf0db6258c8be544188fa4982a1fc841084650f6235868f09c550ee05f8350a87302fc1bd8350a86f26f40bd818f24c950d64dd855b090225d4915540b8d0e502aa19c55d117950c677b8ef309c950be3b68769139950b6283846509cd4f1e9d593c6a85726e42a388f1113550a69dc89baa28b0b442839144a84f1a048995425a59e0f244dd542380e601dc7bd54218d024f8433d541f92020d52a0ec6dd038e26faa0dc82b1072439aa0cc90106f61d22a0bc6d325e9505644d93ab1dde3bd493f5413a51227d494354119efa4fd47f6540f8aa64b2aa06c681281715cc33d540992020d529ccc3a72731501e4df81c305324a6aa02c0c5018e3f3aa01c6d9112550064e083c921b94dae821864526d54ffe4e083c92185475623091d525cd4ff64a789c1233e03b48d353fba4b6295c95a53f988323fb29fbc9bb027e02949ce53f58afe15f47be53f3a2ea4eac20e92dca7e33ebc27c53ef939a439c4738898a7db1b2c36f92bea7d723e42e885c0a7d31a6435390e6a7cf3c1427e8ef727554f960ca8176a7c716442c791c2a38f1d243a68f45238d4f862bd85791ef94f7e2c4858d11294f7681585d10b9a43829edcf131e2a4b129ecc41b1fd9462e121807323154f5e0fb8a0f03f54f564dd814100b64a229e9ce6311e226e29e8c579222d4f3e4df86db26c54f36233850709cd4f2e260883108ce141c34384e6a7933e0482186e50ea54f1e44e889b0dae4f162a28f80a787226c7a78894a78321d443b8f7ca77f1b3c95f53bd817e26e43408fb124bd4eee1b09394a77311d431e93b7a1da294c964539790ea4e5a9dac3c907a649c29d9c0dd01c2413a9d8c0fd25ed4ebe0be807901ce05da9d6cf7b23324bda9d5c8cf11a23e029d4c46f25e54e9e05f89b91f62454a9d2c13d23254e8e43c830b27432544934539f93ce4a5a9cec9bb250627a48d5539b87564e668cf9268a6e301dc9b853978da24bd29cac35313f60d6a923c303248d4e4e4b789baa723064c0ce89caa71f1a6433e909aa71b06dc955538b83aa4aaa9c4c9c10756430c8d385fd13754e1e4e083ab01f6469a9c2c9bf0756013c96050c3a18627029c1c69f13754e064e083c9259e4dfe08281031ef54df60dd92aaa6f702a4951537986260c447bd537780ae4b029bac3a70731462e02e804b23154dce4dd80a5028e4a229b8c02b01824a429b7c4b924c14db643d887d1ef94dae841864120854da641982dd137d3cee79d8f3f11794d9e6a98d55220a34ec68e8d26a6cb06ec0de9363937e20b48be5361937a15cc340926ea6bf0d8417c91a89fc336fc7f0535d9b3a36c29adcd9d1b593e7e6c98d6f1f3d4d666a58d5ca6af348c69e53559a4634da9a9ccfb1a214d469198ce4a69f3344672520d99a233aa907d20f24193e8e61a8c4aa5ff30d46285307a5fa307a804cc09183d40166048c249fe33fc45fd5001a0022f6a805cbc517b54c368008bd4a61f2f145ea5311a6164c446a6530ba6164c3c69c530ba6164c34692530ba6124c2c68953099f864c2467e4fc3a4663f0c6735233a466402c8029009193948ce9198cd2a0174c14805930718c54c16981930518994c0e9809303186d4c0697e930118414bf697e92ff18154bf67f892fd17f93fc67fc8ff117d13fe68008ff917ad40068008fa3178d488e05f89bd0186488c4dc5101907a3e54880534d9f0a01c402680ff009147be11487650ede087c8f750bd8afa21dc7c385570a7e42f2864c79508be3e142fa847d2191446e7678ecb223544867c28471224144667c3887d0c0644629a5c8670915481e4c884889fcb263c400520986fa0d1a7f4c3d501453fd67fa8fe8a3ff3fd45ad91ff24122dba800cff520023f945ae510fa21e481a98ad315240d4c668879318a6934c5498c53479b7237229a2cdb71b914d0e6dc8dc6a68336dc6e3533f9b3236a299ecd991b4d4cee6b38fa8a67335146ac53379a86356299acd451aad4cce6a18d56a6633464698532f9a3634ba996ccf11a0d4cae6798d06a65333cc68453279fe63372771cc571dc54c9662c8ee2a64730b462053219856310298fcc2d18853fde6018c14a427484c5f94fe996b640027facff51fd22cda7facb331691404670e90109fff386c80850079c3a38827d9ce1b1c414c7698e8bdca4274c749098bdea007400c5e4531da63a3ecc8038fff1fea3fdc5c8531da0062f3298dd0031795404670f9010a15b384485652079c02481a98ccdff240d48f66fe923ca62f37ec91e510f9bae443a98acdd5221d48466e99210a62737449084fe19b9e3f82905cdcd1fc13ea66ba8fa89fc735cc7f150f79ae243dc9058d7ca1ef43dc6c453119a6a4c3e690930d9a1e4c2e67c930999c63f0e9198cce9fe7328c7f94ffb99423fea7fecc9f1ff9483664d9004a4674024919920d19323f0c654520da41a32da919ccc119853b8e6348ee2a01f319c807500d98ca4032907cc61201540269839009241e317c9198c6ea41f483c63e530798924c166199303983a4c0660392ff97f24bf65f28ff197a6) (ReplayFast.packedGroup 6 0x44d64df882d226956ce4df86d1129e44baad8c6ed257d56be43d870f277d566e01682db2b3556b67d88356ab5723fc7eb53938ae641ba9b0d361137939ee73d92f72725418e2119062ab5321cc4b68944a6c31a749b055a7a53a4a6c02781b71ef556966708cff1a0248bc666934ea88312eca2055a392de49c2a59c69b296556864e081012045567e42094d5137e08ac15f559d845601e417394fca73f08b40db939f23e5466e283919aab3707141b081f4ab3313f45208500ab2f06fc0fe5595886a13f2ac9c22d03aa4e32ac8c9b90a8e23c493d540d8d465032871c05d21c5563e4788354a1d727041d390eaab173eec27f50a1938225bc850558d9382563418b958b230d56364e083ab25a24b3407c9014ab1740549c3558996ae3fd2ac3c3a9296d4f6625e857b08624f62950c9bf25422854960558587564b02837c4c120dd560e7c78f80ab0326fc4aa94eca8df26fca7492acaa2b26f425a898d24ad544e253925ea5f74beca8995151a0a345c67f946ea8d34beca345315a5f64c5299dd51326753e7ea8a95131f3d3f8697d8fe0a4174bec90550f7aa2643da98dd2052635483ea3c920ea4674814a3c8fe7246633aa7fed4791ff94c0e9028fe7260631427fdd4791ff54c9ea3c9326a007481480150019fce4814800531da40a4c727e1d20528f23f9c7e153519fce4814a3c9350a60f48147f39306a60348147f39300a6173f9ca3c920526154c267f3920528f24c24688530d9fce48149865305a40a3f9c982557f9fce48149818c4a9fe348147f38ff09ff348147f38ff89feb48147f38ff4a5fb48147f392fd18493fdea878ff6a6934bec9a4510fa5f6443a98cd2fb2631484697d9210a6274bec989533faa2a4cfa99ed51526793f8ea898fe29f53544c6b48fa8aafb54546ca557baa2a365aabcc4ad09623df2abbc84724f155d605592a2aae73dec7e781d5051555c605c80bd1ef5489e91389bcaadf26f41b0911f06a601ec03e9246aadb03140638f7aaad7450461e55699db210a48ce55559372479c20e85cf2aa9559e32a86511f01559617382b4aac73e049d586e511853cee2fb85f90d3a156c79d8f7d27ea3b947f55561aa524a644e5555f92020d42a47c6eb291d55769568a672551556e3c4878b1ef955664b794bd929e52f2aabc9b92586555652691a2a3df33d48f78cf6aaa70dec0608350a9d720c4a75555180564f5aaa7c43511fe1d22aa6cfbb0d564a1aaa5c2a1054e272aaa4c217005a07eaaa3c5fb137548661669218aa8b26f40be92daa18327041e490c0aa872da42878b66aa832cbc2558b30aa7f26fc68f9105295554f69d588731e2d54ee7d58547025554e64de85fb137a455434f8a570cdd54de43993ab113554d69b695171ef954ce4de80bf032a498aa98c6d91f0154be4dc84170d1e49eaa80cdbb2a0236f2a96cfe7240a3fe49259142aa570d4c5128354aa53084c10a89caaa4f1c544298824aa4b109c20a8feca0cb06548325523937a497493784bd21455446856931721d25442963d2c714b648aaa90c69f0bf23f02a8fcf170dde439c47d88bcaa3b1c243868f7caa3701e40be92daaa330b44847d08f0571545e4a792138da22252a87d205177e543c90955159b1e21e46c85205970e3eac5c44fe793723f9c2129204aa2735b4a6a8d6aaa23388c808550fa0064c72a25d44b137d543625d847b24c1542e1b8835caa1312fc21793d8aa0f492c5e0550580f251caa81c03700524a42a80c8e511c63e0282bc2e1058147364dd8475239a48ac2189056a9ff12fc2178feca993532446254fd859a0b02a7dc4bb097e3df2a7cc4ff1dd213e2a7bc5091de613a2a7ac509083e5134a79ca3d09c953c6285850d139953be28384750a0553b64df86dd29d711ac8be54e9947e44baa73cf511e964ab2a72cf8108564672a71c50708ea13faa70c029006a4a42a6fc37306b9537623d92e6a9b71bbc46454d9937223bc2a3907ea9af074c95554d585ba21144df54d38856533aa68cef71de61382a67c481213153363758f7ca997172c2a885bea9933d2445e54c787720e6c1cc54c58a2614444e65481a95e5202a61c2e7245153064a789bea97f172c2a785c6a8df34546968d3f28dd52eea5d89baa97b21cc93b54bb92de503aa5cc9010e9952de1e38398a8ef26f40ca9476a96b172c7c054b38b9a170285acdc31b8a42d46d58daea9631b2495f54af9e163c0c27d54ad985e191c61854ab9a4e47fe69d8d4e9f8311ec9154ff59fea3f048ff54a999aa33a2a53c541294b1a3c7ec54a39a8e0aac6a454a18aa2231479785c4a93f367c6d7549d9f663ffaa41cfeb0ab6520aa4dcc05181952661d48398a92f30bc3258c30a2df351c8b78d48a92b3c2478192a8a9273c5478692a8a5934b24793922aa92344bc787917ca91f1b3495f548d81fa03fc7bd548b81e203cc7bd54898a763df2a43c6db113d521629b928aa9073bac2e2546fa6724d9c99d8d63267a3f8ca375481a3824aa2a07c9bb0c76503aa3fd28b1ef951f67c0902f0dc61f62a3dcd3f1aa551e664a941d192d51de05f9072a8eb0dc41ad5473859a0ada778d27b1de249f2a38d28f1efd51be9a08d9728d251b66d1946b9b66370aa34d349262642b498b8fb321d23ffaa33c54724fd519631e8f80a8c7066c4e554618ae215d47be545f981a)))) (q (q (ReplayFast.packedGroup 6 0x172c94a55df85be577ab8fc55925155c769ce813f23695b1eb638a3127994c7662e96a718b54cfe99f931d2e362f6298ed31d17dd5c6e5f08be313fa2f42b8ccd0d048a342a9fcc4b127f151fe9b6947eae2f08dca3957158a8e1b6cb89c8932e2329fc44a540392c618f431d93ab28063e02b87c8d1137e4eac2339030ae1b467c4a7929cae17145428d8f80ae1324041a84e8f82463a3c092570781d20c3caba570592020dc446257039f7605dc86c80e727055c0624094f8adff073495556fd86c206e40fa56fb93824054a225475861651d2b7cc89714d2226a83ad07513815bde25c84bd1ef95bd62309260ade7219442982beade3207c15b4e6d9efe45dc02a8e739ce639d473692d2addf02fc0bb56ed8592071473156eb84560b9cb6750779f7610d42e0510d937a443483b56e985a64aa2b73c97324e55b9621a96caa7cb039c9f256e38d3e129c27f56e1894e19eab6fcd4f1aa248d46999354adbb26f40be9189223d5b6e4dc85cb0a8649f2b6cc05702455b5e36c946eadab188445e56d3859e272ab68c9bd02fa01e488f56cf85920afab66c41d09c95b2e3558feaad9301e4a8c56c788ce141c2745531929e4eaca9b95c10a8654c2b62c30d061e5972b61c85f299d5b0609489e702555afe06f80e3209d5af64df929713ce4a6ab5dc69f24b54c7e4e083a92c3d4c8e991931f185e30c46138c1b14123062b5cd187259d5ade4a88894ad6b20b43c188249e17139478584e2ad6723fc89f56b19c9639447e781d105ce0a2ab57c9c124d2298c93656ad931a447a832c9bd017e41927fecb572a823fd2965cef71dda14029dcc9bb27724124821936b0aa64b2c45b88b120f555ee4df8fb513960ec494f53e9a7d24f9a99dd33b2af53ea67d4957aa67b3ea499e500da01a3ff299fd31d17e155eeabd933ead5755ec6d24ff3a1ee352c6b04ffb9ff651e47f98cdead533fec66d557d9ff6336287bd0f72af93f8e6b28fe2acbb01ecb2e56a78d2626e2b2bced72cad58a63709628ad4b270407b95a2abf33dec92395f8a14f05f403c80bf27c93ce679c86eb214e294c4634e7b93760f4402d901b1cf20a3aadec7832b794dde4df83b726ed39fe73f8e7aaa2726f43519512aa1315d4a8455699dae55a2a47c709291d5a8e17382bca97b52f44e05559aab22702b50c4a70d32142c27e541790ea505aa15c36128555a7ea1389bca84b17bc4e085f10bc65092b4ec5ed08c64dba9c7d38f13795a6e4e0894f10e624eaac9c30d2b2557ae21795eaa8831e44a2056998eca46ec3b79582ab5f1e5cad752438836490ab4bc303045a06ec8f555fdabfa26f2aaed55d137d539e07f807b048645caa90d521137553a67a589bf1ea253a4a73569585fa08fc0ea91e2ad270de40cd9244a7f74fec4de56918bd614ec2bc928aa72f1e049cb568fa33e245c8d3500ba636402a838c47f20e14b1e96389baad1b25b4936568b92aa49aab44ceaf13955a1e2f79268ad0b52d4aab5683acb650f2b40c36b06ee5982b3fc9c1230e499ab3ed0932ab159ee03e82b6ab7b2634ade56798a7a26e2b3bd2bb29e159d68c392aaace7253c4e056718d3a17eca05566f93821df44b694bcacdb25b4823566b86c20d4ab34c30d29ad599e6b18fe2accb10d42de566380764a42b30c17f02f2272ab2fc433238d597603e8f7aacb7108c21281f4acb31df44e05657a756151444b5655919e1b9c46056539076439ab28d4c91f014b9e23092e6ac9f173c2e1564d8a965212b25c101296d592618383091ef5591e99d933cac8b333466a4e6d9cda39bc09356438e261c54b1c56419a9e39deabe8d5f21ed45965f0916517c5504ea0989ba9ceb39d473c81269ce739cc73b8126ac7f139c51884e8a96b173ca5a563d8d3e19eab1dc1b903f958e62fc85f71ef958de3d887b3112958d67978f80ac6708240fe563192ba49e2b17d25d14c24acab16c69f24b958ae67a822719ed58a69e086cb257d589e36892beac4b33dc1118cf4ac4733d45098cf6a6b34d647cf562184f234ca8afc71122bd587e4e09267143a4b42b0ed1bb2c37216c21a874cac3326f434a867f2569585e42d84f8ac2b216cb09c8311049584625b8b3116ae3fd2b07c9bb183248dcb06cc23187151b6abd946ca9d753ac4df5177827e45dab05c2372c130eac1cc56078aa223fc2df8a590b8558162a18894a13b42744dd56038f1a1e447be560192a254daafac0c71c8e00acafa55ff805607d2918cc3f2462306461155fda4c627ac83955fb90e64eac46255f983a208b49be55f792da465aafacf7b23124a42af9c4332be315d4a4bc4171fd952b6a5694971f01490e2ba9242abdf20dc21184e4abdb4da441b81faabd715d48ec55e993760f448c755e7831205f4837d06f1379559e6179567186157960fc8a0d03ed578e1549066abc30d848bf518d86c24632aefc2d91395577697a8f7cabb7354c6e18d631b663f8caecd57b1b45575e34288eb24f150cea1992a2abab283494e55d388ce3e02ae8c4c9098e3df2ae7cfab1125573623095cb8da23df2ae4c29114220a3aae3c9bf2536278c94f5153937a4f848a955c59f2a2732ae1c8c714a22302ae0c94f10e656eaadfc68308d6138a8c6d3d7005a4632adec5ef12aa2512addc897149a2272adcc5fb12de2512adbc7fd275656d67c582a51efd) (ReplayFast.packedGroup 6 0x1d8c7c05317a4224c6498b949da15a43a4a4e50f7a03a47aaba3cdab1b5e5d1aaa0d31721d14cbe1bb9528a2b30904a615719ae3245649975347a2b24d1ac0cd7193032550487b531dae325504c0c931d1f3e51e47f392052622357297dd71922b24beaa96d8192a8254b2a34d15928d14d4eb8c9352a4676064aa0931d24654c0eaa0981926054cc6b8c9330a1f35c6487c5001aa8240027e1d54130323f0a9a8d54130324d42983d54130324c1a980d54130324c02985d7193032550498e930aa6135504b8c981926114c36aa0930ca60b5504c0c9304aaff5504c0c957e9fe35504c0c8ff09ff355047fc4ff5aa823fd28a1d81922854bf6c0c954125f93fdec0c8ff6aa1f6064a878c03182d42b68ac90aca1d345648745855ae323452c29d81918016146c0c8bfeb09f5c6468b584dada6272c17082bea8872104a215137a26e13faa68d4d1205e3e047a592aeb0971bbc463584993824b345029266b08f08040fe4f318aa23cc4bd058458aa22344bd054658c765192928c46b0d06129c8cd84eb24a25fbcc21d4d503e96106253885f28925392c1fd8192e3255047e1935330424c22a88d15926325442c1ed141183160c68cf9831254160ee9e194b4b0735ee4b4f5837987660d66029008b0675d74c18c94f00ae26fac17c4351e0a471ac16c15113955036bdc940ca5ff4bfc806582b8aba16f2b43c9c112a25a1abafc09d2ebd5dd6bba8783252d60a642d9594b04f0bb492c582588f65ff2c11c9bb015a4e72bbccf052ef15ec636d97b0ad1727043c1968aaa8f0f141e8954713816086b118ce0a2b3456470589791c1945668ac89baad7f30a491853b3a7665afc7da581fa7ea1a8c33d581d89ce28cc275581b8c7e052c4dd531f81ea4c7aa44c417291160665fa981717ed55ae4dd8c1b184e55aac0bc0f7137a17f407789bab02b01e416882b6b027270412083c92f7560464de86a324b95eee4e097bb259d603e2ae939cb01b45dc91d580b879e4962c04c20503f9601e1e49498b00b16842d294c8afab10d4bea580384564ffac00c817101644babffd5d91b655ff638987151ef95fee76e8ed9275557fe16d95feaff31854bec57f7919e2272bfad4f10d1a57babf9cfa3241d57867bf802d2bc15fc678e8f7cafdf10944dc534d80ba08c49a657ed9ef6462480e9172afd707140fe55f389661c54af957e9a48e5f9eab68352afcb4d549ac57e3a2ee3dfc02a812aafc3233cadd57df852627a414a57dd9e8a3d4cae157db985e051c61857d9980a4504606960cafaf3d1c7aa95c2afab219417388ff0dca570c7a9874aafa70d941aa57d186024eeabe7cf7d2c064afabe6c09d25ed5f2eaa08b572a863fe2be4d17723555626aa09588ae9f303c611974e9e9f3d0c7a795c2af8f10d442f8754a1ff0f2487f57c590b61d52be1d57d19d95f064df884108d646fa875c3a7060243ac50292ccaf7f3b7476c86e52756570a861c3c9045e430abdecf7b00ba0a2aa4cc30104825262bddca23234d5ee62f585ed1ef95ede180931eaf6b404c0a79528af6726fc8df8a7725595ec64df882d225d54263889508af5f12043ec57adacba0b9cbb657ab86c20c041ad57a9817e4f92ae6c9bf28de57348c057a788c23df2bd2cfbb0cc24362bd1d09321465df44dd57a1918629bc462579f81760304819543593761aaca1a56d3858a5b4aac1c2a50fee560a92bc9bd0d06495abceccf5237633dabcdd00d1872313abccccf52d3233dabcbc22d1ef55e563209294af27157486657919d02480abc7c28b142a0a32bc5d78b24e15e364df846b2f1943de98e90f7240a51e47f393111ac1403698e900ca41f4c74907500fa63a403a992d31d26493b8e98e8ee29f874c747e15351a63a4d42984d31d26115e364df895522f95e2e52f926caf13251ca78561589525852bc3c9bf1efe413c0df9296af0b12a441b8824af07467c9365583ab063dfaa5cc37129715e060e592aaa68f36acb558db3268e51a4bbfd1711b855df64de819520e55dee2559456aef3216c8e357778de20744aa7577584661e1c4df5773937a15f497657719cd239ac901576f815a0cea738c2951ce20a2abb6c2c904560b02bb5c8410846138abb4c9c112aa1df493b546d86f64452997ccd519de47ec9948d17265e34ac9998d3f2c8e354c9a0966728da51a282cc9c10f064162bb3c9c1131a1e3c9385765894e1a0c33d549b987a48c491b949aaec70f242ac89baaec30ea41e2824101ea0e62bafc3b702455d768cf89510245593e216964eaeb740e41e388beaeb30d941b091c2aeaf26f4a9989eb28ed597e38a965eaeab30342358c04aea710d435191bcaea333d43b78cf6ae9f450461c574d8ae626e293ec36506c2224ab1acef12c6a49f2a2bc6ab28ad5d2e1d292b6ae931c542198748a84f22f453f88bea6c3178c4de869d26c2292ca135747a2e23702ba2c94f2b515d0e51a927ca8973b6476e944aae833eac4399078ae7f19f434489ccae7b10b42e785c0aba7574c4df573b931a17bca065739827e04a2818d63f09c21314818573788fa13e2b9ac98d214656a2b99d6a72e633eec9315031ad4e4992ae9d5d320615cbe21796caadaf26fc3ee96d6ae5b3b2c76785710a7a1554a3f572b90fa445ab94c98d2b715c9e0a1813d13955c962f985f51ef95c8e7dd9264ae43)) (q (ReplayFast.packedGroup 6 0x66f634e99bb8bc619ea737d2031cde4a0ac6ec97131b948169029998b37330e497f5991846e6642cc9d9932e9d66de6a099b6b27f64fc8bb59b79aa6599c7d498133349666681793ab33323e02cdac3c927f966ce7d58122b0db3b64c3659b1846e3f52806c6c9255d4c0e981900cb35f12044ba94e309fe53e49d597a1118e154c373919ab31f34a4cc79356b35b3504cc78d26b3570f24c6a59a988ee4ac2c35d19b30d64672cd3d3331a7e591c6a99667334b36ac6cd917128d5668e8a19004a9573474a554fa3a60e45047d159a1846e5b3accfcdaf1b863704a4ed31324165272cced5d91b3e36cc6d78dc31b824c4c91e599b88fa436acccc6e70db24ae2ccbc9bb12ea1204355855b258d47fe8ff8fe2b0ab3404c2a5995894e63aacb2ccd532c9664ecc38c38a9af0f4417394d6b3230b2415e598fadd63472cc6d0432c35662e35590caa1d310a42815481a9022034782523da21e482c856923d200e43a48085309999a550c98456bbadee5aeab4ec47b2d396626b7a8f7ca81f50a4a078f809f4f29047d35987a46e306acb9d973241d47b66dd8dbd22060d0c1a091ecb30b1d8c8cd5983919e1b944635981aad23e029e2d3c523855eee4e081012f7565fe76f8ed91dba558aa55d4ab1ced489634f9224b2fb5aac6d9597b85ce63d2cbcc1f532ef5fbc271597592d253c2cb9d91b1f4565c608090feb2df33d467b9751240965b6375954eb2d710acacc596991ae53c2cb3d19b21b53bbe77784e2ab4b5a9c9315623b0aa588cad2596599d2653acb1d60f228230e2c3acd471a920a8c15489caa63f4c7c4e0586593820f14c324f539ea661d2cb0d667322e354acafc9bb03263fbacaecc53201d656e4069480b2b32704159807b00fa4de486e595380fa3f3cca955838556560acabcbeb30a16556833826d2511654e9c5965caf7b3f3cbde5951873e0e62a6bc1d71f9e535cbde592f88c664baca7ccff30a965364e089550bea49a2ca5c0512025652623892f2b28f233446586a3086a13f478299459f964eaaca1c20924416506b939412b27f086cb93593da61e450ac9dc0f901f63deac9cc193250964de7378e792b9164d612094c2b26750044dd5931aafa4034b8c592f8bce5432c96c5f9310d4d1eb338d4f268d64ae9058dc326265272c94c55311a2151431d9294b24f4bfcb8c55db9a6647bcada8d032666613cb238d2b268234fcaed5925968a5f2ac91d143181d64867d794129d3f504c74f9176b23f2d5caa192fca68f39dc9a3591d8d465992c8dd1432011646689e92dcb22f351c6a494a32b0561be23a986eb22b48f4874591380ba47d2c88d34f2f324d4ac87ccd719d1560e3fe9582b21b08ac15f582bb0564a22c85d0092fe564266748d3b306f33fcc2a8d26a8d304b4097828ab10b253cc4254958a0e5254281560f981e583aaedd5db28d1583e60c960f184660da8d9c2950522073c8d95907989e4032c82d143181e308ac81cb4516ae550c983590183a24aaac7fc3b931fb0e7c8d35651855e07d2982d305241d5286a509650a8d74d04aec946b28d163ee2e58543250151e66948d3b2dbe51e46a758f9adee3df4c7bc4311fd943de87b8f7ab1eb09041688079058163ce0159290b1e3061c16f974ab1df25844ad89ccb1db11f4b4e58eb8d46489c52e925cb1d3258c44a58e7a69e4d4a897cf471e8644bac72c2d103e9638e36c889eb1c342dc81558df857243ecb7450eb938208dc875581b985e606c6184e8da0e63a3488f58dd8d4a49cac6dc46b12aa3d32c6cd09329b96276c548a1b3139635e98e930b1a6648d49ac53179b563684ba38daf262d63569fb91b4ad4b03d407396a51375634e21a96b2b1a3157484258cf882e556ac66cd332fc96016c0294b4b19747947c058c9883a142496e54b18dc252c2c63c08103e962aec4498aab18b155494558c3a9e24b72c60d66102ed62feb638f80b17b3f347c0842924814c5e6e29316b1771b94c5cc7650e9546fe7a591bea047090481158b79372172c2a092c2b16b06440bc9262b167466c96e58a58bf26292c58c967139962be7928fa4b15b26e42e7841d234562465299890b1576244c474eef9dde139a8bcce9f22f162a6a6a8831056d629e41884e2b14b11fcb7a58a390ca623ac50d02f08ce4602c4fcefd1ef96276a6a8831057154469089510a88711aca21589b8aba3eac9515899937a039ca99549da21e48f4a4e5897a9463dfcc4acd47054a3522ba2c77d2e89624e4309272b1233b6476e9868b11f538ca72588d9db25392c45d169104956d66a38d49294656d48b758899dae3b6cc34588788c25372c42c6db22f9620e76b8edb0a8a54dac40c6d92fed61fe36886eb257d61f6b6b95d2b0f70f4c1e49196b0f31b448be5877ae4e4e72c3acf49262161ce2eb85d91f0161c63519840b0df3b7476d919b0a0628e4a71586da33655a4214986b9486140ac34d3ab118e3c5c37285531f01619e7d791aab0cb090486e5863a336139ac30cee91dea1702c2fc5531e2d51164e08237288961761158fd4b0873f3c15a581db03a610c2735565848a1e0cab25809b0120afac2dc37930996166b5392dca6a34d449a955c5ab8a272ac2bcd4705463522988c74f14721d4aa75c6d129d548163b28f809d575b4c4e581fd1d560b027f3d6d320ad51e68828d1c9f3f) (q (ReplayFast.packedGroup 6 0x6986a928f7cb5374fbc47693ef12ba2252b21c85b04820b9c16882c100e665ecd3f94011376483c34f84c106f6590c40f835106b66a147d881e31f123a441079a9b08f669847be5643898250741bd9383340e1a7c26093fb0bf2483c9cb96432c724f84a92843124ba63e41ad8f050b1e4eac93e58e98782272abfccd9b06ca0d7cc3a9719320e5f64bfc98e8b2636a4c608956b2fb264c2d50c53d241e485486089bab53f4eacadd594591962334ca25a9d8782609ad4dc43709f16a661e493fcb52f027c7bf5383b02e03b49c193fab35766ac4dd5a95981a5836b069906b1e30d8cc785a93a016492ccab5a918a7a22528d9ce5d23656a3e34f8fbeb51b4114ad85a8b91e20d6ad3ec13f34f952162a69484b5133ec41a85a8586f6554cd418350b33b34cca3c93671cee3f8ccce5a81a2f646d48d9cea1236569fed3f9a81350a50741809a872b816a16d3f9a81096a1a1c1bd943906a20d6c7d8909b06ca12d434393cb31926a14a985a87896a1a1c9e598c927556a06d3f8687283a6a04180838b094e5704c6493ab2d8e535417382beb50350e4d3f868706f60d447d8979f094e426c1ad836531926a04d42c69f300e26ead41c0bb1ef56a061739531057e5354b635a7f85a269fc74a838b062e508c17382c0b4ff64d44c69a7b06f650e41a8835b0176078c2609539137603b41e482e723163dec74881b3041e00e406780d12e3969f604f916ab4f700ec9b85a7985ce0b02d3bc30106b569d62f7868134dd69ce3c182452985523e43f948eb4e349ac5419268b4df4acc524926eb4db27044399252b32330e48075979b2f2130ccc85a6ba7163dead34c8c714a6230acbcc7ab0f460b24cbc5a679dae1514d055a65883e14242725a57ab12695a9dbd3b71375698e34f988ead1727044c6968ab4c310c47f684d92b3163de01798f6af8329d4be05a5f9a06613ad2ed7f3246e6762d2dd22f19994c269a9922f26116966cea94791a7e4ce49b399feb4af402ccab5a558db61c92d29c69d098210d48dc98252ef1694676a916eb49f3e1cb2e5a4d8bf649dad25c9c10bd25da2d24c30306a5691e21a9616b2133354c845a45a6da5aba808c8412f1942b68569010a6c71b349b15a43a08a5ca2d20c2c720ad68fec0b85ef259d6736351870b0982216cb0d8435339943b64dd869d0bc643b2d1ec143309968ee42f99aeb47311ec27c5a379bf261241d499a4b46b03b4b05512b90be44aad19c6ef10be553acc3d2ff330e4c0ad18c4351e094fe621993f8b0db3b5cc36513b898244ea9e4d043279210ac8245a2f9a9e3f8ad16c22f288d68ae4de965d211568a6a3c8fe2b44f19fc27357798d46216cbbc5a25915a16fad11d6a919d968862888f80b43f35447f150ed9376153c31d90ecb43b461c87b5a1b8d3a15fc2178feaadcf262c42e96e6a07325b481c99eab3ff4cf4cff5a19a7564f044625a17929e6782d0ac3ab045e42bacd3d853334d684e8cf894f2c3d684607a90bab41f4fd47be84330d3a3faad06c6d12b61682e2f194650c31520e29c928aa3ef1a8c4dd91f70ab6520c4b784752941682686e940133a626ec2ad9426b40f467c4a79266a993156ca644fff92de624434f9889311d612e4b6984a9f673ecc7ff5a05a9e2139acefc55b33bd6246c48997eaa2b26f42f786832a29680e2a888beb40326f42f1869d24bd67fe7f199a4b3fb597487a5825b04a585a85dc22f217567ee230917cb3f35d4cc3859f7a286672aa28d8611f0143b68768a4528a15c2e5b4970b16cd67d6a228a2733d567ce5139266b3e31a0ca8959ef9fea4c3acf6cd0330a5679612099e4b3d708dc85d5965b2ca349acf4ce471bf25c6480e93871a39679e1d58057024d67961e292ceb3c710d435596c2b3bb42f4cee59e190e65ca2cefc9750dde509acb1cc05181a4014cb159dda72e5742cedcd411aa548f66e0923cb3b3301498097f3307a55fac9fd727044264fabdad7b5029a54a2c16cedb1daa574ac52c4ad314948066178c31240260b2c39cbe130e62f8acebc2e721e54cc62a29294b1b33b4476498d8ab3f20dcacf4ffb937a03d4b68572d9da617fcb9656299d9a3b44b1455f59c963924afa5325a64a3fea771cee31ff54c9e9929326a00f3b8c99350ada15a401a7d9d0ad1f65613ec279330b3ab613c6965853b09e34aa99fd33f30a5403e62a900eb0a32fb4c2859d392f20f4c4dd59cbb39626eaa68d4d1137d5fb6a4697ecae6b1e3cb9a571dae3a26eab5dd6bb13795e8ec0b97a2ad735ae44e05995b32a26f2c42d885137d489691289bcb1ff63fc4e058ebb1d626f2c3fc87530fd63eec7d89b8a187430c4e050ffa1fe2702c03c0ed300d512e76f944aaec30becbb0573b89825ceab2bcedb2cad41de0ca9076a73f4e7c4df50a781ce429ace8d8170c0d673eb53818ab25f1e14c975443a88626fab26c5712c994d869b089bca7b31c349ec4e7f9d0239fa907c5f710ee15649e84fdd9f563f72cc9d9932c1d51e6a3c953eae9f5d3cb074fa39f46483a9a3cd271a82354c9ab9346b39b3c14821509d937617e423f869d2139672e60d956b2e9e64c66298c4f201e64c2ce4c42909f9671e1d49266b38b07249555631908658c2ce1d7a1118e25dc8e959b79bf266daabfd57f241d4b4e02a92d2b3831a2c33f90e6b37f26ec07681112505) (ReplayFast.packedGroup 6 0x50744a795bb2d765cac43c941d34fe27044a795bb358e3a7c4dd90a7119a232c9b9878323d269c44b586030c0a13043c192f52ffa4f8489d938f206d4dce74f89bb2282306cd3f9ac72e564dcca348c05138261ec74a9aed16ae3fd498d933f1822309c61e8ff72642429c622995d264a253cd3898171d02657c43c941d2b76465c4558dab1ab657dc699917123166a0c6fb837b2dd634746e58355177e0d8c0f79a93199a55f4bfc819d304d5aee34384a731925f8446888cb2d764eac8cd84672d8e451496e884310764f7cd408245057d6a068cb90e10d324f6cb7592acb263394cd655373b4fe69cc4e05ac7ae560c84d3f89c11312260c4c682e72e5621e4a0e95c1129e6b1cd3f89c114ca59bc699941d2b82232c46988cd11a245c44a78d9b1b9626346ad898913063a7c4dd914118365cac74a88791bee0dec853918b34e6530c6229a83297a09541aa958f33a622ac68e88951b563eac2a38c051fee4c84d3d9aed03de2efc8cc8e81199a2d5c8019373200e3fd499f9930b58f1a1c25391752c864fcc96e94d5107628fcb7593df057e439c122869927b64ab2d53c3cf304d4dce4dd8d472b6a45bc916826d027e4dcc9478fcb0cfa1a642ef92c49d3f1a7cd3f89c10bf65cac43c941d06f6494c4c189891d3e129cd539ac728da02fcd675aa78d0e27042fd95c1241e55648ba9aa72ab53a7e4e09a732ab146ced36969b30f6605ca095469938217bc9d8c95534e15aeed4395c0b5cb13f478299449ce745dc7398f7eae570decd4493bb34fe2704b958603302e6b94b5d9aeb05ce5074ae0894f10e6234446788cb27625aeca0e9a7f13825704469887335ca57dc4a7972b302e6bac173837b231669eca34987b236600e474f8fab112a0d941ab80bb01a23f3cd404e9fa5ee3a7a8d9d6bb34fe2704d3d918b10e6253c173837b23660d6a9d8da870d0e129cd6c919b31924fdc96e93ab084a108c20b93df1f1a119cb6391452146556c8bf884310763e248cb836521c2225434c938f27b63eac9d8965d31bd51a6d3f9a7313815dbe1e8976ea36750741bd836503c622541078fab1d224eb274fc2e7007200ec7e78f7b35023a7c8d98e9113ea51a4066805b28e15cae1bd9a8906f65cacd378a0f35b969bed72868734dd5f3607497ccb5e3140452484faaedf075cbb75aef9ef64664be65aeda31669ec7bd572bb4fe6b944e0941d129e5a6c43992750f1250e4ae088a92e564acad75c9c124a6220443f94392dee54e2b5dc37b35125aead74c4b92a7169164e0894f34894ace34392b2ad7769fc4e089bb0bf66b94929888110fe50e4b5d56e18d0e5b82d73c8ef0a7a21f483c5ae5b4fe27041bd898d2aa60d441ad82e701763f3c0f582beb5c75ff4b0a5ae1a2d604947d0976ab5bf2384a785add817e0d72d6dc4a7274e0d72959d57925656b667dd8195359d578609f81412bc16b5ea928f80b5a320fcd685ad5811202347bf5ad3a7b2523c85155f793821df4afb58679f164b2c8bb9866b5a3260c4a69278b59f1a1c253909ab59b56ec4669a9aae235c4493e5acb9efe404c01c820eb593508c16882c0b58f3ec488a5ac589826b02d61cfb128d96b062f1869f27796a0e0609a82b57f05540a98f7eb57b461c1ae5abb977e6a4ad57cdcb26256ace34389630a8e40a42359a0ab56f107496e8ef52aad590e9f9917508ce58fa977c0fb25dd69fe1bd9a7f2c865b8c749830104926a12b71c3a90602129c3439ab9b092499c4dd869f35456ab620b93c0ac870904b215ab18a86234444c5123a2461f62d52c481205e1b9c4ba87d8ac87590cd5284a70d0e69fca0e837b350e6ac443c95bb233e255c4ae90c113761a7c9079aad325a6ae4ac788e7017e3ec492e898b29e24b7420b92f51ef96ae6d3f9aa52c866aa4d43941d06f66ac443c95bb233e43044dd920f355a64b418b8e952796129c34398c92386150c7c09ab9241e1a7c253868701ea4e0cc9a881f103615ecb1496e2b5736ae44099ab6b5730dec253868731920b9c9e59a87283a56ec8cf91a733a6470c2a18f81218226ecd5c9ab303d60d5405f9aaeb5670b04b2e9ab2b5736a1ca0e95bb233e43044dd84a70d3e13e43a398aab56f58a49f08f7d082e476427a92dcb55b20c47db87a735596ace2538687241e1a7cd59992d272e6ad6bfe93e11efa105cc7c5ab390361e043c293e124b95b8ec968f7cb563129c343941d280226ec34f9aa3340e56ec43a943906a23ec492f925d2c72207c21891d8b5530c2cc325aa5ac86129c34398c9283a6a9443c9aa913760b9c1e482bf27fa5354add93cd27556ab620b9090b5536aa4d52830b062e3a5443c9643094e1a1cc649a7f283a0dec34f82e733ae0afcb2e94d5279a4eacadd919f12ae25748d38979355a563c4738fb124be4974d5896e31ed653c43a28502adc75b8ca788f6930d16ab643c941d0616129c34398c929aa4f349d58e95062e597434f88990a863e04d579aad0e8661a2d58c6231e2d6abe34f84a70d0e07ac37288c71182188c92f8fb128116ab627c874730d147e69d591f933316aae2a1919ab5536a941bd80fb230e03041aa82e703d60afad52c37b354a0b9c15f5aa7882e4b72d52c1eb06b56a8ec9a8fb106a164d6c0b80f524bd590eb2199349ce701447395643ac860c5c74a942305a269ec81982e70581))))) (q (q (q (ReplayFast.packedGroup 6 0x6b42d59c5f927f55ed6a1182b6b59b150c46891c2b5376a6c4ab9acca8c70644a315abfb57e5ed2a80d4b50b91683643a9a0cb5770decd5d89c11bee26344c1898914ca356ca8082453566554c74d822b04863474d41911506aa0d94b3794bd2ab234cc4b28c1b2b124c6c99f950f137645049908879129e62048b88d9b0d0e372cb9584a7319254c476d8f8d2d8e472c8a28bbf22de69fc420883b313a6a4c2128417199a4594609956b03f66b7c993901335b24fdcce580e71b56649462299f6aaa754041bd955306a202ec7e75adf894e253c343857935be4f82d59dabb138226344e096c9229d4e069f09634b26f173c9405501b57627044c69501138264dca3680bf229d64de2538687319227041bd82e7057e4514a98958f017e453ad6fd5350da2150c2c195bb34fe6b7c96e59cbad8a453aa80dabb13822634a615abb84826aec180831510f254044c6881b101e207c525898b130a5cac1bd99cb35760c5c18a82e73591672e343964333960d94526958f11de239c7d89a831f0a1a1c5259ab7103e203c4c58985131a5b1cc9b920f27024e5c7be593793760f2402e81052d1e469ca0990211f023e3cc9b96c70d0e6adcb219ab3055e044c9495937b26e404c0fe81f9055e1094d519292b3970c0443c99cab5473e84848538188624762d59c6872cb607f486b95570432142ca789999242e255c4b38f2d2575672e8e1853d0a861a1cc6496c72d763e048cf9629218226ecc9693e11efa10c48ec579fae7e4b0ad5dd501101e207c525898d06f66a24d5d955306a25e7cce586872fa26adcd599a851f0a4e044dd837b35121a1cb63869f3546684cb5d93c108624762d59c37b06a25e7cb959900b3970dec1a8979f01765cac1739901359139ae41d90b6b5233eac9d65abb86ca0d6aa80c37b2a022994495891f122e0b9c12094c333ae0afc26194d50d0e6324b639abb06160c0418a8317071a0e24b2e96bb2b1e3ec4d41925f1cd23eec34f92030aba54f2d5dc6873192245c4958a6506f66a24a1c835b24be0d9434f89bb300e5aeaa80cd5b2e560dec6fc950110f20c2c1808315062e36ac6cd917105ce0904a6199d7057e56245a284c32cba2d5ca6a931b0d0e550cc648c452d8e4cfcd5d93ab2a1e304c9919a9106ca23bc47688e72b1e33346e580c135065bac8038bbf1cd63474a968c0f185248c4cae957d33965404d4888ef2dd6347418a831733ae597462282412b124c6c99f950f29862d14aa18b573576304c9918ccd200e48e41bd8bbf2a5a303c614923132ba55f499590f92b1e6a0c7348e6b1b96130c1858d5b246a6acc18588790d3e68ec3a396c2b56726ec60d83c92e9e469ca09990719aa45048fd9853266a66dc693994f241a5fcc80481151809672e69999cb199a1a1cc648301061645c46cd8dab10f25cacd599963320e5c648d7991722de085c2a981f91e2e10947b398c2b39726ecce583c92f7a3524b4782032b7607e43d6842521016a46d4882412b124c6c99f950f29862d14aa19501062e0c545ab9abb18264c8c185868733ae130cc64830105ce0afca6a96c72756597462291711b3636ac43c8df91ab60decb5d91c3233e258c7d58543180a45bc7c090c1181a3e444dd8c29246265749929ae11f02217cd525ae19a665bac1678d1d1b962efca969963320e5aa4b8c8ccd08465dac0f481f11f420d540608fb13276468cb4798ff35c23a3c09183c1309a673c072818d251a48247458344b5230904ac4931b267e543ca618b452a86540418b831516ae6aec609932306161a1cceb84c331920c0417382bf29aa5b1c9d5965d188a45c46cd8dab10f237e46ad972b06f66a441b288ef2b1e65e46668dcb1f626a0c68e9007177e39aca968c0f185248c4cae957d35721a1c3e887cd35522304907855d1e3a583c8135ab99a666ae46a497193396641cd599962b5731e6c3ce95baac1f3eec92f5a918d0e63246229543168a45c46cd8dab1bf26a44b5d8d33233e258c3d3879d0f523014bb58d491a3a2efc8608c0d199a54b46149231200e583ccae99072afa372cb8c5a91b55214f434384a731926a448e187a12d8e4eaad54c687094e632480f841725ba141c9d59aa92b765b8e3d2879f21216aa63d387a121215c564b19714aa03356ca808bbf05ce0904a6199d72dd60afcac48b4509865354d49868731925b1c5df9003267e543c60993232a861a1c16282cf29aa3474261824106f66a246fc940135525b8c86e9ab9137630646d58d9b0782467cc968c2722e26a2ca4d96bb2782372ca1c835b06a2105c622835f03e26b04867995d240233346028b5722de61f4992957d2a5a34cc804974f324d40de8a2937390ca0afa74fc4a70d0e433cd3f4f41890226eaa80d50104a20decb71550184a2530cceb84c30d0e632417382bf29aa5b1ca809543168a0decd458d9b2b124c6c99f950f351237e46ad940135526ae44dd8c191b56467c1d5869f1a3a2efcd498c132646309ca4d96bb1e82372ca1c835b188a497c0f8995d2c7233342188b57264a55f420b952d219e583c8b799072e325b0c69956bba756226cc4090c4aa5f54bc7be5a91b1026a442a188d111356a462539a7f1f02105cb63901f0f3e6a42d3fc687316541664e085ef131a4162b8ac8ef2e296b1e8bb8124ae575cac1909ac705ce5cac43c9a7f1382) (ReplayFast.packedGroup 6 0x677a8d7c46b1062139acf4c4ab05694f4e0e28268a2f31aac25484352c2d5f66ac4931b17b2655c60792fd33264c0a813c30f061a508ab16c9c1131a1e0c9345a99884623bc2cf4f239dae2344791953ca7074eacca2842b09f947e61b683549e473c8c44b5933a3166bbacc3d301330d55fe60d957ea4f7217c23b87d8a2cf21048b35aefa48e6bba92ac64326d54eb617c837306b15d06489890b118d5d0e2399260af3f26e485b85732f3e5cfcba1579f937215cc85b979ea77f1bac9df5aed937e4a4c7d0883123016ba672390151f1f013c9494ea5a49626e28ccc9bb1ef646640559282ab4727042fd95a29ce327044b69766aedf26f40799544a3b30a444328748b5b726f4b2e948d2ef94b0e4b784750c7160f660289bb183645047e155d18e265742c85cc051376306c8a0990aa607562498d8bd932ae4c3c8a19963180a4c04981983d25fd46cec0b80f527f564c62618079213566ee26099bab4f7210421184e0b29727044a7994ab5a7428c9da5abbb5762704d699a7b14420dec8a79653817e0d52d69d3bb34f55a8e2ae88c29dc326ec0568ee0b5bf119c27655adb4fa39cad1dc6a32815652e9b69268b57769eca3680bb01824074d3d9abb0752605c18092670bf6601c4dd5ac381da26eab8fd0452e3d4a2e440928ab57769ecd5d9ac32dc21a7cc0389baa2d70bac1e19244b57f4884d5f916b2476027cca559bb8d3e66eab95cef12d756a2636893deb4f769ec43c84a735761a1cd519a891382253cb959a3b24d249b4b5798170c0a26ec1e995ad31926b7cd6c93f72d46073c8da821735a66464b2956a3b51227044a79abb34f621e4d1d96af24d2605c4dd8687354649b430295ad35be6b649fb82e72e560decb5199310d0e129cc648f910422594ac8cc6d92fc16b7e4b2896b094e1a1c2bd9adf11ce1614c8c5653aca610940fd81f9228a46cab29c4a70d0e4b74b299a7ea3670d94a985653a27a239cd6655adb51227044a79abb34f621e4d1d96af1376429c8a74f9b876a3e6ab71c2e3058168ee25386873512270412287830f12530cc649a3b2146105c96e850727565b8cae05a3b8d0e129cd4489c1048a1e0cd5d94c331920b9c1bd93a72b1e68ead75c69f0bf65b82d3dc4a735761a1cd519a8913820decd3d98c935d621cc8cb969b12d6259430295ad2ca6105c96e8507227a239ca985653894e1a1c85194390da24e3cae096532c8556b62bd95ad06ca6b7ac98da6d137664c48d95aeb8d0e129cd3d98c935122704d5d837b048a1e2c3c493e105ce6bac37881d725862484d6d836534754b0e4e088730d0e129cc64894f235a428c20b92dd0a0e54c49d58a4d118240849618f2534fd6baed4489c10efa6aecd36878b0f124f844dd9ad9094e6bac9fb887305ce09143439a7b31920dec8ec82450efa5f7c1e8976f1ce2234c75295c135961b643d2879f1f1e69ca8ecd1d9137621cc7c681411ce24eac9ce99d30aba3c5a8ecdacb20263e44107843723b22484a1c9152a3b34f842538687138246b4851841723b269fcaab87370e7a6ba2d1dda3b2a616ba67929426b5d7605c0739152b4e7466cb1f5a7b894e1a1cd4489c135765cac1689a7b34e66a44d759ae91376462c8539aed30f65a6cba093ad24aa02a49ea86051f56026c809922103f60d9421295350af649ea8d9d1771efe016c8d956a3b51227044a79abb35a649a2d48c23f32015d0643988ef2e8241e411f9a90b4e76a24d3989c0ae8323bcba05ae985a22704d5d9ae9098250e4a9c5ae993825b24d749539048a5a8ad75dabb2e5669ecd7589bb01d246647e79900ad47130cb515a85877a4a0ad44da89061645c46d58317062a21e4d5d9a85326647e49c18687319234ccd51958926364cfca878d9b2e560dec173824134764eacd4c9a89062e0c5434391f93576483cb169a17204e15ec7db992d35c56a664dd8c1b22820f24d4c93212d7656ec1b288ef11ce563c6668dcb018202fc7d893a735062efcbde8c452fb2497402e9a930de2641c8038fbb0d321a9c8bc8c132ad6480c916821727a665742ae81f929aa55f446088c3084a249439e84e333d21e9489d8d5ab42f1e0cd0b5719a1f24cca813dabb350a47e49c1824131fe1a1cc649a8910f20c5418b869f05ce68ec1bd925d017e5974ac782c12d760b148cf91a707820d548c9819102f205dab16c69f3576675cb2e857324b96a26d5d9a8523f20decd459a890d0e63241738241347654c4a00943b2c5a26ea8fcc4c3096a675ac99dabb350a1a1cd51837b094e63249c182e7048268ecc99887906160c549d591f911ce563c52680bf1f624e9cd41925d1f76298435389bb204e0f2402e855d27fa504c81081451f024a54377858d11825c6496e51f9b59a54c4b5d919f234e674c8fc5933b50a0b9c1209a3b0d0e129cc64837b351664ccd5d84a706f66a24343869f28724972c99d53132655c664b394f0b477129c34393cb228a0afad51c8ed2c6167de230963eb24b461ca005a85b50a0c5418b99cab50b5cac173824105a20b04c8080733509672e17382413591459629e887711293a6e4dd80ed0776050c94355539c9a3944aa95abf8422085cd5f57d9b526306c4dd98eb2fb16ace34f9ab2b12725c4c495553862e6a12d74c9c12a726ba425e9a44ae836404ba093aca70703d49c15ad18d12)) (q (ReplayFast.packedGroup 6 0x63167be85570b85479ed3889c0b08f0d841ad97e90372611c8f1594b8d2249e2cd9d41d04ae66cc44a514d8ee64af2c33c07b00fa3e8440f88130566205c15784c50e261c5421a9867137e3c0c8a6845f0d1e5ff4a308f870a7659740db92c1233e652c9c691e70de24f048cf994b0a765184c6289bb2c9a605cb928f1d2d7240f4ce98fe0ac9b49a4b2693991f024f0c8ed90f72ca26a2a8a6c4c5102610d478198670e161c54389807b00fa3e8440f82b3102e0abc8a6983b10f2461c4e096a511fe3a8440b8813103e1c4c385871530ce0abc1598fa1229a60ec43c807b00fa461c4e089bf056213148cf939b2d5e49b477e89bb2ffa51847c38f1d2cba0f4cb628e9911fe25b4cbf978f1f5e435486d850709a25a12750d29d25823a84a0e8e952cba3e1c73e8f7d024a3bec77e909f22ee436cb0b927124d23e2c286850b0d623d7c4a593ab227a4fbc85b88e7257a150c7cf565192021d2aca5c879230e2704b929268a29b26fc0e2914cb07726fc1599447098a10d47818fa1055e60ec064946114aa69bc8598efb1dfa43548bc90db2c2e26ec28484d10b5649fc7d5854310e626fc9cd956325825c1cca5583b937e01f47d082b3055e60ec1598873288d60eec1d981729164e6cd8b583b898a10d4781983b1f0e03147be9a6f21663bec86a917921b6585caaa96db13761344aab907f0b423eacb839562b077131421a8f03137e3e8415982af2cba06dc9609b0f233e4e6cb578f19137610d4c1d836534de6a2c0ae9650b07760ec7d2594b836e5972781c5071e061402c33c4350e2a1c4c03d807d103e204c15988170562131423084672ffa51847c3965d30ce21e492391871d322704ca59a45129e180c78e89bb232e646447f95f707a652d414585c31f5e6ca47ed90dab0cf205c40f871508c211acbfe98671d3a1184bfe8f872cba11ac389946108ce3e84159941d03723a540db9b31313e3a441b28fa5296a3d5493e4e9d8e2651842338fa105666cc4c4f8e9d0e160abc1b091b92c660d6a8dcc4351f0e5974385881305660abc1b088ff2cd6478c0dc8e63237205740b286f103fa26ec91d874b043e45da74ece91340e0d947d294b50db249f49e1887d28893f6e2689556b0cf605c07a994a9eab681c4a780f5138149f693e8f5530013a467c3965d0e1610d440982b3102e0ac4262835b06a624040b0815d02ca46e4d0389bb2ca2507474881b3036e6004c3396d71fb5619e8dc89bb296a170c2ae854b1f02466c20e9867254d3f6e3fb97deaca32404b2e807900fa0acc157965103fa4aac731965b1fb6082474e86f1006645dc3a58fe902565a6472c8fdcb13f118429e97fcb66326e4d98989f08c259e2c4fd3950e2a1c4c40f8813102e1314c4f8f2100f226f48518f2b1df64bcc43989bd3576253c1b29759128a5aec45088a708564b2c3a54f21929e4e541b282b3098a1184233953526da3c84bac894512de5aecd438f1eb13f4e541b287150e26207c40982b3098a270423084672ffa3c848a980f5340e21dcc8c96bb359a466c2159401313d6cc61b093949e5701e44de90a3129e0d94a9a936d22325d6445489449e3f26ecd9498c89e43119c1b298171e423c7cd03975927863e9479596351f025a9c34384d31dd66264c4fd59913755e060d99780acf359e4bfe4f219e42627ad97c9c132765112d96d6a70d0e4992d95cfaf21316c868cd9b20a2031f944279100aa2337046fb9510b6535a9cc4c5b279dba6c6ad92d41d2581548e0ca8fbb2a4568d61e39a34b647150ca9b5b218f921f2c2805b1fb60658d2d8ec6e320f61d2c3b281fcb637466c7c084770a01469621784bd23496c662f7895124e9537e05f96c529bd6c5e0db92c0b62b3f54b2e96c527196c4e03d807d2cba491c9be5b1188461a442725b0f937e0eac11b92c0b61b26ec076995ea32b06ec8ca5b0b80aa6c2614e929cb60f26e434385732aa96c164dc85732db56c0e2a3895127855f26be489bab60317bcd7fc95124ed6bf64a7962cb5f702ec18b8350b5f30d841809394aceb59d47bd5a4d938225bcd2656e78d3e23ecb735af7931a5baa83ec54712a2226abf5c3612fd55eee4e082412f753d467a38f510e955816b02907d1139413629e904cb5eb26fc11681b7252d6bce8cf83ab24e969be1b28352a8e3467c4a89848a5733d3c95c5257937a129c92b58dfb2ae492c4dc5a819f620d4acc6c70b331964f65e889b9177e492cc9e56d982fa0eac07a96d89e573cbc7958fa4b04f1f9c3f789ccb16f1a3cc5b57f98d9e56c2c93c9012f55433ea849ac1a0ba3df2a7ac83729e9583ec0b8101208d5f1e47f97c6b5531bc4377828eb57327042f4896f208d4a2e2bc928ab2f33e8494e4fe191fe509a816c60320595bfe0d996fea6b74d6c7f05993b326658a745d7d9320d66769a0999ca0c73e8402b9062a413354473b51639f424b02785cf0b296943de7288e4b1c9e43da732ce6522c564fe09f8141327e08741128f7ea51b051495d56b78a8e5ada97ad0451efa41ac97a4e799cf23dface7d2c103ea3e84cbb55a992a21e3cad44e8f8d42412a96ac9bd27ea4bb2b5ac70b2d694de64e083c526f24b528f5c31523d539d602a8e7504d14a7eb318f7ab18b1794c625663aae2598aaeac9bf2baa4a7ad70cc0d2ad630a4a4d58c38aba156c90159df91fe) (q (ReplayFast.packedGroup 6 0x23ccd6857cd860a5f32b17d62f13796a8e3489aa2a91f1e24a4758a58efe6292c76c77f31d96a4ed4989b8a1430154aea568dad1a2702d2ccfbb0d3e480ac6cc9bf037e0a64b5e54558f325152d13c50b344d619e4de948d28ed6b4e4c6906b35a545a682797dea107420c8b49048ab47568cb93939cb4e341bc4dc5847a7563e0437395c2ae871164ba1506fa0de01ec03e9847230e69c440598670566205cc6c82b334b241bc03d807d308e4284d388e5100f2619c26296750de2202cb1f85090a0e4eac8c395a5233e0e6493399d310e6570aad2d6750de2202cb1f85090a0e4eac8c395a52df621ccb0599d32b855696405963f0a12141c40b8f4d233659d437893ab0aa25692d2cd06f01ea611ab7dd1872df5569647f8fe1219a674cb5c50a1a0de01ec03e9847230e69c4728880b30ce0acc40b995331b350740db89bf22fa03d4d035847a0de611cb6289c134e239444059867102e460cca95847938269c47c49867103e205cc2398d90e2a4282c23d06f00f226ecc2389c134e2202cc3384c52c7e207c159881705620abcad28161031e065c1a88355222a3a54d2c89bf2d7a0a5c14d9192ab4b270440b880b2c7e460c28485072756270443995a512da1bbcae155a59016207c4e0994b1376142440b95a5230a207c40b8f9b138221ccb5289bb0a1e602c14c829d137605e409e9285273a3994743904f1cc21c2c0fd580b938221ccc058f97227a49b496b9788a30b26fc8c2918134b2673cac155a593824e7cbef9a591d326aaa850d0a11381673e1b08e62b5570d841ad4f9b82fe3e6acc2d66124c5602ec058fb4a143424c8505847938269c4837807b00fa01e4c33881f10260acc4058817055e1314c2380bf06f603643858873138258fc283850932964eac8c196a5330a4aac923834935566964b2d919f339e4244ad25847a0de01e4d389867098a01ec03e82b3055e202c4e0881f32962404b1f85070a12204c40b887327565a94c239aab34b2467c4df9611102e207c405963f138269644df81b735220d24385820903f958463858435036e66149c683492cb6673c84896a712020d3c1a4926303fa3eecc5d96109f730c0c9dd5183a83a06dc8c189beb30b10d448086f1066a1d2cae188c3227a1544cc25611a996466ac23c30310261c2c21a8361308e6a048f281b9233662ec0fe5a71b4e2467c837965d00f655b403c880b30ce1314b1f85070a1201f415988172c223ee4837807d00f669c4b08919f2ada01e44059867098a58fc2838509103e205cca59aab230e69bc1a983232a620eac4df4fb99382461c7dc835134de5ae448099d3078a4eacc4d8f3f2b4226eca22917d1e9a220ca5a8fa528c2543477f9178a3331a1cd82589b9136626c462561186465fa2d38d06f2cba3e1c03d956d098a01f440982b334e2605cb3f96112d8a0d443898715086a5ff484990a31dfe26ec27c95751f76498c085833323315846837807d00f60accd3898172cfe5974b08931b00f22d145ab954320024cfca87880b30ce1314b1f85070a124e6c6fb96af1ebe2f4492598df261a304c8a19323181e30a4918990ab557142428393ab10e6143493695bb12d6259489e90b711ee239c95e95371e966aaaca5c8ed1296652ad2cc8730a0e14244a796bb11da21cc2838509129e465cb5d8fc391ce44f2c85cb57261a450c6e587130e161c5447f8ccd2146424cb928efd10e64c9c6238c1b180a658c6cd995d32164504c8393ab2afa335c906984b23f633bc5df8d3326523f0cc1f984f30aa69627afd6af20de01f403d82b334e2605cb3f965d1f0e01e44059867098a58fc283850910260654054887327561c4c38a84352ffa23fc8498eff09f24e742db85a7028a558c2a19294ad5f0accc33906f00fa01ecb2e9a71302e59fc7c3881713766364bfe544191fa53c2a6ec3510ab65c129cdd8172cfe3e1c40b918707320f244dd98d92ff969c6837965d00f655b44059867098a01e4b1f807d056669c48c38fb906a6499c1cc99d3078a0d841a8890134de141c28495fb10e64eac2ae88c725463eac44c8f430aa2466ad38c81f102e2704d38906f00fa01ec3858efd103e01e4262939b3476311cb08931b267e2d145ab95432002637c609924b17a24c348a18c0f185248c4cae8ccd2afa205cc33965d1f0e5ff4a6e8c1b2e9e641c66a91fb2a1e4c8c9928cef2652613c4dd94411a6649847d789c12ada372c15982b12d5e41bc4059867098a01e4b1f84f31f5e10d440f89c10a1a0acc40b82b10e7a1cac540908524e24ed47af828b04160d5482588a906ca252ccbf9788ad5f33846748a8112a2253c93893b5321626fc68f8291269e441414b829b30a6615499996af00fa26eca46807b2ada5974b6295e906a6063c0cb9192ad5f34fcb57597fa16e4af277ec3612fd15abe6fb89c112da54fa9cdc9c120de59747c3807d30ce207c40b84c527362a049388e7f29165ff4a6e926113763ebc0ca83d324054e6ed3889c0b62f6c5c4df579190e65a32a9fcd9b2a7d3a0e7419790a0df26f42b989bd0d0e207c8374ea18d0e3bbac1dd9d310e62512b28c5072c7d43ded419128a733239ca78578992965e2281ec5431f49619e40f9867137a15cc343906eb3ff11848a9553f9a664d9ca9f99fead9b25441b284650d1e50ac2a394152d9a4eaab26d56d06a1) (ReplayFast.packedGroup 6 0x63742619a21138225b44e0878f10ae130c43c976724da198433386030c0a252ca2496c50dde57a4c4d92f521464e0c44788910d962304c579840b4435b14d109a3b138257dc4df82c9048a0afc43287930cc2428c21887d3213168864e0896d10f25a34938894b128e1984a27c85f31365124db088f529e216eca275a3bb47626e2cd4c467335158c6ce090e7279a3d8cb185b3b84226ceaa7cd881113a514c873869929f2688427f502d937e015c1d59b16b1bb63744e08315062e5972c6ed8dd0cca19acb628879098625b44c1898900fa01ec8c3902d25721544d9090fd086a6dba95cd6c510f256aad90c96d211210bca27986b364245d4bee97d7257140b6c6e86650cd641b2c6ed6c510f2130cc6e8ecb1d9e155c03e807b230e2704351896d205a180cb2a85392cea49c48cd888b36c6444ac6ed6c510f2130c03e807b230e2704afb86a312da26fcc3682c931ba6dcc8448245085e0afca2788650a0e46949d59b70b6e721e435189c112da5a349388667086a6dbadb8c7cb2b856dbec36896d289e40ac28393ab2b861b9c7c098450baa23f4bc458dd8d4661b44e0896d1ce2215c3c798dd28925a349d595c30dda1b9c8518f81085e6114a2788f72f116db644e8a4f11316dae1bd958eb6d31a8cc365b67a05226fad90c6e736416d96983914125fd6d8e3e587c909fd6d8642f938330956d7e741965cae73027cb9c55eda5ae57b2da8db5106060c14b2e5b5d8aa23f82bbcc4352ef1542e1b0950ab6b7550ca965b57874e08bcdab5b5986c20dec1ae5b5787920e62daac1fd29aa6d52c0ed2d73039631e16d98c6b6ab07e4bf7922109c96d4e0e2921aa80f26fc1159406b6a305a4b355b4fa08a5e3acd4c5070fc266a2da6c2e7057d6d2e4c68783106269c489d55f980ae5d7cafc5575813a55d2a28d75328a16d267d793f98d461304d234f2daffa214c3a44f299e523cb430c551d9efa54749fc5b479f620d42da2da1513756c264df805336116d0e78284fd1dee3e02da0d41d038a4eac4398896b037606cbf95b3f8f321e5c9f0556786f60d52c0dd81b2acd6cf64de974d25d96cee0df81faa0c30d848305b3994ae49fab4dc7832d356cde4de898d302e4bb42b989b8aae70f44ab95b35affa423ad99c86510b60aea78fc85f351d4bce0dc9900a1e30f148784f2bb2760c5486e4f218982216c78251c1886a4702d27c0bf28d958eeb1d94d505a21a3c2359081082e4174aad565781ce4e72b3cd72f137558ee12287832c7626f43c5878927c217bc34082b709861a8c92f563b848a1e0c15b88730a8e2544b64807f0d1e6324b1d88f106c25c44b3c9536ac7758ec05f87832d92091415b83530d1e01f403d807f248e4084b2b84172cb6556c74a9a4eac771e0cb64846b0d1e0914d3d82b700fa01ec03f82bf05ce21943c4878b28c2417447f84351efa479420b959109d6466cc8c98bb2c763bf2b2bc46b210213ac3cf9657233559e63cf96c6b4f750fc347846b148e69ead3bc36134ed5c464789710a9b326e421194d8aacf48dcab389bb1f165f6c7bf50d191fa43427eec4290b9e40aa8b5c19706ee45aa7f4c4790fc21f62b31c0750056598aa8dc0f52a3558f62fd963ca56f060c95b57cf9efa1ba4be75633862e4e52bfcc85b0e165e12b01d6032ff146e6b968f7ca4fb0c2cb054f5586da0de44e54e918eba4122c4fc55b2a0149d64b79274b66309141159559137d3a7611b9470a96f467c4a794b7046e26fa7edcfbb0d564a0ad22cfaf09024a227cfdabb137139f6766939513720d949f084171d3d4316bc490c4b6476c8c7c050c5a75656eca9b8f4b21893d067dd81951e8213e2af4c4312bd21c5473e8fed082e26e273ecec91d9a51844dc50d5a0e65df486a51bba2f646eab42c9bf04566c2a86acfbb2d8626eabc7c96d2d1a297c93855e99d963b34a7d597f9cee642e8828d4ea463490c4dc5143845653f2789d27b08ee3c4c2804f5f80ae048cc1983ab24d94b4e02d92d2ad5f039cd3e59f3938267cc8d3531f93820c0498f539bb3a60f14a1359ab8d3a44ca83ad9d312ea41d44dd5ac3b58666aabdec3d12f795436d5d89b89e7f0c3c1a8506d886a23fc82957dfafbe0a4c4dd8faf0d3e41b2c4dc8fb339d5ad642d96b4ac231e2c8ea558393820c2cc3259cf90c6434296bd7ef09d539861749258b1d30ee4c744e8790621184d394e6588b611bc930580b9376396c72980e7236d64f6ac4993caa5b54b44dc59c7b38e2702b52d6e9283a07d28c2c4a910ae436abeccf131e126bc2a08cf7d085e5042981d33f177e400ab95d72b137166ce12c99b2a32b3a648ca5a37b46e2702cc3d98726053a7e74f89b8b56f6adc4dc5a6b9f9e69aaac3c0ed2b0d68d61859a349fe33fc4bec56639c96598ab8fcecb2e3d3a2e7f88e8aa5674acc4de5a679dbe699ad46ced135196ca63439b28b6176c2c4df52559ee24952c5bd8b713714a2e301928ab5d303ecd7453bf90ea4efabfcc8752ff169d6d3a89bcb5676acc4de56fb894e68ead67dacf13794fe62bf93f8b3e367c44de59ebb3d62702cfad9f513816846d0889c0a17742ec4e059e5b3ca2702808d011137d637647e98dcb05b3b74c1657b1af6226faad2c313020655d2877c9c121de4b3ab3ac9c124ea29ec93450fda1fa2702816c57d205947ae12391eab5a3)))) (q (q (ReplayFast.packedGroup 6 0x26eab09c7792c256dce5ec9956b4735bdcd1c8f7ca2270b44bda59f7906212bccfb56cd938208dc8d35835a10a3facc0752ff90f20c2cae15393a72626f2b1bc901368d5e0e02b812733ce5e0a738c8731ce15e4e1db9a7c9f273e04821876f2fd55d3e0269292b057504cc154f2f9e4a3cbc78b50e5a3364392d8ac18f032e272a951c87910e65682909c87524253d26c0b85fb24c5471e16d9830a0bf039c0be9264b69726f43519132ad0f27049bf9022a9c7173c95355db984e30f29cdc69b0d6227327dfc6ab1f7d3d967b289c127360c5c18a965ca7373d944e0939b02ce130caed9b63048226ec96786a30ab6538cce995692a424eac78b88b3278210cc37289b92a0315cca8055db82ce67947b2cf652d8a576c4808f652d0e5b140b498af3696576c1b993f509861a8c21a8f0509fa01f49cd86f136a2059c82f855d28a2471c7a38f431e9269bcd3895cf25463f3cd8a93f50d46130c540974f137251bc3438931124e19ead8ac89d129e6c544df55db82d20d4282fd3f502d25b1421a86a320be0d42da5c1691eca5b148528faf086a1a8c0b3816308f626ec77083d123a642cc84289b89ecb3d94261939b086a1a8c53695691e0a57ec2a886e523393d96da884c30d4655a49cd816702c625bc45c89bb214a10d43728faf09fa5a847828f811eca26e2b43c6eb273560c64a79830aa7f483c4dc5aeba7c26baadb7d18734293d962a193ab0a1a626c439953d33a64a1c0a292950bba4384bc4898332963d9444d5169845645a2ad1c9bf045e0eacaea4f73a30e50e2756d6c5315d5d06bcc994e9f7b30148a09304b11b3b54c4653cbb1924f2c7c058dd88de3df29cdc4c302c6059c9cd98dca18f0b9c86389bf04563ef415f82cb2e4d431e4a7991913716d7ed90816336bd4e6e351956910f223fc8528faf27360cb4198830b3186480c86389c0a73710d478293ab11fe4e6c461588d9dae6232c96c785325943162a989baa7d743844e689471289434643c89010656231abaed19b23a6436ad34d3ab34d14ae6c6c98d4b3930bb44e55a5989fa14047d79a58b6bf5ac4daf539b8ab626ec78284f92756474cce995c2ac130f14b0450f1a1e22702c6ec16731ba270447f824127356376c6e99c911fe4ae40b4835131ba23fc0b381632e9a4294b72975ca57343340b49a6f2e9a26e447f9b5110e6130c95c86a321a210d43a58f0527d6431427e575d9f5e4b92ae7cfab2b9e2a0444c50cd91a2154486657f790e61b5c7e497f71f565d729cdc9c12b424b3c4dd855b273567260b3816931ba0d44480837133925d0475696eb35ee05a44dc84c320de57ac7b986a32df6428c3cb9629233660a2756c16906a26d4443989b912025d341a9836502ce130c4df9a1331021a8cc5e84351e095d064dd816736c567262ad942733a625bc9678241138165169d59945339168b6d1689c0b1bb50e4c6e574f80f601f4ba7965ca18f25bc34f99f911915d3e0db9a6aa3571a7cc1258dd80f205a426198dd2356516c7ff890106a167e646799f8a35763740b389c104824b3c0b483511202156c9cd58dd82ce26ecdb198dd06e60db41bc890113766d440b4816702c6130c43989b934de0d4c1b191ab2e9e26e434388731dae3b6c46890c70a866b34d5890cd118e5fbca9b89bf283a1574ba08911121a0b2411581fb2d7a3ab4ad1574fa5725d3c283850f2336558ca9898410aba26fcce9939d32be0b24b93993f1f6a6dbaba7cb452b124c6c99f950f2a862d5c80098df18264c8cab58c1b177e54b4ba7900f264a058c0b39b5136426374480837306f20db40b49a6f06a60d8c8d58ccd2afa3384676932913721a1c43989bb1b9634cc26192b922824fdc8f78d03309e54fc8f78d031376450443999cf22e236ac60d8ce11a66366cb439b4b108620ec6ad95db13760f241208399073e61347c99b0d21ce5e4aaedcdf725f6576c6748d1d19aa58dc97f8547306954feb1f9a3d137e347c8829a1530a64ccc6fb8d3f2a7e653c6748cd525fe4024b668c04b6c7408c4e05b6f85c24a62d1ed3cd2a615a1e8a088731a66366c4df8d1f220a4cccd0a8df730a634fc6a9953f267a653ccd28ce92cce33546ad92ff131a20248049687180946ae4dc868710e6108c86391ab20f610ac43989bb0a0e466cab19531279261042ae89bf20de674ccaf939d045668f28d5d24f0e3e1c6c3a958dd82d20d42cfcc8d1311d3ffe4398ffeb6436c84cfc896d31ba46ac0b4955f308261c2748c42b1d2167e6c6e945b33f16c86bbd89bb138263740b39022a57310acd1d874b0cc619647798ef92aad68ee76c842b36861d2acfcd77b33f227044dd98dd02ce408ab32d24b13715f7637397d72fba3f1acfcc16931ba0d44480974d33f26374bbd81692e9a0d4448089bb02ce058c42f86a3214a59941e891d2b3f325b4439998333f15e3ebc789c09ddb3bb43a9584190e6660ac57c37106a15d9e4328857334146aec6e816934de4662946c9b9084649fadb0c1b533893dce1a983652331520e2a69482a89f05a4a1c83511202686c9e05199a33226e2c6ed8dd062a0c5cb2e5a2186ca3e92b01cf7d22be580ac6ed8dd10f2059c0b184c313826884334866513062624b6289c112da217ca2794491eea3dcc466894736c2547c93b855d0b76533c27c89bb1f5e1f1494691aab443) (ReplayFast.packedGroup 6 0x588cca752d382820a749694feb8e161e5c9df5091931a6262927c9c10482469ad44ce4d1c8e405c7ea4f57938217a4b1d9558a58b156c7f056879ca2392472689c1230e5a1a7b8c3ab1eeb0c2c1cc5855b29e6154c10934ea05b26fc816993aaecb15f4bb24f77897611ecd2358878c02621a7bccf791eee3dd47b885cd2e7e4b12bd7c9752f5d4a064b69b00b6736ce49404f0d8a7a56ec3678f7ca9bb219442d82beb6b302fcdac50b986165822adfc4b52b7d5a2e4e0905915065a2ab38d0451381669e30186a32dc1582607a9608b44b228cd12563180ae46427cad09324e153cea7984e89eb323bcd665b718f9e6dc2877d9d312da43baa33c36513721a3ca334f498c8e05144dd5609845e5822c8fc2510efa499ad1bcdcb138203b46fc903f334a0c04d1b559f8662480ac9ec8cb242d624e47d86a71316624a8c7c9bb078e463a816c2db2059546ea8d89bcb1bf10a4953514b886a452a96ac9bd21464b52ab0cbd124966dca863dae132b9670642899c09e173c2c8d150018a1a2144280577d9376039c0a29282aae355c4bbe54939e9a524ca5a58e5a83a63928fbc8f12351513e3f0927a9ccb1e64732594b9ca6396c7365b7da1465beac67c169319e0d441b5837736fa5c241a9836532961a8cda88f6510ca059c0b189b90ae63f747e68363289e21cc8fb900109ea141c287919b306a54c4863813d028626fc1578fb52ac1400603c8b452b124c6c99f8b572a864004c6f8c13329664f460796bf2a1e4c8c7b2815f02ce6d44d909b7d319e1a8c0b4835306ca5c244dc85732b3e3334993924b17a22efcc8f9993201e55f4994944f10e647dc7a48c1b1eb233548fd984f06c60d441b583771b9634cc0b184c31f2a1d147b24f95b06a16f4a5985032e4e474c7ca99d3079237dc3a0885b10c66104ae18d5b317a58c4cd34f49b6fa513c43986a3137215ccca58fdd319e05a4b84807902be3d940b184c30ab625bc7a496712d9642e4afd94dd1ed6260c27a92c31e1a439c7ab963ea89f26e42b98687319e05a4b84994b0d4601e4da88f6502ce130c4e0961f36c668b4120919f137626fc967855b3436483cb658fd333a613d4a9092dd289e6a247be559f9f9a2194acf8423249e424427a919b1f423facbfb9b631375652ec679438a143413c8508f7ea397467c4a8961eb4ff64f480458cfb19e270418a83172cb9669e6cd99a6a9ff674c8d34f59968a550cdb258cf89866d4443c98cf12023d64a7f80792dd626fc4dc894f357664642b986a31f9a62f4d3f8417214641348e58f7ca9ff26e4a7f898d2df553fe4dc8f592146633c4809b7d06f601e433386611f9a21e432d898d1eca105c21794ff0b8220142e8994b21ae439489e97beb34f26fc68f9105334d3d667ac885b1ec93d66c67837b137215cc480887936a23d9426196eb2d9201ec03e89bf230e253cc8c86d10f1251bc87e86a32b763d647b688a91f9a62f42e290b934fe1634b185b8390f2674c1c490fcb19f01ecc679b831d325972c67d8cf10f205a40af816336be0c5c93a8e81319e6e0c7b2816902ce058c4dd939d354e0d541af8363027a050cdbf885b2dd56dfe4df9b7f13761e0cc3d9b491d056dfec26827b04fa3a0a93acf4924e96d7e4a789bf2dd6216c7b258cfb7063a6443c8f6510ca263403e965d230e3e1cc6799d312de6d7c13e82bf29aa05a4be980790cba19acda884c335ee6dfc4df58cf82d25f4c03c866936a2130cd7b89bf1372253ca5e9881359a633cd3f5b839eca21940b49b5109866e0cbef826b370a01e4a60866b0cba0afc1aa94d537015306a609b853706057c0b481631e920e24ce98879235a5bac4df5b85b706674ca60815f02d2058c7a4838910f2263493888111ec95f7ea609b830712057c0b481631e923d944329b213662156cbef54c1b7060e24ce988791eca2194d9089bb13d25304dc1826b370a01e47b2886502d26d4426199cf0cd6197415f835529aa6e02ce7db8304d66e141c499d310f2673cb7589bea9830a4c122822b298243f2dc0db8135ee26face7c07936fa3d943a198410e82231c468919b10a2673cce08865098646b48cb92dd0c06556c20982bf25d64eaadc2cf65131a204440388132275514e4dd8e55027e514cbe45b83b7061a1c4dc5b839eca6e0cdc281692fa56e164a7807d370a21e47b28865098668f4a6a883134c968f62618079347a63244dc5a3d80f2130cda89a3d13716e0e4df885b2dd5514e742812904b604aa8add0e722b5699615f824504823f3cadc91e71f0e6d7c30286610cce3ebc3a287390a0661fc26b98f8a79b210436d93cd34ca514c7c05b8590f26d440b486690cca19ac32e898300f201f48c3835506ca6e147c39b83129e62040b4835506ca6d44261950d13723a7cdbf84171076556ca5e843527b96e160b4898d06aa0d9403e80791eca19743359b5110ca130c7e782bf29aa6dfcdc1c98d2dd626fadc0c36536ff26e4d5b9a3cb6fb5b140b4837106a16dee4dc84172aad6de637788ff2e914e164df823d27094cae16697b4a6534ca4995982119d95f1e37797c6b6ef10d447f857d36ea4fd2bb9d773086a23fc96a9b7590b61bacbfe8748adcb23fcb72536b90ca216c1209228a61f5624987514b90be1412d33c68308d6258cd3352558eb61d6492a914b26d5469607a80ed3402)) (q (ReplayFast.packedGroup 6 0x638e7c093ab31c55abe93a817d256e5abcd5f901303824f5c01695acb4cb1b5cbf04f9592de3e529a9d9a32f36641c955d14129354dde1669376a2d32d5caa1930c9caf0b9c72b81cf22d160f642688291049521e4779486b203685418b8f89058259748a789b8b2c7253c8a995b8ac9326fc4b192ac9ffb0dccd7d51338d0e44ca8f8d5790d0e47c2ba8c8732b054c7691f94b4a4fb46acab552bba5761fb43f48f809ee30f1c0768f70a9b31a3ca6c599da61e646a9a7cf4925295bd625796f4a9373064c8d5721828a150cb9052378aa25df494a5379b4de0cacbe9579591a2176cbca5155937a13048aa511d93965c9c88e4e939376306c8a08c233321583666699ed30a647bc6748ea52fb63354c91960caeef216cbbb577989825de27facff532ae6144b8d99eea88751e45ec98512ac22f04cf757c1af8226fad2bc9b9177e492cd2b57c18db6258cbe09442a18f3fdc8634ee3a00a46ac991956b1dc5460e725941d23063a4c8be919f26f14fae43993eab0a73414c2959d59a0a6752c27cd05309d4ca668199d4ad535aa49945007ad5233baabed57d2651652eabe8ceea01f30ec80759079876641a981d3031825543e981950ea67f4cfc60851aba67e304a802d33f2a1d54b6a969004a01354b4804500baa5a303aac4d58920154c6eac4931a9feb3fd4805519586ca24041ad589f8ae6627adb2d40534f1428685089bea79713049e54ff19fe26d9274bce9723293c8e76d8f22b39f0c5cce75571aae226f2bb2c5eb2ec9669e2bc99a6b69f6d3c4e04f0d9e1a5be2dbaced336e968ee76b9a3aaba357448d557cfaffa5f3a743c4bb1d0d60e6c1c89bc9e573cac4e05411adee5042cc3cff1330d489e91389bca9432204a504e999d3226f2bc8d7911381408e81189c0a0bf417c4de4e599cb2652a732c4bb1cc939c673889c0b5fb6bf44e05b19b6322702abac0e92ae9575e4af95d6b6630904d9857b7af6e2702b4dd69b13816c06d8089c0ab0f0becac35a8d9d9a6a32bc5d78b13814c264e083c9020a09248d358878f16621a97ecfbb1f5e140a9b7c47b0bf24dbaa41c87729054efe38493beb41b1decd0651fb9e0a51429b1c9bf2a123edc9b18f7cb57321ccd5c571f97b23a94cab5a4daab66932863d323218d3b8ecae8ee2a18f431c7715a9393726a4c99f958926356a4ea879a932e3e47ec97e932726124bf48038c472e3e429c91b530998324c24a4d51fba3f64c9caed934f18256a4e6089323264e6b845ab8ff5177e6a4aa3ccff526354d3e9a789baa6132d5c7fa8bbf352548de2b996e4a5fb5c7c97e9237269f429cab0931b16ae3fd2b8fcc45200e47ec4de8c050bc64d8434e969f09865462aedc9bb18364504aed4ecf8bc63b3c2bc853b2e3d6e1631e99a8a3f7306c4dd950f22824c82cc9d33f25fb543c6099322a937304c613949aa46f30644dd950f26424c8c91b8c0518216ce6d9c89b89cfb15f473e52278afa489ab3cd8071b3539f6351906cb6b761547528fa2a5670da4c265153a2a626e42b88937126626e48a991170aae454eaad9153256610c43c489b9199a372c3c59b5b0f121e0c95996c9239e556c4dc84171f06248c4998a790f16091405f97d12252646473e918700f6423cc5490872cf2451484087a51e4559e6c54919b239e139273ec0bf2fa203d4b6484171cfa4e54a1d9a6f06c60d7c1bc9acd23364b74b53926303226972dadd46136b669dcc0389012cf16d6e5df9003267e543c3c1877d2d922d14ac49a9318264c8c5ab89b936b6303cb5f9327125a24dcb7d8c4732ba55f49948bd12a86492c97e9993320e33548fd984f370a3384674878b0f12518407a8d5b1a66366cb1d8c0533b24d3cb1199d51a7e4ce4b238d3326ce599caec924b17a25b948b888ff1376306c9a191e522820f249849479333a39dc6d58d9f24fa36d468e8dc326aa4c4c8878fb3322a482c6e0935d26b24c74ba8916eb4bb6134ca8c3b932a14ace4dc8937125a1e2c3c489bd27c24aca8a9d55b0f12473c8a95301a60269728a9d24313716e163c19b850f060b9c12299e9048a1e0c4dc8937125a1e2c3c4915333ae01ec03e8ffd2c924bcc77e4ffd9b361e0c3be892d0f1626e43c4893722a65bac68e8bbf20064cfc1228ffd3526304c5a2954316ae54b460796bf2a1e4c8cceb98cf188e657499282e7057e01ec03e963b32c6641cb54932921f248e46ad8d331b963dcc8c3990117a23334a30924b33b23354906985523f6675469f93392c8e60f40eb837128ea59340f592aab07b10d45e88d9b1b5645c447f96cb333a60f49a95901a30e07b40f899012ada0d4ab25c2412c956e065109b81248d68f647f964eb5d33934d7454a18aae56aa775d0530aae171477594a0a5d7155c88c4f798d2e3de2ce7c3150716444aabfc8ff2e7a3f347c05a5db4ba55fadc0c1c52bfd53061c582b6b70b0904a61525986f24962b6fd3572dbd627e47f869d313d683e47f9a0eafbf42144dc4e83a91e3df29add35b322961ee7dd819527f56dfe4df822b31b13a064df894f0da25242971c78325c549d672d8e5302fa45dc02880e7247567c64de93f533e16d7e260898d2d696a36769908935193a662609b4a9edb258c909526fa4de292c92f590b9a3e26fc9ab990a9ddb3bb43a450d7937a129ca9c57f79376178c34f9428ac47) (q (ReplayFast.packedGroup 6 0x62f48a48f4d150641144a689491f3a10bcc70524d85a249329b1d05d137e25549b190cf1f423e2474f5365a6ca6a42926c36123da01e4db28352aa975eecc8998cf05ce552ca02924caa970d841a991ed86060c14b2e91ed29ce644c4df956d2a965ab4808912d29aa5eecab2830135be039ccaa9913137e0c0c182965d23da539cab692472a965ab4bdd83012aca540c89690110d4615ccd6f80e71f2260348bb815b086a60d2caadb89228e0b5416393af02fa065c91d99552e4d451e25396c6b5bf26fc4aa94690cda1a04a6a89bf08d63d348a29b88a0230c0c8f694e72ada644c4df83052cba491caa596ad225a5354bdd9565060237dc17c836105ce40447dd818f032e2d5cd6f914731b610d4c8989bf2a960c0c182965d23da539cab6910d010a5354b538361248e540cb56912d1d7640447dd818f032e280c17397bb05f20c046fb956516ae21e4d6f91471f2256049a39a972fde42042309177058a3e0c89f90851efa15742ad94b10e7242647d79289077e5a0488a5a97a2ee4a440fc84372a5242141df83af0aba156c9ea9a9702494d1e4df956d221a0214b538f830846420423081f3252210dc89f948f1ef96b7e21a94caa28f443404296a7225a34744df914723362f44a2194792356492c8868085168a550c98699232d7e543c9918c4732ba4c9475d96a70b9e10a4d6f841d254e16fc23590e50432156c6028dcb06aa356c67a8c1b22824d4c1b5991b2fe62efcb54987519ae43e4803923333da653c99a8d271a82354cb338fa9268e60fc3ae8ccca28f3e048a396c72fde4a4421b913f1d02473a808c303060a59748f694e72ada4362d6fd6a7010a107484056ad832a6aec86c554bb49e5eecc898303060a59744df956523da539cab692472a06423c896954b10f20be4b56905135be26fc7c886d520223baad6fdadf0ae605f48865adf884612a44df882d35be3eec9d75adf9f9a62f48cd9ade9dd7039c0be980cad5b26fc4168f8320a212a4073976b2d8e6e1c23096ad291e5182b56cfcd317a5ab47759b8d129a26044799576ad5b457ca588f7caa970c0c182965d211e47b4a7392472ada644c4df83612a9615cc88683552d5a20c418183052cba423c25491ed29ce491ca8197bb322626fcab2836101ce05fc0bc9551137e084499795812d0555460fe81c12b01552e21a80e72f76644c4df887906060c14b2e91ed29ce55b4923908f106244b4b6595031f0655941b09b87227e552c92383032ada5544afa82072229552e82884a92d8e62f47c895812cb607f4840943d042a084c230980d1efa45dc0bf94b1306a204cd8a93f1077e60aa997c21522ee0ddc99783bf075e049404f831b1efe552c83356adaaa2081cafa5581863e0c74ac09ac6a3db644c4df8303060a59748f6908f10620c14181965d23da69e47e79b651f420d84b5696a702fa420421197ef03ee4a441039114ad5b0c0c182965d23da6d9484780e72f764434b5696fb06060c14b2e91ed36ca4f948969703221a15cc7e6908f0982039c0bb8197322626fc43c830120b269e47e78f831f425eecab282f906c2196c85192af27966e24a598303060a5974d3c802b1f9d52ce9488437205652cc78285d110ba5abc4df9ad1247e44d2b57d6af063a07d282cc11b20b244328f6c0e71f42535404182e706060c14b2e91ed056a12a4b1f9913137e5b1cdc797bb2aca0be443c88ff22923e84a6a808305ce0c0c182965d23da0ad4254963f0a1a142c2849913137e5b1cdc781951f765eecab282f910f25a9c0ac810d210244b4bf791c9137e4a4421b94cb1f02253c7a651c9a48e01748e4919b086a532a8a4c50d0a1606540cb818f1f7653544df91491f6255b4c5e805d1e9a5f5c8e4894d028644f47cb96d2a2935ab488696fb255e6e228e4c9bf1e9a4724beb894d33a625bc4b591492d464a228f6db8f16ae51e40ca8bd1288646ac9258083168a550c98699232d7e543c9918197031e3eeca6a8fa12f76644c4df8303060a5974ab283011bee0be46d58d1d06c20ab4a028fcf1ab6414489695032102107421197ef058a47b4c8b8ccd252248e41679327086e4214a65855d0ab6306c61191411d2655f487c911d1f4226fc4aa958102363d34928910ca23b3014c8d99b919aa401ccf69335223a056c5df8c47260260fc9199623335a663c6a98d4f2cce39dc7d496ab268236cc98b894f30fa633288ed11d06d64452caac36b2229447688e89cb2e4e27cc18d83bf32a96e3e04182e706060c14b2e94d51f425eecc8989bf2aca0be443c9b2d371e53547d0965d365a4204bf78243280a3f3c94f907302ee4a443518573086e44b40869834b71f0ad425496c709ce4934a3b907324ca3ec4ab6805d371e5f5cce9896f021a4a1adc7d19b2afe28dc47f91e4a49b0ad44df9565249a5beccd3860535c54abe7a6890f2faf5f5c7a792aeb227644cb4b83052f59644e1b09697322655b41a95b8d92ca25ac21184a921ca57bc285850d227a42dc8a488e922996e2e1bd9adcb7131a8c2b998bcb70f3eec3519072a7bb0f241208290af7727041e497baaa07031ca815aab85f20dc4d554e9fa9ce55b2b8dd9232a0e402ac28c7831382454c12290f0b2af151c4af88ed2e254636c9f918cab135624cab98512e364c3aad6d19f12a2469a9ebd54d30556afece983c7118d) (ReplayFast.packedGroup 6 0x4e5ca0b89bf05923f6c7c486eb10fe4b947698ecd20d64e5ca0b96cb13765b544b789bf046e0b2438996291da24bd4b5e9b0f1f424bc4253898d1d1e690c4448947129658647668ed11da64bd4b6589bb20d63e24375887f25ca1c4cb149397137e25bca0b823705925af4d878fa125e2690c44484a71e722404d7d91292cba2304160855310ca698a79cd0b91e715866b0c988b11ea44a479c588bb11620ac9f552f1937a12a47cd885b21720a6c14f829725e2496c4de52f19dda6224c55986923364bc452092b0adab25bc4df8237059217ec4de80bf1f365af4254885b05360a5c85c96d524b72404a0f9afb06be5974a3190d8adab5b54c5556cba72e26fc9728f892d9608dc9728f891d9a3b4cc0b925b21461c4c8519901218641ac4c694d522756406c80886505ce65b292dd477137a597418b9a14ad975b2c4c6925b1da25dca92dcf8925ca3b4c766906b282e4e5c4df82c92d9608dc0ca810110b63d9416096ef05d23e6c0bc96bd1f6a0db41af9652ad9726f405f9a2b062e68527edd38535053f9605f89bca5cb4b944de84a71fca23fc43f84351fb61a8cb65974d213616f481588af24b6246c4dc85870b16526444d525b91fe26f435184352e9a16f4457902b094e426c43f925b122e26e42c3858b2932226a854c2d12f695b2e97289bd01da26ec47f84352e9a5b2a972c8ff086a3f6c9729817020242a44dd8a410ab65f7a972cfe506164b948a9960b137d4b9647f843525ca3b4447f843536ea3f94185918f032e063c75b886510be614c120964b27ba0a2c75a8335056a53740b082c523260d7275bd18f031e065c7dd8ed111fe10d4dba8fe510fe65b479a89b9210a15742ad88af21323ebc944830b0482592c8cf8eb72b7669dc1d092b2a5cb26ec2ad86ab210a26e27edc3c51fc9463e21a8fe506163e248c78faf30a6592c02e964d2ada0cdc84c90a51fb6043c931518f91fe10d4c61918f0d5642144dc518fb1863b4447f843536ea3f94185887f1f12480c8c792e5014e0ce4b2e82412c96467c73d8fe506163b4447f843536ea21fc3758ed33466217c79a9b35368e1d2ccd8835b29aa170c4dc8ef9137e23c41b0894f1d025814ad94e7b851639ec147886532da3cd4cd8835b2f5651bc4df83652b6d614e1858f8930a6090402e94b72ada67f4a6e95a505923eac4df9a6f242556deadb889ca15725bc85558539f1267f4062966aa2bb26f42f7969e9fcb3f944df86d111fe3b34375915d10fe614c37588ff219a3b4421a9b75119e5c2cb6489bd094e1a8cc4d974d31c2670484d570b84822d144678fe5137e454c76888ff086a6dd4b859755199a5b7c43282bf29aa5c6ab6fc8cf0dd623fc86684352dbe3f944df894f22a61b44a3786eb11fe10d43a58f5b168a232c467970b2eaa33348668ecd22ba3e24080971b3152210c255990b119e466c255807b1eca4f9c86d956d1f7616ac88492632d4e6adac85d90b1e664382b6fd9551379614ed5f80ed293257044dc571b96ae51e4a2191ab0dd66b7cab58c1b2a862f44986971b18462efc4dc924b260e403c6708ecd11fe45747f89a231a3a335467498532a1e4c8c99396a921f226fc6e586d1219a45c4768843536ea356c740996f3712311cbc68ff119aa33a46d58c051f7a4504b118d271a824ce4c7393572dbe635c6aa8fe31cee3ea4b558da1268264aa7f2c8ff2e161bac7669a1522b945f62d59554aeab1bac47f8ecd22ba523cd0a89beae175c2c76888ff086a6dd41c6838907160c5c180991b0dd66b7c4dd90cd10fe3e247668ed330ba0ad487a9755056e26fc3a594d5129e454c36895cd292245f4a748f5b1f423e0474f8f8b1df26e1c2df90cb0aba3ebc7ef9289090e26e48bb8fe52b760a9446687feb2373e24b2e9755a29e26e2c39d15330fd5c2e76888ff086a6dd437590cd22e20c5c43f8f890f2625b4d19912b10be660c79a8dcb2e165974caa89bcae172f44a878b5728f2510c8d5932306026b7cab58ccd264e5c2c6ad8c1b1376366c1c58dab19c266c415b89bf1a3a0b4c168894f246a513c5a2917d32de61ccbc69871261a5d549968c05188e646c9a990f922823a4c5df97f319aa688cc1f920d2c1a6d6c99a8d272c8e3504b6f93411aa63f8c73b95d91b3e64aacaac6a331c164ae6d9974732556b7e4b792c4b2171bac7f056dfadbe642abcbc2312f2d44b68219a54a023215c26096ad8d3e5c029d0d3a113816a46a119518a3f710d48fd9594b1c3129c8ce588590826212899d13313796bb6d2f954b309d578eb7d89b8a5f35624ab08bc0ae0b492ccf7991aa8872f44a215149b3da614caa5d82119d1644eb318f7ab2ef0d84bf595e526d265da926c90106b53e3e02e82311f1d47b68f689b8af77016c1df8149250d67ee4df878b33f547b61b091ed2f760d4a8f1c18f02f2498abddd1ed2f765014062965d03a2478abddd7bb06d64934c8957bb86c247b41ad524d879e065c1bb8e60b2270b9ca0282b536ca644c4df924d313a5eecab280e72a960d848f69149280a47b40e891e2a29355b47c294e71f4245240ac8179021a04641ad9705208a12cc97c570580ba5b4c1df98c3250e25bcb82833f2bc66bb28a4d56d29ce3e847c282e7280a0ad4db289bf313a039cdc58fb124ca12a4b1f96c706b614347dd89bf313a5594073890106e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48a2940c9c110e64a0299ccd3321f24ce4752991aa6735f0cb678cd51a7e33a499c92fab2c367b4d2d96ceb34b2efcac4592fb25e4e5c7be502d937e03e480a902cb3c3483ccf055d7906a575aa35d6671bf251aaa66c9b90a8e1a0421b93712fa20b444b185e3241e10ac218869f211e130c03993bd230e69bc7b694031efa118c30c5a69b122519434f85e32fee4edcd34847b29994bee6cd8dab25f6591c67a8cf7334a08a4cb052e188c64b848129920b6af6d5c9ca59cf87760e62b19d4c509fd5da64e0896d2ed1397e4e0887321124a0277cc2cd284669e29d2d8551a4d3a6e7748f80a2c71c8c8b152b98bde2702b2bd0250aba595abb8c9c10bde59ba87bd65d211d646e60d991b13755c5ec6799d6b64b5194d925b57a1a20d52c2cc9630da256eacf0d06b12a26782a7cc9bf1ef65634d74804f04ee568a773c5ef131a56a2c58d9231d253dbe7b798b0a2c726fc39082c9038a458c2715b25a3c23e02ca7d94f33a96db6db6919f36493a06d118e80ad9f3354b67514993763334be191492b2e3352c8dd9233235668ec9199a2aa5f26e49f0952e9dd33ba477356cfa00e452279ed04524a551c6a38942b27294876185921cb0e769bca0152cd93820f1418592cca4171514b7c4ee79dce13aad8cc9c110e66c62c8ad9151b96482a972c9bf038a0e9c96055e3988e633c62251b5b3a645ec8da57d9999a3a94c1f53d3876e4f4ad36c6a32b2947c67658ecd23e1658e439996334d953067a694951f0146b68d69153128965ce4dd8c1b228265ca740d23933d96a568a09a94b237308cacbd1412f353cd6c7387fd2f313b4e91a8d331a75561602b9584a50f3eec34e9286aa530acc6ad594b99aa652abddc9bb20265eeca945155931a45529bbd377137d50ce26182b6a5ef39249bf92f69fb73f6ca1983171da626fc8a983011e6a565cc8d89bf29aa3a049d595c11371646ec8d94c09da750cc1c58fdb1da61c2416482bf086a5f62769ced31e6a21fc37592bf125a24dcaf15433a86626ec9729873342a26fa972ced33136129c79a9597286626ec7ed92e510fe3cf49ca836506c226e4b67894f2a62685474094d504820afc432946f108620ec78494f8ad9f1c247ed89bf046e0b24b6782be9da750cc4dd8fdb25ca3e247668ed11da626f4c2c80bf02020c5c97b8fab36ae1c24d37939506c254d44df82372d9e0b2415f5b579f124b94a1989bb30b23cd443f86eb30e64afc4df891936ad3cd67ed86d1137e08dc16482bf1e6a2194cb656cf886a5f62906ccd724196d5ea1989bb25ca0c5c05d810325ee6d5c7d59a6f2e255f66432943313764b9443f86eb1d9a3b4476997d9062e02ec08192f72d9e3eac3a48f3534de5f44a9a8895137e467c11b90aeafb350cc4dd92e51f126164bec8f8925ca50cc4dd985910ca565c7ed86eb046e0b247ea971711fe1d2c3a48f3513725f44253886510fe3e2487b97712b824eac8a3884310764fa2bb8d77113766ca425388651e063c1428392d71f766bc407683c905c20ba495c8faf0452504c74d93a503ed5dc69d588c7122256eabecc9bf22a61b444a7946f10ca5f6497297d10da2565c9d595c1137143de4dd90f70ae602b41e39ad92ee1565e47f9596ad9f2404d7d57179f12508cb8b5859937a02fcd1555978a12565c20e89b8ab2f565c4df943313764b94c2c84a713724b947ed943313765b3cacb89bf1df21bac72f963308561d2ac2cc9bd02026162b19c865048248a277cc94f2fa23cd479e887f0e4e1dac3b38ef92c660d9444e89b9119a03b4c2c99cf2e7e26244b592730cae2512ce7c5732aad397ed9492dcac6721fc3758f892c664e541c6838b061642a472f9859b0b251da72fc4a731364b7433f8e5eab2f5b3c79a943313763f6c972887f0dd63e2411b82c91faa0afc21588650e961dac3b38ef31dee565cce783652c664e54854965d061626f425596a13136397c96e59cf929e5f4443f8f891d9a3b447699535113a3eac076823705920afc4328fd530b2129c9f4868b25ba4cacce792f6ab2f1bac7ed96cf046e1c2416482bf10ca10ac3a58ef90ede3bdc7798fd525ca3cf47c5943313763e24acb8365346a03b49bd80ed13720b24733807b270a26f40df9b391f56151c1d59ac6a6f76a0c9bd89bb01da26e4375842b0e963be477987670ed63e2c43f84a7313668ec7dd86990d0e456caab89831296197cc1d92b8a6f768aca9983172d4e4dec7d5927e9cbf1a2c8ad5859937a5d5ca99807f30b1565e11b82c9057e21947ea89bb2c664e54acb95e52cba0e141c683891cbe26f48c384ab1cce39a4d2c95d52826029473c56cf9fb61bac776886530e626fc11b96ce9e6f3eec34f9072a86750cc8a989bf048a24dc79b8919125a25bc7ed92e510fe1bacc2e82c9057e21949d396331ffa26e29d3cf892cba26f425393a72a7150ce37592e5286626f405f912935bd50ce4b78fdb25ca21fc3758f89094e50cc2fd84a71fb64b9411b82c933620afc34f88651eca54e47d8925f0d0e26e2a19c9bf0da2658c4a7898913066be4a199a9128de26e44a786872b82232c8ba93f325ba48fc9ef869527b550ceb1989b91ffb0c5cd7c97111f5602ec7fe80f911fe50caa9cc9b9094e1a7ccfc896f10fe1baca9c891735f244a4add88c10d96154cc474fdba5ca3e247668ed320d6) (ReplayFast.packedGroup 6 0x5a2c18088792b7a25acd4389b8a7334ef49cc822b25c14e66750973b13716a1e25a898d0a8e1a04ade91af350e6a8c4b29398a5c34b847ea4ea193823a844dd83c9277a04040ca80bf21060c5418b965d249e04740bb4ea1a77a420c4e08317062a3a84b2e82411372151c34f84a71faa6d9cc514ea19382420c4dc920f06024ef421a8315062e21e4260869f1d4246249f393bd21060c5418b91890602151c34080bf086a21e4d5d9b6b322626fc9a6824902125d3c02697f71f5e140ca0a919f32ea56b29f3c85b304a585c79084fd20923ebc9f38ef72df2151c3408963323264bcd058f8301ea3e847bd901d25255be64df822f2df2467c07a920b21fe270418a831723121a7c18085470bc621e411782db29f2467c4b19b092d3203d4ba791a7230e674c015940f03ee3d2c79756f98a8e5be4a7c4ea18d3e13044e090831372483c18085e3086a21e475089bf3252216cb7390c3304a5a84cfc988d09fa525c824850d22b669a2797c365113153e62a38681138250acadd91db283a682caff87b529f165d613b95d4a2b723d48ad85471136476c4769975281d64a64dc908313824ef418088791d42633cd6389be9d4312d42a3868112c66464418846b1d42682a905d043241664a4ad699d31e5d482e9d5920b20854c263a58a730e9d420e9de908300f2546498489b93376429c4dd59bb931a1a04cdd857b33c1420e9de80bf137269bc984887312a217bc2a38681210651c4adc89bf137611ac0ca80e7204a4e742ae91190bde529423586812a2e55e4a9791d71e0e54c4a0a92c2ab7326e498485ef0a8e51c44df94a52c764ef405f887312a21a04841863d34de6c0c83e96350cd656e2a38d3bd017e4c244dc868121060b2411584a729ba3d947ea9471131a58f4a2d96371ffd51c64dd84352d4221cc4a885470d02626cd3794713606620ca0d90e5285a1074b0053099372151c9de80bf13820904ad0942513764c2403c997b2a3263d443284c10d3e5b9c21a920f2abe5744acc84f90e921d3423d86e50dd63d7477b940f368650844b499290bba5e548d053099382090425393bd2b4226eca1289b90a8e1a0484180bf2612059c7b291cb29ba0b244df846b319261cc30c53099382090425393bd2b4226eca1289b90a8e1a0484180bf34de4c249de80bf34de270412095a1137650944dc85470d02420cadf9a2d277956fe4df8963106256fc2358619083a500a984d85d137e63244b1846b28061862970c2c9358b53747b258a3856a6174c519a67137d4f1ec6799d69fff12d442d8ffea1070d849ca529b937e06ec9be826f253558563c19614a58710742755a75879a4912a4bc57b292d46961b09adca9fb08aca7e4e61833a39829ded3bd0bde46944dc868134ea2634a8c84c3369569d69de89b90ae669d27e3c6e50eae3f1aa32d46525854bde18b92f6a773216c74853bd938209044e093bd06160f1486e53bda77a4ee486189bea7734ef44e091a52772420c9de89c1272e4f1cc0b97b91f066b141238249203a461c97b811f2c3d4f1e4e08241278e10d47c189b92106216c9cb84c1277a500443c896313820f242a3868101da430408a92e128263df49f8930927a14ee6a8c824100ee01cc8c39400b58b605c4e083c9284a469c8c3805d022a504a984cfbb301d4f1e9de89c1278e420c4e093bd07920c548c3937f2612017408a9412a78f5004123901d26fe4bdc08f961ea77b26e434089c1234a26ec2f1869f241e420c4df822f277a46944dd9083137e0b6c4e0822f13724f1c907869f0bc65fdc2a3868109826b1493793fb086a15ec4c58985277226ec4dc85e30d3e13049fd868124de15ec4e08435210626fc907955323494ee69dc885b2c2e4e0cc129a3908f64124dba887512026becd1d802b2fa622648ef941d36125332d1dc3511f1227048c389c100e653e29ded1592a32130c03b807324524ef492f918710ca10d42bd955f347221d43759a3b34d15336b4c81faa10726e49e3920f0d3e178c2a38681138246944b190832a320904261807700e648a49de925f230e53344329a6f0af6484cd1c5083a41e1a7c2f1868124de15ecc9753c793820c049dd53b991de151c4dd85e30d3e5fdc42d96e70e16575c21a904927721d743ad9043278e5e544ac9082aaa745641179553102a3be47c49a38abaf2614aeb5107938208bc88351a5a34a453c4dc4e698aa2540293fc3cf24b14696ac191a513820904622927f137639a49e28dcb22e22d1498d99a524fa65744dd8ee3094e27041208df91ab61a0ca868ce1137250fcc648ccd2afa2efcbe5933927fe34729e2d3ff137d40de81b8f04b103258cc4093ab278939a6be889c0a4ff129c34185e3335626e28d2d1a52a2a27028d2c4b50d0626e42b993612be626ec1e48547217a4694a8a89b926c2430c4dd51a5937e258c9cb8f7d2f724694970583b9efa4f84a4b57958aa65e528adc95912be2732d43da8723854d9e6999366b58f0b9cbb65367a6ce552c69f53519a664cdc9998d3f220a3474b67554ba652552ccea57d999c25f649179350b6733384d119960a3b3016c14e95c8b5536aa48ec4e678d3e68e2973c4f325cd5a763c5969cac47335c6749622a6f7696c9a84f4998623d2461752739cba396cbce573f9daa3b5ccb759219dba3b7ccb74e559ca63954bce52fb84ea)) (q (ReplayFast.packedGroup 6 0x591ca355173a68a45caa61d24727756a0e9a49a829dcf407ca3e572baa823eca789cd9f1e254cb6670932d34b655f2856d0ad1b864d0a902d6472cce4d04bff9173a692370cd41cfb326874c4caa05819a6163544c0c4ff39a9e3fcab55d6ab26856396b558db4abb357649a14f13abb236d2a92cd411aa94cde69f9336a64334fc6aa5005a00a4c82991d0052645543ea8793229fef3fdc99153499bee4d2298ccdf7263155066fb95409e2337e49a44ef19bf25502930cfa124c16aa64c689c0a307393c8c155c9ab926aa279ecf3d13813e567ca89c0ae230d84b884e61879e3982d3ac36f34e966aecd589bcb6a76d4c4df527f833a49faa2ac4af28a95616ac289beb10b62144df4e579cba395abb2c6a32ec96dd67689b74aa170be4a8554978962525a8aad15513795a7611a938ca4df49bc4de56f58f0a5bd2bcac5432f293e3e0758f8eaa5b402ca964e658bea3992abac2ff2ae9598e7239662a8133ec4a044e819d026ce2805d5892015469617c8373234960eeabc983a9d3b43e499a5741ae82349a854d0a921063a74b4e8ef1357626e2b4ec301138217bcb374ef1a152420c77889c10bde59ba778ce9d062a0c5ca1195191372151c34090831d3a1bbc21a885f215263b44b188790ef24e5c26093e11de2420c85498ed1d3a4e5c9f087792e2a0b442a38681086a0c5418b942310be258c43c969d06ca3c449f084c10dde17acbdc8f2d2ffa54947898fed31ca56ea788cf113506093c082804b22e56a0e377831510f2461cd418f830056507c7be81f70e9652149024ef1a3863bc4b958f131e2217ac79652058ede4812c72c02f31c942a684190a91dce3a7418a8317137e08dc77c90a89dcf27049408ee7048a530a854c9bf059a3a74b4e908321520c04181830521d64a04a118ee7048a0ada854c9b91d3a420c85484352ee142a621a89b90a8e1a04841885f137e0b3474e88792152270494089510f2a1e4c12293e128666c0c74e90832152270477389bf059a4a0412282b7204e50cc2f7807310f22544b3a898300ae1bbc42f836528324bec3948f5d30954bee377874b283e6a0c97d9af4a8330d944df94192fa66a0c74a98c6b6076c0cc418ef136355dc69ec88ef0a8e1bbc43c97711cbe1bbc4778547137e0b3443c8315062e08dca19932b2bae49247ae906336d9397e4e08e5f20fa229494550a99372151c34090830dde26fc1668e9d10f20c5418b830b046e42a4a1194330582624c87199570e2a5bc440b880b0e264fa49849279233e25644af95c711ea217c4528f132d223f2c9528f7cab8f2264a0e82752b8d49e647a885f137e015cb89889b24f250744669ae5114a3c4c94b86991ede3f2cc135957a1c6420c4df82371d3a0b34a1989b910be21e49f49048a54b11f42805827b04e4a92789c6ef10be228478993aaa7d326fc9f49957283a56129f4c547137e3d7402b9b6c9ebb217c4688f5d27d1438e4df82cd046e50cc74e8315062e508c854830b1372420c377885f10f25a741b288e711da438c38a96f10e265ee4911987b283e1d2c9bf802b2bca1da4b9499c302024fea9bfc71306160c5442f8879230e4dfc7c299c32ffa4f84a418f5ca1c7420c377885f137e5064be980c135064dfc8715433898250cabb8c85f20f53a768418e9d2ee24e042f7969d302e6d8a9c0d0831d3a258c42f89b90d02151c21a8f1127025a74be889b90a8e1a04c76896324264f84738972a9e2311a423b86191e226bc2738c0ed10e66d8a74ec9bf210626e4340854727023a744e085ef12a24eec9408e7110e61e543c982452cea226c9e193e11faa48a44c4898311962334b1a993110ca531423b85b935e13a764df82d1046e5a7474e89b92702151c9729713283a5612972c9bf046e0b4402b92e4a7030d949ca577da19267c2b4ed0831376217c21a9a8f1e3e130ca8c4fd190f20d429dec437351d4776260869f27f5547e42b9736b6db6db444d542fa83a50bc0fd5a8f89826a3a7b7cf6f2a3d670e2608f1f13761bbc42988ed11ce4fa4b9499c32c2d3d767ae91dd08ee6bc2b94c69927d23dbc4635083a1065ca44dc85470d020c2c4e085ef277a3f444dd8195015a0f44b4e96c530ba26fcbbe8fd8b63f6c7ca15569da1065ca418589c12e7626e27e8c4a721065ca417c89b90a8e1a0418589c112a20dcc43c93bd017e1a7c7e896c530ba423cb2997d3137e4514a159b032a2e5a749c04fd18d020c2c4e085ef131a3f44d9f93a2af0f0b6cbc35729a77a5ca4b6493bd1d424e644df89550bde420c43c868308d63b3c4dc99192c76151cdc18fd9204a129cc649a0b13760654073977d282615740548faf2232475c8f894d5313a3d9403e8fcf29b947c64df963b08d647c4ae5978c9d9f4e644df846b277a5ca47508955210621e405f830136a2288418284a7137269ecc4e908f287a47c416797ef1d9e26ec0ca9693137611ac8f8943d0d0625542f7878b0f12556ca4496572d215a4edc194ed2d260ba443289bb273226fc21a8ea112aa420c9de9469370653b433281f901ce4fc4d265693a22a5a4c0fc80e7056a64fc7e7939d01a64a42d26d93f28253b3e4aa8ecf349946fe3a58f51237d5ca67509399137e25542f7908310f24ef405f87832d165ca418b8315071a26ec0ca95bd231205f40bb55bda1063a842f79399137e) (q (ReplayFast.packedGroup 6 0x366cd11932922e223fc6d58dcb2866481469498452edd5ce687395c0b62701f403d82c901ce0edc1b092472cd60314ab6815d36265ce472c588990e623fc4b7988931221aacb31985d04560b2425594dd333d5fa61b0807b00fa41bc92397e92eee5a7274bc4a92be64144dc398a731a65e9a72cce590de241ec74b5343a83226f49a18831137252fc85c95f3331610d442d84a92c66564c7cd9af52a560d941b0835f20ce5b14d38965d06a252e47c397071f5654d423094f72a61419e164822b137a039c1e8976d21b26e1c746905705d26c549f88fb52e4e0ec48339289064a0c9c1a8598b929e621c8bc936d0c4e18ac8235343937a52fc07383d122822f445a28b572a864c34ac991052636301499f92f9188e431cd70995d265a33846068d5b30ba08ac7cd82c935ea5b14b2e82bf216602acaba82e905c226e45df8d9b24964d4c9809a2335da588c99493352c8e4d0c21a86ab331618a4842534398364dec69499db2cce54ac9a1835f2c825c9c69d9383251152fe4dd907d1371577e7dd9b2ca83350644df90c3137641f44dc4ff3a0724bfca225825b3c626ead41c4a70d46452aa0cd419350623fc21a86a336ea26e4a05c98d096a57cc851940aa15b372c85652e184564b82856d47b2cce3ea49aa93591a765904856514b88ee141c8a55027aa8660fab32cce1180a588cb329972a15b3684c72917121596a0ea0c89bf04564b848a789b89ebb367cc7293131eba6a0aa0cd419137e26e483e9026b33f21cc47f86ab12de62aa77bcef709d53d768b88dc2a83350644dc8dcb1a3e2d1498d8c05267e4be4d708c4732ba30345e88bbf261e492c9a99b39218e4cb487c89bd137e33845ab95432602588c6939105266a676c7ae8d331a7668bc7d4999f1f62031cc1289bb18364504d7a937b1c9e564c9aa9b6f1b563fcc8b895deb33f347c5a2931b180a4cfc97c9ae1188e65746068bd1177e4c3c4dc924b26a66ce4670954316ae4c04b118d27137e4414ced90c7265a43e499a8f5d1a6634ecd178fa90456372c83e89bb183645049bd93551fe64d0c6cd917106c2601ca95999eb04b12a421a95f32e5a45e43559825297e41ac23d966323724db49f6599f9b56577a9a1cdcb2686367c7b898e51b564c4c8b8999e9ebb26f4a0c89b9137e0b24cf189bb1eba6bd49cf8275346641bcbb64f5db3c626ec4df941910b612a421a89b91eba26f44dd80e7370e41bcd194f5da1323c14ab487d70faa11f47ae92fb1b360d8447f952b29423cb297dcd1f168a4c6c602933f25f26b84623995d181a2f445df930f1372492c9a99b3919c2550c5ab93012c46349c4df910533b6431c99690f9266a678c60d89bb22824dec9ab9a2f1f5250646e593431fe6347c5a28c0517a23384aa18b57137e678c60d89bb2282216c254843530523c1428792d32f324bead7ac0c52ada59747c74f5db42a4eac97f52fba61644ac66650adad5642b2a0ccd1f168a4c6c602933f25f26b84623995d181a2f445df930f1372492c9a99b3919c2688c4df82c91ab6431c99690f9137a50645ab95432602588c66b8d2725f601ec03e8dcb1eba372c4de8c051a3e2d1498d933f25f26b84623995d181a2f445df930f1372492c9a99b39283245044df82c919c22d5caa193012c46349c97d807d00f6356c863932d21f2678c60d937b26ae5494b33910504566dbc99a9641057e3ea49a182751b360714b5e4f5d9a664d9c882822b36de4cdc69d96672c820afc7d493431b360edc77e924725354beec2e89bea6f733849bd983ea83326e483e89baa62745c4aec53439b3e63949a151b9abe646e29a1d1712bb24d0a85acda131ca42d4989949d221e5d1c7d997612a8158ce21a84a910b63c0a813d0c3137559462199496a157532c8ce50458dd6411447f90aa9e073c0cb285911ac824824a51991126a96346944954d31a141f62ad88ff086a1aac84252f9a6364be2825d6671f525aaccbe9343a692370c9a18fb2a35b4c0cab55b039b86367c6d79511abb2544294bc9bf00a60a7494b559f865a567aa14d5411f65481666a935126ce4812aefd97d22e53fa63bc8fe8a45b48b44dc521990ca216c90c554b9f6a5752bb7d96f31cd598e42d84a9311d48b685489bd245a598ca1c918700e25dba916d0a9137a02fc91695fd1f764874b64954b1376577c4b785e9297650a4d81895535f221cc8d6904b062a0c5cb6e504b930242a44de80bf2bfa3eec825885b34de557c83e9027103a58cab3ac3a1256d409e439896f10b642a44de984130d210ac0be904925b61314da15b03a15226f405f922d2bbe6be4d818315062e46240be92dab60721cc4df82db045e69bcb5b941d2b09577e85489bd017e48b4aef8315062e5b72aefc241215226f405f922d2bfa066c8fc819106a60d8c96783b931d2577c03c9056a3f30d7c8fc522da15203d44de523daffe370c98993352c82591c6cf96ab1b5e48f2b80c8572e016a9642b877935493fa64ba8fe8a7070a1c6995633919a232cb1993829f2f61d47cb922cac8b2efcac4563388ea58cab8fd71f24f9552e4de81012ead6986a7d9a60a43b02fc90e522f9a7665bcc1b5add86da6b727f4c6ef10a63fa2994d329245e552ad76da5f35da48be9179644a15b4d248565433a66a676c90257719a765cfcc1b50eb977e3fd2a35d33328f6) (ReplayFast.packedGroup 6 0x372c85ad77f22e25aaabbfd77f2169521e3be843511fe1bbc4b691e5289e3e02becd12f1ab64d0c68e8ce1283226e46028b4525f230345e88bbf261e311c92593532a862d5c98096231a4e306c4dd914126f64d5c699935524124c6c99f9ae132ba6ce4a929667218e4cb487c93371f5226f421a88ff22e24794b55916f26b23684c728dc31b9642d2ba3c94f1a3a36ac43991712e8e3b6c2a197d90aa22344a9e9487123e33346e59172ae8f45c46d59667129e34748b793352c823ea4cbe96ab1b865d1c3be96d7205e1bbc4b6927b1f015d1e6d58d3326aa4d646d097472422443c7d995412cf24d6a897c9bd1376039c21a941913724e2c4a793430f0620c44118815103e57ccb19912f25ce3b5c7c585093192623474385012d4e3eec9b68faf24c66adc7d880c5056659747c49a6126ba406cb6296ff22ed4b9e9a19419129e1e0c418938b103e205489789b92c663e042a192e710e646c49d58fb12eb254aa973c783086a23fc9cb85512362532cafd9461123a4b9ccfb5ab7937241ccd968fb1356d44be89794e9216146c621a88ff23ca434caa757d991fe21ccc2251739a664d448b95329886a634c85595cd9ea25732a65c8ff29954d769ae88ff23ca4ca29aec55734795276dbd8f7ca16b42d4a4e8d9b26b94e2e9c5907d137169d61749a74b5c71e0cd714f3f818a3cfa9aecd9f26ba45c46e0568d937a031c03e90d8a71750649a189b92716217c4a7877d2dae10d447f88732d1a3f6cbec8fbb2d66532c8e857d9937a26ec0739419129e5f6443983d1236245c49a18d1d19c226e48a08c47180a2d1497c8c0d1836308cbcd8bd1177e4c3c92599732c46349c98d933f218e6b84cae932d21f26ce4c65954316ae4dec9ab8d5b271648d4b2095252cce1df4b4686ef12da513cbb08d9b1b3e63946e1912b199a4cd47d496ab30165e64985907926ba37046e5949ca717632c6ad93431a3a3384a0c89b9137645046238c05168a4be46068c1b18465e6c5e88bbf261e492ccb996231a4e4c6c99f90c735c2657499690f936725f64aa18b5726f64d5c699935524125494b3393371f5210d44de894f11fe21cc8b896ab271626ec4de96952aea23fc21a89bd05f20d84d4091e52d2a5d8468e98011f763f748b790aca717366cc8c8d9f31ca370c9c584ab00f601f4b62979d1f760584a659085233a69bc8cd88af10ca4bf444d95731f565c1abcecd9b22e221cc4dd83d11372492c5df80e72282306c6028bd1301646c4bce907926ba37046e5949ca717253c43989b93232366c47f8435313a4e2c7dd96b3299642148cd88af1176570436891cf23a258fc87a87a524d941e6c6b9359199a56d4477854320f14e2e4de989d22e226e44dd80e7129e41ccd9698011f625014aaa830d271647948b7941d1f024d64a48935d22a65442abac07b2ae9530623094c0b00326f44dd80e724ca41ccab694e700ba043480d58cba83226e44de93431376039cb0a885b086a253c47f98cb0db23d44c0057d9afb2366c8b888731b564d0c68e8b452636301499f92f935c2311ccae89bb2282303460d8c232f366ce44de80e72832253c863932d21f233845e889b9177e492cc8c930f32e6588c69395433196356c5ab937b26ae5494b3397ff1b8660646d592351b9648f2c0ccd33266e4d54b2392092682367c6d78dc11b965272c65c43511fe20c442d9615095241bcb6390ab1f766e1cd968fb13192632abecc9bd1b9645c447f8dab268634745a2931b180a4cfc97c9ae1188e65744dd9141181a306c611979b36723384d119419129e431c99690f917a226e45df924b261e65cc1b08cd72c46349c21a95432fb23ec42ba857135026924aad830506022d5c8f3965d2bee4decbd2936726ae532cc0c97f91ab55f66a0c93432a8610d468e8ce1137226ec8a08c47180a2d1497c8c0d1836308cbcd8bd1177e4c3c92599732c46349c6e5917110e623fc6d5931b267e6b84cae9b39129e431c99690f923ca5fe46ad8b572fb24d5ca9298190efa601cb4658199a66601c99b9173a6aa482482557f9a8324d0caa18d1d19c226e44dd9141188e30145a292f9181a306c611979b17a22efc987924b32e6588c6938cd71b9645c46d5931b267e6b84cae9a23218e4cb487c878310625fe42549807199a5b1cafb935132de34cc9b398e71a7668a47d4917332fa2d5cc0c5b139f76634aabad65d2ada55d29a1c9b9268621cca0c894f11fe6c4c41895f3272e58cc21a84a9227a6224d8997e913796226d8984a910b610d4a0c88312c6626f49a198891376039c439894f11fe6314a0c9343311226f4d8988312c664e5c0e2836113763e3c21a80e711fe08ac164976d2cb63a5c7d880c72ada4794923998d2d3a5e04b76828104fe45dc9eb58c5b23242ac7dd9b87365a3ec4aaa98caa27b6464a5a913d1dae3a1ca3098c4a27b253c439991927563e04a9895bb0aa223b447387b52a7a44f4b1f53298aae558ad89d24b19c22d1498d8c05267e4be4d708c4732ba3034a0c93433112306c61189bb22825e6cd1190c7265a6bb44de887311fe44145e88d5b30ba08ac164807b00fa12ac5ab94dd36de10d4aa1930d32e6588cd899329129e21ccc8c843511fe210436d88ef20f65b1cae09713279a22b49d585812c9d4ca666693291e0a3c0c358869b0f6220ec4219738a653)))) (q (q (ReplayFast.packedGroup 6 0x5f967a49666b39f0e74ce751ef8956129ca3b54d9a9b226e2846c45f211965fe9ab997e9e934414ced571d9eca5ea297ec6ed284d617e468985eb10b26fc8a99884b0c323fcab15a998b96150c2b99a98a893215ca245895b3a63c5aa35c9013089647643c96baa5ff674c97f55cd968a5f2a9eacbbf180a2d5c8044e5b9ca6396aba1d09321125d0a72dc9bb1cb64f544fa98d4b2d3466c46d9968b36f539c02e810d027539861bc8e60ac1b129c34398c8a6f70c0cb3552b590626b8c4de84a70c0a584495a58b5b16a26f29fbc9bb032a039c9fb5a29937a0654b465969b2d2466a80bd01705920b029b3d4632cc25bbad42d727350a5982c37c4a730dd65ae284996ab0df1a7cc3759ff894e1a1c9ec976b214667fac24c3013091599698d8c05267e2efcac49ae13322550ca96590d85926432bfac4a92fea27329a9cc05177e56246068ff926a5501e4c68fe528d94d4e6028ea526a56c2e4df822b076e6c2ca038f7ea44b17ec912530db1923e02d5bcd3b1caa60dadacc30136b166764dd8c1b22826674cdc58df8a12173cc6f5a45a67e4c8a859c361038208440fe59598dda570acfac0f533e940fe2b98fb121b14b4623b90daa653093c126964caa170be4a8580c505ce501415a92f32cb96bb6aef8fdcb15b3f74aef98acb6ef3a948135419b54a466accecbd13339409e5a28b57204d45a65a29168a68741bcd634e939d264d0ca0c9b7733c626ecd7684a9265227044de80f5078e0c2c968903f086a6564127824d2ada42cc4dc910d370e043cd239a4521094ca642f9b7909521de441888ff33c626ec42f89c1137a03d4db190c307920904b438879062a4ff4b2e9845137261f49948fbb356d6bb69a1958326863a4c5a2931b180a4cfc97c9ae1188e6574dbb9419181a678c60d8c2313764504bcd8b572a863384d1190c7265a6bb46ad8bd1261a44ac47f99e3137648d44e089bd01ea311cdb190c310f23474c228dcb2cc969162ae9a44b14362847c05623849a55b2dbbdb7720fa26e2dbbcd3319c22d1498d8c05267e4be4d708e93188e65746068c1b184626ec8a0979b3446431c9969aed268626f44e083c934223474d9c933736ee366c5e882412a8626e45df924b261e65ccb118cd726ce4cf4d1b9a2916ae4deadbbd31f1379694ed298f7736ed3a4e74999e32c1a4d0cac1560d9d264d0c4e089bb01da23fcdb18879308a61c442f99830fae4292b32cc05181a306c61189c1137603b48a08ce12f365994b068d27266a66da749ce930ae626e2749d3432b065b9474959499f6e6522749d343138226ec1e490c311fe129ca0c824127fa1a8c7498d5b10625de4c1484352ea639f442d88170e2a57348cd4e93a68627044dd80ed07921a8c6e5931b180a4cfc97c9ae1264630347499325265a430c68e90f9334e366c60d8c23228245c447f8dab094e34cca0c8435323a5d4cd3f855d33726ce4a35989522de56d47c59861027e4bf4b8e596199c26574be1996133da5e6c7a491eeb34f27041e480ed075209048d352abb3224aac8075651a08a5942d95d89d30f94d0e9a19b2b2832669cc438fdb2ca339f4d0759a7a8324d0cd9585fb2ab21e243c58e7d341d57dec8c9240b6576caca0c9343048226ecc03894f0d46129c21a8fdb10e626e4d8386872996502cc8c90371f014bf697e9288b6576cac9a194192bee2994b375b2ba8324d0c6708c05168a4be4606931b267e6b8474989bb2282306c611954316ae69fccdc9a2326464c949969aed094e372c5e89b2b13722efc9258687229e63247de99a7131a356c9708d1d129e34ccb118d271a76688c66b9367229e15cc351843511fe39f443994cb0b7a22ec87e87890f16556ca8e9651199a5f92cd3cce1229e372ccd396fb0c0a6b8c6ad92e11a3a253c69996231a4e34ecd118cd726ce453c2b986a3086a23fc43994cb31ce16f466688bb2fca43f4af5955ab65734cc6708c05168a4be4606931b267e6b8474989bb2282306c611954316ae69fccdc9a2326464c949969aed26861a8c21a8dcb28322f446d588ff22e226e45df9b072496453ca65916f1f7a4ccc66b962326ce6cac6998d5b25c252ac8255b2bb6ea502accec9b9177e492ccce51b7ac46349ac73c6030c0a523ca8e57e593760f44073916f2c825f94c738cf724e639548f7872722ee46dc05392891f766caabf2d6671a665f9485a505391fe414c7415343937241f49a18d1d19c250644dc8c05168a4be46068bd1177e4c3c623924b26a6550c5ab93012c46349c21a931b267e6b84cae9b39218e4cb487c89bb183645049bd93572a4a44bc6ad938b2e7e14242e7841d254e1d7466698d726164824b3389b9083a10d42e78509254e1d746669b39137a4d4491a93351f523684c729172a6a3599c6d098e5137a4d447d49172a7174d0c68e8b452636301499f92f935c2311ccae8c0d17a22efc98789b924964d4cd9c8ce12832550c5ab93012c46349c60d89bb22824dec9ab9525225e356cb3389bd01ce4e2c863932d21f25d1cbec8fb12a56372c1b0835f06c6366c9899235266a59047d48f5d06166d1c1b782412c960e7c8f1984ca627599c4de80e71a664cdc9aa8fa92412367cc7293132efe4d646a38d4930ae0aa4d8a9a7533095f66a0c93431372253cbec877d2dae521a85acda131ca4d447d490b4a2e7) (ReplayFast.packedGroup 6 0x43648fc9462b15f26f405f9add33b326f412080f531fe4374c5a926707820e94c265a5d937a02fc7ed887322a6697418a831706160c041c6965d33fa68ac4a79073137664647dd896f128a617c2ff91cf311d69764de9add017e09041a9835106c60de407a98b534b96b761af9adca9db41f4c0389bab02726f412089b93026675c03d807d230e53b4c098e8b137153b6ad0907d13753a2e69989bd17a245a45a28b572a8643ac98d91ab2496648c9918c4732ba4c94ceb807b00fa461c5df8e8b2d525bac68e92391dee53542558873137e253c8a994ed33b2401ccf690f9180a45c46ad907d1376306cc579141300e48cc6d58d9b306e591c69d93412a4a599cbff9aaf262a3eccc8a8dc1293e48249aa9027199a6214a47924335ce5e9aa76c9bf2d8e151ccea94ed275647acbac97e6b02726f44dc907d1376604cc2e97d900fa6dbac09ce93137a26e483e89bb048204045e8916924962d5c8758c1b320a311cc8d931b23564c8cc91995d292633848b88d5b1a6626fc68e9a7b2292333487c94a9302634cc5a2931b137a2d5caa190eb23564c8c5e891691372492cc918c4732ba524c68e8ce120fa306cc828e93137e69ec8a490f9199a11ac4dd83c904820404ad692a33236151c34788ff22e2356cb1d905d1fb6473cc648bbf1f4646dc69d952534a2599c7d496ab300e366cc8c8f13355e4c547d999151b82527c6d5830b1eea047408f812129ce654c7d880c5018e55b4d8f9a6b25d2460c7c0919b05a63c24a6e90dab027604c8788d9b1b564114a51d47b2642351c6a494a31a761ff4ba05953937a54acb83911f2e225074ca959078a1213aaa4dd9a32b2e526cc835a1f894e698ad61c86510266682a8ed9d312de42ead2fcd33220a5afc91c9a5ea6af4d5c7a4951c9cab1074c6f527388c2128cb1f5a519a3a6942b12c9bb2c4a58ac9398e5527226b0adbbcd3336ee687a874ced521d23bfc7ef99d12696182ad93ced5364d5926b2489bea01b26fc3ee900ca00b306c4dd914120093f367e68e9b24813bde1209b4c9de768347be4ee99dd21d2c7798ef6ac0f3ca4b035b7990a66de2d2dc4b328795afe67096bf34be696ca54590f99c2643cc2a5a758592596a989cc1b13764c4cc2a53598a0e4b42ca6d94d13815dfe90693a4a5e70c1c12392f2b4e712a4d394f3599c234744df9a2f343e351ca518f3526a9478e17389bf0482454cda699e932235354c315b77b6ee4d52d28da511db664428dbcce1236d592e4de819500fa5974a4680a924c604449ce4f5d894617d4b085a519a3a26fcb209a5132233384c8851bf8dca46fac31cf4d30c543a628490e8b63f479451b8fccb68f26e41ad9b4735166c7ac0dd2733242606aa6bcfbb29ad46a618582e72352675ab52d43d1ef93fe67fc8c1b137643acc8d8ff1188e420c5e855e1b0e2311aceac68f31916156ca79a5b30a94c46bff98131b354cd68829334a44b3ec405f92249e873ba42804f539ea6476c44b8f43262140f64dc94b5207a3e02986c68f294e4c32c3cc4ab239e6274c3c5045acce3ea49a08f11208a3eca999d8b523254cdeb6382e705a60afa822d7ff355e3bc2cb2cccd32c948cecc3930119ae48cad42c9ff350a26eaa32ced528c9538e20e94e2b54b3b6476f9aa4a44b26f44c692249da33b347689044a633370c98c510f9b86443ad57cdc3355d401e66b90069e23372c78853499b964d2298acdcb2629613ec279336a1f343e499b5a5fb4be4ccab5fd84f26654cd6c279334b247648cb5f5855b0aa6752785cf0b137150662849418a30706dc8c150b3a1665782aaed55d2d49608ec1189bab09361244e0546b86e251aad4cc687353141d64b69074a3bb47744de54558bea515297bce5125ed524e992932c9fa76574863932c9fcb54347f25879937e258cc3c5989937e20c43bc84b51dde61f2c50d8a1137d53ae4df89630f0253aa80fd01f2af355e4cc456498da25922c1dd7fd307544e61739138a1436dfc8505287a50e3f4a735c9bf1cd6524a989cea51f455f3e49485f50be65c9436897cea94f17a431d94a6a1ef5a5487b57d980f66a22a6bdb2d2aa94ab62178fbead4b5a9495654e38852538ab34c1b72cd150f620b943ca63b17342e8931cb29b1e2cca651a9857e07acca94e839d06516ac57c3711e7e0b9cc5791a9018e5014a6b81eb057d55c61b89570ae8f3cfcc725571ab263cfcbd659b7a5b626f41e880ad032a66dcab85173b2d63e02c72d85d2b2659729a8c41d21c94c2eb69908ea11b1a3c21188372119635e4ba985eafb75f6cbcd59678faa659a953d9e318353d3e7a78f80acdb2704439966ca4e334cc882947aa0132d145ab9543201149ae4e0926b24e154768829a2ea2cf523c8b3951cae7f27044b68873129e1df487e5a8582fe6a12935ca8124d559a611a9668ae875d0c7be54e38a120864a71584385ce610ac53c46b314d402e8058c22a7172d14cf197cb32355f1e82197c6a25f1a3c2a39024b57327044a89ab89d0726f4b629476a8cb3b742f49464b0470654c1150b58ab663be47f85c8a42f26fc90b98eeb53b066cd4e4f7380fa01ec7b9504b80f6461aa5dd5eb1ef93e9e4dd85e912de3e9ca5d54ab89563cdac73c9bf08d66212877c8ff0dde61142a8887921de3f828ffcd33220a47fac77d8ef255151962ad86ab28c9)) (q (ReplayFast.packedGroup 6 0x6244c8c8f6911ea1edc7b087b312ae68127b3cf8130be6b34ce98f6712d223b447390bb29e264d42c292dca95b347cb8c964726823c447d98ef1355e5ffcb33947b36725e6c61894ad2faa186ccd5531f8d3e61bc34389bf2c1a4c7cc2f9acd1ece25a447688e729e24b7489b85850c4a497a996d31b2b4262bc8418c05267e4eec18a831716ae43acd7083011b3621e4d2282411372616c6708d5b1a6626ec60d93ff228203b4860945f137e3474cc898ff074a5834992932d2c4a658c622979b367243e4b239964a63f3e0447f9890a6cf090405f80f52cba47e4c7f82b726ce0ad29ddd5a127764c7cc57985b048250044dd84a713721a1c7639445302e66aa763cd9b263e3114ad098af2106616c1209401183243741e083b922e24c6c602933f2b0636ac4dc86871ab634cc4df8d1d2c1a4e541af88f106c62efcc2695891d8e6b84a2f920132ba3f4cbcd9b3921f2591c9a08f111f663bc4d5797ff2cce51ecd82916ea63f5684c57908330b60904a008c1921ba0f041dc9171168a4c6c6029a45267e560c6d58ce11ab634cc970931f01ea6b745ab8d1d1b36499c87583a535c2517cc2693951d8e05e40c88bbf24025bbc80496651eca66e4992932d29b962bec2d95a1048226f405f80f531fe62bc18a83172cba0adc15a92db058a0ba48fc9660b15f616cc5795a0b0b756844dc9813123e245c495985b1312260c253943b229d590e47793cca8775f4434392e1243a26fcb06991928760c5418b964333fa617cd31543b84824b844df960d01ea02fcbe8868732a269bca1d96bb02f206448a29ac52ddd616e7ed9813125e24ac48b891f2b4226e412089bd017e03d4c2d8315062e0c2c18099fd345659744dd8fd51e6e617c4df988732324734a72972d239d616ead089bd017e03d4c5a824132a250eed6e939528760d8cc2d55a19372604c74995a11372604c48b892b31ce129c8df85731d261a3c47f824129da199497089bf086a151c2359021206e3f32c73ce93137241747ed9813125e247c34788ff048226f421a91cf31ce0c5418b830b2cba67f4c208fd5056e42ac4df82d32c225a92c73c9b91d26604c497892d1fb609044de94ed168a4c6cab08c4720fa3b8c9258bd122d2646cb22992332ba5aa460d990513760f248b8854720ba473caa184351b362d5c07a892b122e1a3c47f8ce11ab634ccb0590af137e3474c73811d023e04845df846b31923f648109149199a539c7d190f929524e94b238d3b2a4a6944b3396ab1e266abc98a8fb3322a3704a4f8dab32a6031c0628fb12ada69ac8f2909525d1568674f95a1237d3a7e12089bd01ea41f44dd940121825a1c18a811d0242597474f911eaa1f543cb22d645260546fe74985730d1e09042539a0113760f2447f91bf086a1a8c0768879060240dcabf968f0dca6464bf089bf1e960b249b9874aa37f1a0ca12974d2a25568674986830482129c970866b0cca10d4b72903713760f24b4380ed2b425a3c18a91beb027604cd2e91192dd654344df5119b026090425389b90d0e4464ac199a7201e4b84164962f057e15ec34f9ab310ca4fec9e099f92712674c78b8623086a13e2807d00f302626e434399a7094e15ccb17500f9a3a697488c8241017e03d4c7f91f9201e0c5418b965d21e64d9c847500fb4ba02fc8fc8b452636604c8418c05267e550c5ab90eb35c2446498f8d9b048203d4c7f95831b5633848b89a451ab634ccad092cf24ce0d4c5df8c1907820e94804900b309a403c763819102f2524c90096ef337253747b2536785d20b841679366a9bb6ce4a6e90f903e207948228ccd19ea642499059a7a232604c4dc8ce1263669748418c05267e69141208d5b1a6626ec60d95db2d0e500407699a7218645048608879062a63fc6cd89bf1a3a0e94b128b572c1a43aca2f99912926658c622979b367243e4b239965b46e599ca3d932122de34ec7ac9964b2c7398405f965d21e64f9417091f92cc144664dc98132232658c4df92e121ad44664dc981322324b848a75119b026697484189bb2282301460d8bbf2b12517c88c90093372626c1858dab2636691499f95db3322524cc038d9b10e63f6c4dc868722e2129c6ad8d33137e3474d51894f2c1a6ce487c96472682590c62297f333fd590e18b83151376601c0768e61079202fc0ca965d23f243cc84793e5313a0b8416791452c865c9cb3096bb2b76504c9ce8f9906ca239c47797d3283a0174a7880d336aa461c0f39290a233604cd2e89bb01da0f24c038e6110e63f6c4dc86870482129cd0a90af137e467c1d2839f22a664649ca836506be6b34c26995f027a1574a0991191f5e466c96e84172af3428cabc59ff937e3474cff91b7199a34eca929a512cce3c4ca4f9aaf1b82443cc8a8fb2b4bb604c25389b90d0e15ccd2e93c70d464972d2ed813137215cc3438241094e3a4c47f9a5d337a21e418a831706021a8c4dd925d02020f2497099fd2b5a26fcc8c91faa37f3a4c4df846b086a1a0c47f84a72cba67f4c4e988d2b2a46fca288f810cce581ad2ec6830482129ca12974d0d4619eac09c9bd302669747b999d6b4bb26f4c099a5d30ba5f64c86807d05c2461cc4252439b364112c42c9bd35ba02fc7cd80f52c1662d4c745a5d937226f4c0980bf048226fcd2e98af062a0c5cb2e90f3211e0b8416780f531fe) (q (ReplayFast.packedGroup 6 0x52a4d9c984f2c8e4d049a48fb32a826abcbff94a32ccd607ebec985d00fa42bad81cd3b2c826c0ad28cd1d236e34ecd285615938225543c1961523ce1c543899724a4af26f42f79256ae574d24d57972aa8d3604c4e084a728d21a0c2f78789303d42be923966ab60765f46cd9171360560461b0830113726a04bdb981106020ea4857824906c24bccab68352b02326f425a8687131a6042c09d81335f226e4c09980720fa26eac09d813325a03d44de84b501da26ec34e9817226626e2cd5c687096a57ccb1c99aab6ab6464c2f8f80b29358e4ca48f7cb07721e44399446b25b64b44df983b36aa604c4dc89bd0d0e45541d5961f10f208bc96694feb07760ecc099b55325a54744df822f243a0eac43c94feaa3b12a442d996b017e48744df951d045e0d44a23995112020db41bc837b10e662447ed985f315661a48cd9a1f1f763cdc8909599316a498c218817f2cc23df47da82d71f0e4e7cb2e592d84826d544dc9813106212a4b63885b32d660ecc9689bd243a02fcbcc8879356a62d4c7f91f92d6e6d544dc9813106212a4b63885b32d660ecc9689bd243a02fcbcc8879356a63fc18b8315316a47e41aa97d306c65aec8cf91a7078263a4b699a24ad6f65ac48083792d6e61a4c4899d312d23e048d39795359a0e9447688e72b896ad64b7953130d223c4a0f5799b0266d544dc992d137a0904c1d80bf06a2240490e9b55302612a442d996b137220c4b639799259e674c254885b32d6156c3558f772be66862c96d397241e64b4d5a5799906212a4b63922534de54c2c1ddb5520fa26e2a7fc6ab0952216c47f999f29fe62aadaac9bb36aa60ec4df90c3229e26e2c1dcb4516ae43ac98d9b55188a3b8c8d5956b32ba26ec8a08c1b137a60ec8418c0528be5e6cb5483c91cb6366cc098d33106226e4d9491472c1a6aec75293ab2f3245848618d1d367243e4d1b8ce12c1a2d5c875945f2f3651ec990916f1a7660dca549a99199968de99e8bbf2f9665cc8db8d3b079234cc1209b6327fa68dc43c95bb345e1b6c6a48ccd1e6945864de84a9131a458495a583bb6aa26f4c0984a913761a8c4dc914f2266430c4df93971cfa10d49fc8eff30756d56daa9731302626ec05f89bf342a0c5418b885b045e0f240ca904b1eca3e3c8c394e131aa0b24c6c504b817e68aab98db5513760f244dc97312096467c927504bb6aa604c4dd83c913725cc482588ff086a216c41884a9137626e4b6381950ae66d247b286a33056630cbd4810f2a02587c43c9918a09751dcd14904b36c55cc6c09883109525b1c4dd9b2931924eac05f83c910e6253ca989919149a5f4c7c0923793760654a5a80d5246d6d564dd9b551d265cc4d0a8315062e5eb2b98c9bb07925cc4b5c919f249d5ae6b5c8879302626e44df84a910625b1c4dd83c9323252d4b088fb12eb9584647f96b910f226e44df9919062e0c54c0984a910b610d4855965d21bd5cc6b5c8879302626e44df84a910625b1c4dd83c9129e6464a5a97311f625d72b98c8ff137626e4c0989bf2d7221e44a7991906160f2425488312d8e52d442d9397086a5d74b989461215616acb53961131922494afd57318952216c21a975d215615ccb9856b9b02626e44df89bb2d72684c25488312d8e26ec1e48873323252d4a8b8fb12ebb12a442d843511fe41dc8f2975d0b85545e4399919095220c4b63970934de6b34b5d8e8731925834b5392631f7662f4a3085812a2d6d564dd83c9302626e4daa908328ee02fc0ca9899316a66fc0bf811d023604442ae80a928263ebc02e98d121866dbca2a8f8323f2568c4a885470d1e12a441898c9314e5b1cc8e96011fb63a2c2c2947eab47568c7da827324b1634605f85470d1e604c25489bf10626324b6393ab31a20c54b2e58d186a6587c4399758b6ab604c4dc89bb25c6430cd0a8317062a0f24bd695f311fe10d44a89b551d16117ca2a912f1f5e6342971c5470d1e12a44df883112c663248d798a72d8e4eac971887920525aec8cd94b511da239c2c2855126626c7c3279440a5c726fc25488312d8e1a3cc6493ab12c611ac97198630b96154499886111f8a3ec4d8f91952db53f162a88831095250f434791af06a269bc4809acd27823f148ea84f12109647605f9b6b323a50e2d12d65d20ad5ade356897331556d56af99ac0a9e76a04aaa5961affe6ababeddb392fb66582a7ada81363d538e254868f1dae3b6420e85cf29c6142421494f529e6519cdaa883910565074b5b95bb11ce23349cd919d205668944018805257e5182c83c41d320d6b067ed9ac09d173f6cb9256b982026d8ad29c69d11fe694ac09d8132dd626fcb5c950d13725ae4343857330263a2cb7589bf1dee0b4c12082e733d21a8cb6399352f6e5c5c43c907d137643048cf99192afd5c5e4dc82411d16500483e89baad733a2cc0999d7048226f44dc80f500f601f4b5c9187079226ec83e80bf35ba6762745d8131d165c5c8a789b89d17604c77b82c533ae09044de80f500f601f48c399511d160dec05f9b8b353a4cca745d8131d1626e28f1d6eb137e11ac34791e2b0270904c098d5b1a664c6c4dc95a130b662bc8418687094e560c6028dab267e45c49dd8879062a0c5c1808d9b16ae43acd70932d30de1a7c9b38c451fa6657498f93ff220a0b2460c82bf28be2194c4694ad1ece) (ReplayFast.packedGroup 6 0x6abcbff91ff236e607c68f5b7d931a6df2c0fd237106258ca9eac873129e4de4b5d590db4f63a4c8a4981313826434c2e886509564f54ccf96c528b54f56d3d8e9322924b84c86985d180a2d1498d933f16ae550c8758c4735c23f4ccae82e105d2356c05f9171220a338469989bb18364504c4c93d526a65fccd1196bf321e49c4b338fa9303e26ec0ca94df015a0d7cd42581f9b564d04c0f8d9b302645c4bff93191f666abcaa05a7b9372604c4e0905d34f657cc34791491ea607141b088ff086a12a4dba8f7d213e3994846845f32ee607428792d32d32586c405948c9ea726e4c0989c120ba69ecaf9906b0a8e6ae44dd80e712a221cc47f84350952216cdba8f7d2e4a515422f904723ce3ebc89799d3103e5534a098f5321556c0eb339b02b4f7452411582c9321a5f64b3d9a7b33260edc923929b1df9664ed3d8d1f168a4c6c8a48b572a8643ac9708c471ab644146708d331b36664c05f8fb117a25b944dc8bbf22d25c7c771924b1ff262c4b549a232d7e591ca515993b4f64524c2e84ab321a21949709813138226e4925999320fa667c1b99746b327366c68f931b16ae43accc991ab321a0ba4623822b1f36356c8828d331376576c073995d29265c64b2394a317a247e4c4c98b502360474aa554a3983626ec5a28b572a8643ac6ad91051a6645a4c8d9b3924e2599ca5196411a7646dc5df8fa2b4f7452421a985d0956643443282c911fe11ac4dc9a7b0d1e3d5c1b081c5303e5facb2d981d1f6262ecc5b4f5793721a3cc0989c112aa11ac8a4985d095623fc4398f570a8e64644dd9313017e3ec4d7a9b1f036e466cc0e963f0f625c42989d81313723d5c4dd80e722926174c8682e9059208ac7cd92e1262647e4c4c964b316a3ed408d811d30ed4c4e8a489b934f6333467092e1188e2d1498d8b572a8643ac8d598131eae576ccae97c33326524c4dd80e7138225544399919249610d4c2e84ab321a21946ad88ff17a242ac8b48fbb3236498ca548117177e4c4c9389667268a36acb8398e4b16f62dc8cd5877836e09a28a4d14906c226fc47f9813138210d4c3b8435137e23fcc0989c108d62554b4a88310f0658542548f9d36ea3d34954898113721a3c82e95f334e658fc98e8f7d2e4a3e9ca5385410aa265a4b7a8f5d01ce40942df8faf3046504c4399894ad2b550c8a48361137e23fcc0989c11372492cd3d905d199a5a54c0989c120ba1a3c4df895508d66d442b984a7313a50f4aad9083363e618ab4ad69512de41f4a3280bf275a21cc9865695ad2a36ac6ad8b57168a4c6c87591ab2ad626ec8028c1b1a3a604c6998c4732ba524c5df8ff9367243e499d8fa317a202fc7dc97cd34526b6ac3bce9310e6253c05f987736ea4dec9ca8355060a03644dc95f32cba58b2c3bc0bf30262704439843506c223fc8d289b926f647e49ca8355060a03541bc80d92cba423cc4e90d9058a0b3c8a3987712de5324c4f562d938258b486c58779376039cc3b5149937e604c4e089b922923a4cae695f310621e0c9cb84a92d8e59f491b55cda2923a4c5a2931b180a4cfc4df98131382253c43989b9323210d4aa18d9b1a3a34cc6ad95cd12de621c355855b2e5a695cd709a5130de627ad28cc4732ba3f4c5ab9353367243e4b239a5101ce6ca48f798c91d05694660c93d534a26b7aae6d1491d26356c98d8c05348a4cfc4df9813138226e492591711b36347469989bb1836576c8a09b29177e695ca2f9991292657349759167199a3fbc6d5984f201266e2ae6d31b348a4cfcaed89bb2282306ca2f99912926398407380bf23f2356cc098d33188e6264c5a95cd293665cc0bf9b39236e61d47e1562daf4658b291bc0bf129e21ccc8c89bb36526324a988f8127562934be993790aa2625491b5a51988e02fc8fc8d5b302634cca2d952b2d8a0d8c84790d9058a07c40cd819124023334c3a97f328f6694487b4e8381ce25bca778e832a796b7e768985f35be3df48e887352bd53fbe4dd8e61032a039c05f91f907a202b4a2d98231fde5b140a1930a9f8743e469d947b2c8e5904d17972aa29326fcc0989c1129e21cc4dc991908d64524af9883129d65854254972534e658fc4c090471f86620a8a4d813137e26e47ab931b34ae46acab58bbf1376039cd3d8ccd200a492c8b88d9b1a3a34cc6ad91492106311cae6989932ba646c088949328d2613a8a4c9b90a8e604c4e089bf2c7611ac21a894f10e62f448a48c470bde15ccc4d86a3329a6c044c194a5205625947355149968a4c6cc0989bf13723d5c8029a57235655ac9258bbf261e62c4a498c1b320a356cd3d8ccd1376550c6cd8d1d19c234ccacb914921f2591c5ab8fa3236e694469d952521ed51a6c118daab29b604cca69468a1ef599cb95cf132e55459e2119166b4b720c4d2d56abad5650a6d57931928515cae8b8972aa91b0b24b2d9080a947604ccbe8dab2e8e5a541948d9b1b76528a986ced12992473c986569586c226ec17c969507a254ac1ad80c7018a55b4a028337066a0da4a4690f72f7a017414792891d4e0b3c9018eb93629528e789972aafb76574bed4f9d92d63e72b95d6ab2e554d1667097c3302634cc6cd9171309e5ffc68e9aaf34be5504b238fb326824d2299dcd1d236e34eca92966726766944cbed97d268a4d247d9954122e26abac27cce12f86))))) (q (q (q (ReplayFast.packedGroup 6 0x423c76880d703ca44e2a77c6ab086a5654a77872f1caa64729e6d9111376039c0ca990d279a5bac4dc95fb0b62169c6238b4516ae43ac98d8ee32356576ccae924b302627045df97cb32365aa41bd80bf22e2366c91c958f36523e948d1854708463014666997332964834d2f994f24e24cf48ff84a9303d47fe68f93a523fe57649a48fb32ae255046d59960abf710d447f885b095226ecc0989c110e63c14d2395fb311a4fc48e993ab1dc2504cb909562a79b26fcc889813138210d44dc93cd0952216c4188f03246d4f36c0989c110e626fc4a79911137626e4c8c819501ce4fdcc86837b017e398493191ef2b1e62d4d94817f359a4f34c6497bb2336647496e96c7228a5fbc421883b369a07ec122941d2b8251bc46688cb22124e6c89b5911b2221a8c73e843511fe604c4e08873321a5594b758f21137257cca059b8920d61c4c9f65565b222129c351990d319e10d447f9813138221cc4df894f2aca6274a4a89b932326e22afdd8131382674c1e895fab223644483e89b8b223311c5e8916926362d5c87591ab321a34cc4dd8c1b2bb63b8c8a0995d322244148408d1f1372492cc8d96a92e322f44aa18b5722e2366c91c9813168a2efc7d1900733da49c499e93a923fe57649a48fb32a826abcbff95711b554ea65df8bd12a862d5c5a2977f306e333491994d9180957ee47f984110b612a421a8f05311a57ea840d90d32225bac42d84a91376039c21a88ff30262704439894f10624e5c84059119376039c21a88ff3026270443989bf129e6444254885b10624e5c8405911b02627044df894f086a64341739911275226e4d3f84ab0946291ccf49565313a5014a5e97a52d66473cce8987f0da2182439c9491240e3f7c27d5a7fb026270443989bf129e26e4c8c924b2752356c6cd8d33188e2d14aa18b5721d64c6c77191ab2bb665745e8991126a65aa468e990d247226ec8a08c1b180a69fcbf9900733da43e4b23843511fe41348748fbb2d1a590c7d880c5280a4794c21965d369a466c7c494d52d8e49cca5a8f8122ae10742ab98df1efa1cacaf55643b02627044df894f1a3a26ec07391411836311caa18b5710e645c46cd8d33168a498c5df96a72466590cc1b8ccd1a7660fca929b7726aa482478996aaa09b604c4e0894f086a23fc439904d2ab649da840c9b9323242ac7818fbb296a42048f291571d0e3e042ab97fd34c142064188fb128c2498c74384612d4e6b342c29080abf757ec2a8919ca1d310d4b5994cb21d263747c08245266d4ea6c8682e7302627044df894f086a23fc43999d3137264649d48fb1018e0314a0291e530865974da699e923365ac4a6a8faf2d8e436c7c0872f1ca94ea64dc89bf1376039c21a88ff302627049d484ab370e5acc84291cf115244ba9d4c9b9137e604c4e093a9123a6a8c4908873129e6464925896b33a6356c6cd8d33188e2d14aa18b5721d64c6c77191ab2bb665745e8991126a65aa468e990d247226ec8a08c1b180a69fcbf9900733da43e4b2380e731ba3eec34d97a524c64b7c7568bbf02f205fc6d592331f2e60dcd8153a9937226fc4dd80e7086a23fcc0989c1209a4ea425591cf370e1b44c5f9084a753604c4e089b9209a21cc4df894f323210d447f990d2ab6604c4e089b9209a21cc4df894f3232492c6ad8d9b1a66311c5a2954316ae43ac98d8ee32356576ccae8bd132224d4cb548d1d321a48e44dd914118363014d3f97f3200e67b487c964701ce4ea47dd9b8724c63ab45df96a71b5648ccb219837199a34ecc1f952536ee58ea9d4c43511fe532c85587390e5e57acc3f8f7d27524f52897c6d12b81637621a88ff2d66532c85590e923361ce47c091372bd661fcc6e58bf91525702aadc2450f161e24aad9b4d28c257ac20b94d523ca1cacc6f98beac774d54904997ca7ab39547c05911b02627044df894f1376039c21a88ff10e66434c8893d5302627044b599d31ab626fc4a78d1d188e2d1498d954316ae43ac8d595db32ba26ec0738ee318362f448b488731b36643469989b924966464b1d971520ba646c66696a92d9e43e4b239879225e2474d518f091f761a6cbd2926325be3ab45df817902fe36ac7d18f97241a4e94d814f09937e6754347846b086a23fca65908523363e04454913725ae50ac784955ca25f151c82e868f2c7621cc4a7991912d6674c235912f1fb2151c347843511fe6754dbe869b2a9a3ebc800945d35361b447be9461082e4794c595b7d886a532c8cd8f811e0e44da9eac9b9323258ec82e94bd30f24f5439c873721563eecbd292631d5a0444c078fe0a7ab58ecaf5987f2e4964464df846b05ce604c4e0894f1f6250144dc9b4d33d258ec34791e532216c0ea3d9b02b0f326fc2359878acfb12a442d996b138221cc4b780bf129e1e0cb3e84312b32141c9ea9b5513714f569ea89b8ac876464b21567d93824e5cb3e590d9372643447f9813138210d4dba9b7d22f211ec8dc5b7db0262704c8689b92be623fc21a9b7536fa69ec74980bf137669141b097cd34526924d6d5a459b362d1498d9a7b180a691499f8b5721d66b8460d945f13764504cc894931a6645248828ce1177e4024cdc9a232d7e5f2cc8684a9302627044dc924b22e23a4c6239973321e49c499e91b71376039c7499593336e5b14a2d51b79b564d049a48fb32a82) (ReplayFast.packedGroup 6 0x2d5ccf79b6519c2688cd2f88ff086a6dd4a5494050582219468f9b392c566e049be929b0de25ddc8cf9748ac57366c8b88d1f220a01e416889bb05820ba482b8d33285234ecc1b80e700ae3e6cb1594372af542ae4aa8873323248b482e94fb086a23fc03c90ab1f76417aba4d749103e479a8e0d34d2ada06dc03c82d1280a0b041749057018a031c08083c9230e50dc8e0921f339e0d6c0fe83a32d11583e4b689bb12a221ccb0796d12b520b4403c9b64a3830d34ce79192ab536de4d19881f0e265c94ad453219d52272a9abc9bf1a3e60dc9ab5771aee23b5c99051e7ae4a479a82dd34d2b2655b2a57c85b086a65b4aa786e529f652ba8f3d05d20d6479aa57d04929966d0acadc85b086a26fc3c189551f76656ca57887d20b5434ec5d9220b4c3216c21a905d11fe4794bfe9b750e92698486954af90b610d4a579a3123825924a7d5ab786ca07d2acbc47d2c055c164dc8bbf2e0959d616f83672ce967be60d89bb33de565acadda311032656a990cd331a3a26fca3d9321356e645abb8cd1d2d9e52a468e89bf28f64c84bb8916eb26f64dc4dc59cd91fe6732805d00b2a0e6412d18c85b346141166d591712089399673290ceb26f1084c9b4fc193761aac7e0581bb06e606cbbf59efa8862f444dc8bbf249667bcc8253b193821e0c9d895e9369d50a69909428b3b7676c7699524b5ff135427e522da14e48b27e8c0bf13820dec7e89afea743205c40f93a0a45b48b4b6457c5a0865f12916c9bb245a6ae2b36d66d13814ec64e08783276159b64a8966cafcb5f6ca5497c32fc94cc699894d12f9e26fada7c5f5369d5bd6c8689bf0ef220c423594eb12c65b5c8c0987d0a8e2344c1694b50f8e154494a86112dea4f047be94612909534607a990d2662665ca6889b930224b8aa68d90d266212a442b9359137e20c43bc999701ea11ac37788ff086a4c244dc868f25c653441b0830129e94cc6c8697c1138226fcb37877d12aa5b5c30899a9137252d499889b9321a27044df966f0be61df4c3c99d4a6633e049d5855126614c9e2a888d10b964cc2be0d90d33c62d145e896452bb6306cc8699972282550c8b48b57137e48d468e950f25f25f046669327279a26e45df924b260e3fc4c5896a92d9e3a7499499db2efe5fcc9e38c46a653601c99453cd968a2f44b2295db2a1e6434be08ccd264e306cccb954322d22d5c4df92351a3a4be467089b9177e492c9e68ff131625b3ca548e9d300e26e42a38435321a217c47f89bf12c645c4ccb8d5b246a34746cd8f4f1372643442f8fdb20ba473ca614f4f9e9e36ac82299db306e648412092a31d3e6114caa5329a65236ac8b88d5b1b3641144df932913721a3cc868873219241748f19acd308a23442e5836528126164a4e532986160dc4a3a93291e7e46a27a7d90d332e03d41859b62b013473cc36572f86c24934b975429b45e50a28b1cfbb30d95f9699a97e4abb326e4c86935920fe1074d9157e5ac8e60dcbf295d8b4eb26e418081c5074e0d84cd882c9046e69d4255907f22c660241ad4f438a12643422f847d1e856d1e9d589b90d1e64344a88873368e56eca358f4ea8cf1074a7985cf28cd4f36abe8ea53161530e7ed990d219221cc377868f26b223fc21a9ac128c21d2cdbd91db296951de8b895d8af9f64344e095e90efa2554bc897cf2cd959ae180966aaed364344df89c10efa25544b680bf08d61bbca27887313725da4d2590fd0d1e605c4dd91ef28ee641c03e807b298654c49d59a6f21a34344be953059ee6543484550298a8e258c36c90292e224e52953d543168a2d5ccc3990d2efe4a9c98251e3937e258c8f1550b90f20d6ac67d56d221950a699e95d9affe5764a145813b58e01f403d8efcad7f3384d1196beb21b6434c0989c1229e26e2c86d90d3026633ca8593cd137e5bac4e0991123da26ec2fd896f35ee49ac3cb879935d626e2c67d8131382542cc88990d23da26ecc67869d11fe3ddcd0d9aab2ca1633ec0989c123da26ec2fd98cf05ce6cc415a550baa166444c8680bf28d9542ec86950b322257cc4dd969735ea5eb4182966aaa176434a85837b32220d84b29550baa1657ce83e89b8aa1726fcc888361321a604c4e0894f1372542c4188783272e216c25495f32c666aacc468fbb1d0e3ec4d40903f26f60c14b2e4e87abe626fc9cb8873086a23fc8f28e872ac5542ec098c47168a4be498d8ee317a25914aed995d22d226ec4dc924b32365aa421a954316ae039c8a08c1b11fe34744df991106c2643491c8d331ab6542c6d58bbf1f46401c9d499ed1a7643e4a9296671f5267ec7dd968d2cfa4794cbe96412b6a45bc09f980f347967eec869911137e26ec07384351372542c6ad8c47299667ec6a38d4930ae45bc1548fdd1f624454b40956eb3f736ac91c8d1d183626ec8a0924b168a4be45e8916932362d5caa18bbf1f464ea4b2295db32ba401ccf68d331a76549498d8ee32d5243e4b338fa930265904cbe55639efa155cb2795629d0f26fc418894f1d0e1b64cfd588d886a26fcb5994cb311a53047be567db50240fc03d9246b2236444b3e990d319e4f34d6389bea79b6aec4dc567dacfa604c9e6990d2dd6216c25489c12ae2667ab3ed813138221cc4df894f13726464c8893cd2cfa02fcc86837b2b1e6b348cd83552e5a53bc25591cf21b2)) (q (ReplayFast.packedGroup 6 0x693c76b8ed92aaa61b47a1841d1f6215d434d86b10b5616bc9e090e52262506cbd058ebb21a215c9ac9997349e26fcb9d89bd01ea643411b903930763dc48779846ae775cec4df950d266268b425389b90ae663aab9dd6eb2e7612d4bb5573b937212d4d16973b137e6aec998857331d55ceed2789b90d0668b411b973b13721a0cd169a4f321a21e41859b69332e5d942b980ed2df64eac2f6903929395cee9c9973b288d4176c8684a7334221949ac576bb21a1a8ca2457019f765c044dd5b69b21a129cdb45a2db21a68b44df976b0fc241747f289b9266226f42b9846b0d1e693c2539513285a141c23b99a926b24cdc7b1883b25ae4b64306860f1ed6094485b9a212ab95daec86999720ba68b44df8d1d1fca4cc44de84a7321a48d46228b4526362efcac491ab1fca2f4498789b92496648ccae9323264a11ac347976b199a55f44de85733402646cb678e9d1836356cd278b572a865834c76914f01da3e8c881977f33b6599c7d4959128ea36ac98893411e215646347836506c25644d5698809fcb26e43479a4f321a6be41bd950d1fca0d54be989bd06a2151c7b68f73260a21e407a907313765d647dd8975370a12049d592c7083a675478d91ceb45b5bac82ec9b90d1e41744de8a4b130a262cd1689bf235e5434283868f137e46bcc86877934b620c423589bd1d32689c28697b9242e403447b9b88a6a33b649a85a2da0ba26f44c69a2d137152764dc990d308e570c2e586ed293968b69b090c3137541764dc9a4f321a12a442b935920ba68b4c8690c3332d41764df933112c66754dac991cb45b2604d27892f125a245cd16905d2ace693cd168917125a24bc4c0905d28ea26e4c86896d0a8e1a3c9af90c90952215c9ac91e1321a215c25490c91372151c3478ed929c6576405f9b6aa3c34eacc2395c30aa261142e586ed28126deca3f5567937e4cc47f29566b08f611cc86505d93724174c86896d0a8e1a3c1b2942b20fe232c4668417083a4eac8f0864d1e2a3c1c81d945522454d7ed27892f122e64344b680f506020d84b359a7726be649ca7980c7018a51ac80a937535725324d925ab9879226ead16da4f10f224aca1c9a2d26616c9ec868edb364d693ec8689c112da693cd5c9af736316ae6d2796eb3572693c4de96eb280e5804b4b9812b5736ae44dd5601b21a27043c79a4f12da59b443986170c26184430a978b130e26044dc932712a221ccc8684a910ae4d64864896d29c65804da093ab11e2239cc0e92bb29e1501ec8689c1349e5bac3c7837b280e26f40ca837b017e039cc8689c1349e5bac3c784a92cda6ae443989512f22185c309861527ee261c4c09091316a5f4cd5389b902fe5eecc41889b112a4f0c8ba941d2bda69caa03d40706c2542cbc75a4f938226fcd2786830bde5434ba693312a25693e4df846b138264343be896d137a4cc405f837b349e64344e0896d10e6692ad27c9bb01ce693c7e891ef2fa6184c30886151372641ccd496009d033a04c1099ecb45f4cf4d17570597a25c12bffd7ff1382583c4de89b90ae61a0492b960f137a1a8cc989518a4af583c4de97ff1382495c2f7968aa4af26fc1159256afff090492b5a2fa68268bcbff5257a4ae26ecb0789bd215241f44dc57ffaffe3c467889aaea4af495cd9e89c12c1e26f416886a322ba26e2d9ed60f137a495c16882b700e601dc8c386a3367a26e4a12969eb67b0b44b0789bd09860ada92bd257367a27041e49b3d1382583c4dc9a3f062a0c5cce55b3dac1e26f42f7898d36796abed578ef11f65495e92b93972c1e26f485499dd11fe26e42b997790d461c54c1c5a3f937a1a042609a3f36955dc6a548d332ee14576b0789bd0ae61a04c9882b6a4af26fcb0789bd24ae3f540398077098645744e09187284a65ea8aed60f137a1a8c8ae89b8a4af495cb0789bd137e26348615257937e430cb079256b2f7583c4de8fd509861a8cb4f89b8a45b1a8cc17561390ae12a4b09560fac1e48b483e89b8a8e749dc823824528e5583eb07997b25c1583e4dc922d11fe583c03c95190ae65de426087150e26207ca0652e1a5c226fcb0789c10bde01e4b459518a5c3583c4e092e12e7626e2b07d60f13823fec06389bb2c1e270408090232316461ab07c0792a3226ecb07807902fa4432b07d60f137626e4a7e959d137e25543c19715248e4d8aa7ed22d1f62583c4dc94fd137e523c47f9b1f1cc9491e0638f8508c655b49239364a9fb1c2c91688ff00f253f44329b1f32da3996732998cac1f26ec03c960f02fa4432b07c2d11376583c9168079137241747d880c7018a5014db282c120ae0ba447f8435238226fc4aa905b06c26dd408083012cea5eac1e494c7286e272c7579221283a06e4ab697ed1f0a01747d09a612ffa57243fe97b2b6eb0b444dd80791f626d948e09405245a23fc21a9b7500f20b44160886513724174439905f1f76656ca57965f2e4a4e8282dd1c1137e255491689bb00f226e482e82d136ca23fc21a9b7529f63ec4439991920be3eecd1898bca0bf01e482f51c180f20b44db289bb11fe10d4dba89b9280a0b04432934d2ada470482d895521566e049be86f12e925dda855c9bb137223fc21a9b752155416e4dd960f23824d34ab681b720b636ac623922d17a201e45df90031372492cdb991ad32ba3b8c666957d05a2) (q (ReplayFast.packedGroup 6 0x3944d7e8efd3232198426088ff34626e22742d7fd295d6af60628e491c9a6af2744ce891d0a5b02854d0a926c14a864df82cd25414dde4df81bb26ed41960739064aebf03c4baf595981825382956c9bd131a4772ac2c9bf059a5612854d60f215226f2990ceb31d7a4c82bbec9b9229e560cbbe914f13715276c8693ab2b861bb49fa89b90d0e527276ec9bf321a1de44188edb1dba6282bb5d90d137625d484e9435094e6da442b976b255a4eac9e099592c71671e18099c6aefb5df44de89b9360e677c4df89bd0ae61a1c47f93611d266434253885f35066d2c73e9753214a666477f872b341a52eacdac9bf321a66d4c3e59dfb21a677c4dd80ed258a40e4a2290ef10f2611cbb5905cb57f5aec9d59abf27f961261d49848aefb26f4bbe98a513763c7cd4f89b89e3f26f4bbe98a5137603b42538f1f204609048608879233e61c2d4fc94f321a454cd4f96d72a1a1bbc4b6944f1fb621cc0769af90d0e5834a98953d27563e044788f250a9a612c9ca940907126b64dbd91d32af16a7ec8691530dde25b4a279af91372626c439894f321a25b425386872c1a54c4c8c9a9f2a7a4eac47888e711da3e04a0e87af0f6a3c9cb3b981cae6b6434af49734b0e310d4c384f1f937a5df4c5290c313756296c86885f094e25d4c52996b1e3e61bc21893c130be61a43989998a023643442f86ef094e1de486189bb314a404478f97af205e10c4b365a9fac1a6a7a838d90d0f1e25b44df907108fe3e8499887d8aefb5df48a789b8a6630a7c94e52c5895612d4cd8577daefa64344ba86ef25895df64df90c313754d869b089bf2efa12acc8684a7094a217c4de9331017e5da486c908b1f7626eca69897509026e1496385590aa63b9a9b0d77d09564d84c2e577daefa26f4c408fa731326204bbe89bd349e0d8417c91a511fe6c74d409b1f13713e9e99891a51f4e560ad27d90d349e217c86489c112aa620423586ef2ea259bc30986150c2223fc21a8ee920426c6c99389b8b1336204bbe90b913796206bbe89bd31026264c40990d20ea6d74d8e5899a66202fcb359768b1035df44de988131324d84bbe89bd2fb20b24c8680f5075666c411b807d057e461c1428398b1336434864966f0c262704439877d12da11acd2786ef10be513c47f98451dd2611ac40d33131023e9cbbe89bd017e4d848fc990d10be43244b186ef313226ec4ba9b8532d64eaccec9b5710f250aa7d3d90d2efa26f4998885f2192258c377896d0efa5b5ca278fa7321a43244b686ef2efa26f43be944f10e6620405f89633452422c4dc807b33aa5aec8c39a6e9f4f26ec7d39172b13326f407a80bf313268a48458117023a01ec97b90332cfd62064e0990d219225b4377877d289e21ccbbe89bd017e26e4cea988127564344d3750c9aefa26f44df90c929b20d8417c91a511fe6a044dc9b1f36395366d278ce129b243244df977d137a0dcc9b09746a9b343249b0977d29b233346238b4517a259145df930f25f226e4925992332ba5f0ca8794930a8e1a3c47f917d13822544ba88d9b1a3e26fc6ad990d0dde2d5ca2b938b2a86217cccb843518366ce4a548fa326b21d2cc0d933523b63d24b2395d92cce4de4b958fb132fe6c7cbb7517da1925df44de90b9137d43264df990d219241d4dae9b1d838a0d84d2788ff05926434377885f086a4d64d8e5b5db21a1bbcdae50c9a6c25df44de990d137e4324d2799df1376039c87788ff22fa27044b6984123fa2d145e8950f26364be493e8c4732ba524c8b49141183645c46cd8dab1a3e356c6708b5710be44ac8059359199a5e6ccb797e4a2fb5df44de990d349e677c4dd80e721de23fc37782372072217cc1d9427086a26e4cc1874b36866c6c347917ca1935df4c869997137e626408d811d04564d844df82c9321a0afc13a929caefb6434bbe973f137e6434bbe89c1219217bc9b09281048a1e4c7ea9b2133e16c763a59b1d1f255df6bbe90292662693c9b089b90ae646fccca5029aefa26fc21a89b920525bcac38c8ff321a6114d939b6930e2217c9d596d736e2425ab79c8ff321a6c9cc3886a31cd16c9ec86885f364d5df6c86936133626c84bbe823705925bcc9ac9b6927566434ccb86ef01da3fcabbeda4f321a3f6c2f7977ca6c312a4c869361137e53ac4e093b1131a26f4bb49330a9d74d84a7589bd266248749b094eb137a4cc4c8689bf08d61de441891810fc2693c47f9b790dde677c4dd98992d4e3bbc4dc93ab205e5bd4d0154ebb21a4d844df846b12c653acd2788ff36f21bbc34199892f7242f42a29a670aa243b44688f29204a407cbad80ed1f5e5d34a099286acdb4f04c6b5361b49e4d844e0990d36f259b4b92871334654d869b096091376693c4dc9361321a6de4cb890c9358165c61d59970ac136434cef830b2c114d864dc93612a2a430c4dd581bb49e3384a548bbf30363a94c815a4fb49e5cec4de80f5321a63ac25597c1095263aabe0d9b12f8247bcccb58ebb49e5cec4de98eb345a3f94d1696ea9fcb3f94be05a2db1d611ac4dc868f349e5cec4de990d10621de47779a2d26626d644b1982d323968b6c7589b9321a68b49a19612b1d726e43479a4f2e7626f407a990d137e0eac2a398eb33626684bec9a75046e40e403e88652cfe461cccb9359346a519cda358ebb1d6643442b89b90d1e) (ReplayFast.packedGroup 6 0x643421896c29d573aac4df9153321a68cc240896d017e03d4377885f0fb2487481794d3295665aa90ed90d12da21cc90e4eabb21a68cc240896d017e21cc07a823707560b24755967b1ee66b1ab3dcfdb0dde217ccb5967b2bd21e3c3ec90b9053e635c817907123e63df47c3911b2cba3cdccfc567bb21a0b2411b80f52cf60afc8c382852c153aae25584a933615d9ebb3990ca43b4874c2f5a3381ea26ec8f7990d12da1bbcc039a3313726ca475589bf129e454ca2798c9323968cec86906f34653aaed63807d36dd6e2e7d885731ff541be120906f37163aac762830b06de0d42762db8b1d563b147618ec11d7e41bcd6189bf2efa03d4c86966b22d6518c7aa9afb06a25f4c43c831513725974d6698a920e658348a399990dde62943949abea2d759acbbe9361321a3a4c8b582eb06ee26ec1a897d312ea12042ad8879062a0c5c4dc96552cba6b348cd918505696e2e837936137160d7c837836b06a96e2e8fc8e929d5741bcbbe93611d566e2c7499a7134f25d2c0bc96612da65b8aba5c0f502ee063cb6996e32e9569e6d3c990d137625d4dc5943534e24d847498eab20de5df407a887906165dacb698e8d094e6da484e85f70cb64514a4e576b856e0b04bb582e32cc2447ad3cdb8b34e24d847498eab34f241bc9b08e932e1264344dd8975286a5df407a96d322623cec7465a71b7164d847498eab20de6434bbe80f5364269c47d69263369a0b3c1629b152ef626eada6d36137163a4cd389b4cae97272c8c9974a9f5b05e4b3096d31f596e2e755906f2efa03d4c869b8b353e41bcd6189bf2efa03d41858315062e59747ba977d062a0c5cb2e8eab02f25984b6990569eeb4f9488f98a513756a7e93383a51fce6c84d3899d89fcf5df407a8fe702f25984b6990569fcf05dc0c88fe728c56afed5f89bab7173aac8379ac3137e5df4dc5830b062a0c5cb2e9a9f13763dd40bc96612da6415adc5dac3137e253c755906f2efa03d4c869b8b1fb6217cc5a8f652e6a0ad415b8ea7059e6302c5ad77d01ea41bc75598b52da66544755977d01ea41bcc5a96d334e20afc170984d23265984ba55951a23e0b041709660b7173e7cdc598b523265b4c17182bf34e20b02755ceab13765df407a98ff2efa26e4c86897520de6b0c4df80f510e61df44a7995106020c2c18a83172cba62a479b982d36aa10acb614f75aefa03d41858315062e5974c52911eb2a303d4ca84eaba6c20e7c8379ac3137e5df407a990d0776050c755894f07323dd4439877d06020c5418b965d315260b4d4f8e932dae447c0949b691f565c3cbac96c6adaf26fcc86877d305a5b5cb5389b92b1e26e49a899d6ab1f6284ac79b22b53f422cd4f89b89d575df407a839f0776469adabd19f110a469cce99b56b1fb26fcc54970f2b766d5ca0e99d331fa3aaab63d3ab2efa03d4c86913106aa51acc3e96c71222611aac7da6f2b1e21e4a3552ab9daa3b72b63c9bf30fa62848cf9a070dce4bfe97f91a6b5db6bb49a855dfb21a61b4aef9350a0df41bc9b0977d017e3a4cceb990d358626fc7d8977d017e26e49b08e93018a031c819906f31522084b6391e58e561cfc39e91e51caa6662837d77d018a031c819990d00f6461c83799d312da4372837dac3137e4d84bbe89b9017e3474749906f1ab64aac97c841d0e56637a955d3612efa26e405f8e9320de3bda97cd77d137212ac16996c7321a48d49b08c05017e492c5a292f9177e2f4498799a326364cfcd7092ab26464c945ab9543330e5aa474995e32602401c7408e9d01ea0314063903300f6461cd0392391f6245c4ac3977d137202fc83e55879376306c8a09587246621ccba89837338e36acced9242ab0f26e4c8695871dbe51acd45903cab0f3e04c23958732316b0ebbe936101ea643411b903905920eacc1d9ac3018a031c05f89b91d265bc483784ab00f659740ae8161057e461cb34938d036e6d8473a88650de24d64ae197fb11a24eac8cd8f8b2ad2436c7bf86ab1f5e3a24be456f1aefa4d84d6180bf1d260b24db25ac3aefa6b0c18a83172cba66c4c86880b046e0b24b78881710426b74a93871326c23a4c40982c1061660ec1d580f5050a0a1cd089ae92f46461cba294e121424fdc79b99af0e76533ad6ed77d35860c5418b97acae6f51842d99736b5876b0cd6e96eb2efa03d4a22990d104269c475997a5289255a49d75addaefa4d847499add321a08dc164885f01ea582ca22983b07563e6cc1897fb11a23d04c86955f2efa08dcc1d80f5288a48b47eb8fdb1dca5df407a97632c153b968e79b271dca5d0cda24f41a75610ac7a0977d104269c475997a529c93d06cd882bf364212acc5a8f412642498c4dc96a7319265e4c83522da1725df29d7d77d01ea511411b983b321a4eacc18d55f2172612a759d90d01ea207cba289bf2c1669c411b82c9050a0b02754cebd1d523accc60d46331814d4676b9350ac075424b015ad3938221cc83582cd35a649b4a0b9830a43313142609264b42f26ecd0b8079243203149d78fbb214e03c4b6882cd1f0e48b425c96f70dd65674d9a954ea45b23fc4e09a1700f2486406280f12da20b347c3959d045648b43359afca45b48b4d9a8605137215ccb70522da45a15cc4dc5afdade260bad0bc0c501e25b444e089bf2d92685c4dd90a7129e26e44398e4d1c92)))) (q (q (ReplayFast.packedGroup 6 0x54129a7d3ab296a3e042a8934ea45764349b080f524563a4c83789bf046e40e4bb3983b26b226e4cd88f8b27563dc4c028fb12262611cae198450dda5cdac02d06f137e42e47b8990d245641bc4df976726b23e2c4dc8237307603d481c98470aa2172c21a85c69ee33e2c9b0922b1372643483789bf1d265d9c9ac8237307603d481c86ab13763dc4c23980528d661142a185af1f4a0d94d459abd062a5eb27c5d06f137e66c44dc936124563a4cbb3990d01ea40e416483ab046e3e2c2849b6908523954965986d33363efc7d78fbb137647d4b468f71230e569ca3096370b564bf2ad3d5552d4e498c062956d2b4e06dcce28e6d1cba514acd8c4ab095266c29acc50708ee4d648c284ab336141be4dc906f00f612acc869b21358e454c4a799e301ea5ba4c3698c9343a3eec358869b2d4e1a44a0e92632ada06dc0dc946f327a56ead0ed06f00fa01ec255990d36424d849158e9301ea61b4c648fbb2d4e498c0629a1cadd35ba4837807d00f6461cc869ac712da678c9b0922b1d2647dcd3b8edf308d69de9d58f8128d6150cd3b9a8b23855ba69b0922b1d2641bc2559ac722a6253cc86850708ee119c3f09359230a5d9cb748ef6a0df64349b0922b1d2641bc2838477230a675a837c9b920de6434d06922b01ea4934a6b8fb10ae2437cc04524da6c248ac83795eb358e64344b699e3341a3a4c9d591f7308e51ac2a898450a865d641aa924d2812031c8c38f8528fe24bcb0999d6a9af535c7ee51f7b58e4d849158e93061647dcbb09530b15b62b44dc5ac7a6c248ac74980f5358e3474a228315062e5eb2d63d22b26c23a4cd63966b33c6643491a936124563a4c91c8bd1180a2d5ca3c9543168a43ac8d59ae100fa01ecaf19623230e431ccae935313722efcb54924b2602401ccf68e9d33b65c24a359a8b35995c2603d96231b3626e403e918733c6643407a9709018a40ccd039919233661948228d5b230a120481189baae1301ecb118d9b137201f48c384ab33c664349b0922b1d2603d48989709208a356ca948857340e6464cb39a08b58f6b1ccf1936124563a4cc8692ab1c9a394406283172c9a26e4a358f58a557678cc86922b26c23a4c95588d128d61544d3b89b9359a150c2e58365252a51d447f8f30a5574aaccf1936124563a4c07a80c71f6226e481999c7315259548cf99192ba6675ab2ac0f5315241bc91595eb33c66434d0693611d26469ccf9967f33a63e147be85572caa675c3bc9aed31414aae4dc8f59a6c248ac749913133c6643407a8f59095220c43bc92ab2bbe61f4c23919f33a6493a7acd3612456675c74955d3b21a1de4d7695d2acd7678c837990d341a4d849158e9317a203d4b3580c5018e3ec44dc92a7206657ac66699c70db63d64477944b01ea64341d5903933ea5d9cb3f97dd00f66ba4bec919b1f5e12a486d544ba8963df48b2853d233e470cc9b967f275601ec76e99d6acd74d849158e9301ea59aca228315062e5eb2b35d22b17a259ac18a83172cba421c66692a6acd759accf1906f321a68349b0922b1d262f4407a835134de26e4a3595eb254e333436d8841289651847be853d1f924854c9b991f3141421eb3599e320de6434d0689b92bd6421c47784231eb241fca25910aa54f4d844dc924b177e3014c8692a722826092a25c4a308c264343bf86db1082512ca26916cb3c7643407a99e2ac4703d4ce396232cd5678e439887933c6408c4dd522ba4563e6c7558e4f1c9a4d9ac32c30b30c93e6e915824f00f639347238eab017e03d47cd80bf01ea12a47f38eab2456093c03d8e4f1c9a41bcc8694272abe0c2cd15885f12ea3cdcc2f8fe9354a5392d15c9bb345626e480899b49f3726fc1d582c91f365b3480b95a723f23aa27f3c0f51d5648ac12799c700f6393c7268e47017e64347f384a910ae5434d6d9073137626e47dd848136d613fccec98d728316766c86922b00f63934723824f137e0eac164901704ea569aa86d22b1c9e3934a8697ad137d3f9e915807b33ad48aec868eab2456090407a80bf23f23f9c755922b1c92392c9b34fe7a30e59fc1a883a5073e0de47f39b2133b148ae120990d245602fc07a8eab20de4f944dc908b10f250e2845d08b01ea3aaca228315062e5eb2845d2ab01ea3aacce380bf095248acc869abb36d66b34845807d230e681cb5d98c92d4e5c029f2d4272abe0c2c18a83172cba26e4cda83ab05925b3414282c0b1af6b3443c9438b36b02fc2549087319264343bc8831336a643437780f51d56671c05f98d7359a3d644dd91f906ca5f4c9f29b5706f205fc0bc98fcb36b422ccda98a51375557ec8680bf284e1bbc3bc883110ae51149679a072abe4aacce98eed30fa4eac2a888c8a84f1bbc3bc883110ae21e4ba8983b259e681caaf99d31dda509cc3e92a321895c06d94970124c5422ec8687791062421c84598c913766a94c50522b9d5603d44df823707560b24b66967f00fa0b04142990c9d5741bcc8688731d5648ac3c99a0d2b6226fca0e82c9270948ae755807b1f0a393c723906f245626ecc3389b927c2445c765841731f1445e7558f851c9e391c03d922b1376619c4dc93e1017e21cc7be97a30aae445a915ceab00f63e147278e47321a25b405f80f509023cdc9158eab00f603d405f8f372d8548ae8498f7d0ab248aca9f9866ad87) (q (ReplayFast.packedGroup 6 0x26f49de93fb0c06605c25491b520d610c4dbf9177282663528dad3bd10e6467cac289bf059a216c9fd9817300e48944dd90a7137a12a487e91b5233e4ef443992251376429c4de980721fa26fc1da83b10456015c16693fb302e39848c58f891fd6505c7bd96bd1cfe6dfcbc382972766657c8bb809b2af64a3c8c98eb103f946d6851843136fe45dca0991b4a5834b04a0e92f50862525aa09d4131f764fc2ac2c9bf04560b3491289bb214e26f49de93fb0c061814c0b98071f0665649b690a320d656148cf83b1076a43f47f594172d7a57fcdbf829706be4e448da5585937e015ca0b92c0a7f748944dd93bd214e26f44c689b909521a8c9fd5807a44a26ec85389bd277a12a44c69807137226f435193fab00f48944dd9807277a429c4de898d095226e449b8605126a180cbfe82d110b644ecac29b5f104e20bc4de9abb0c0624d430289bb079203b472d8fdb3136428c9f098f908624e3c017904921ce57049f1941d2a4646ec0fd55858482462c4df958536de50747c195dca44b4ef44dc92252456546c2fd92aca44b4ef4912896f35d626f4b6898172b2a206caac89bf0456605c03c89bf307651cc8cf9b16ab2b6bac4de93bd244a5b444b79595048a1e0c4df983b2b2a1e0c4df8245302e6bccd8b5aeba77a25bc4dc85fb131a49ac3cb879935d54ef64e093bd1382546cda199ab13823b349cb89bf2b0a4e1ca0b59ab937248accd553bd93760f249de9b4335f2270485490dd062a0c5cd6482e905c221e44dc95832fa230145df9003267e2d5c7fa9ae110b634cc6d598f1095203b4c92918b27fe63fccac80c126e226fc68e91f9086e4e5c9c889cb2e4e5b748bd9b0d030a504c60d989701963ebcac492850a2a1402a54cd1d0d3e30145df9003267e2d5c7fa9ae132ba34cca5496cf2ee268bc69d983732424664c47502d938226fc8169444a77b2704c789b43277a26ec076992507923984b438e4b00ee0304d649a4123f20a1cca05589a1522704a8d9abb19c233348a0922b188a3014ac4945f2f3652a4cae9a932afa5afc8b88d9b1e8a5f6cbe9947b359a48bcd1753bd90a66d0c4e0951b277a6cbc18a8317230e6b24a11828725dd6cbe4e09b4321ba0f24da189c12a36214c9de9b2f137e12a49cb877912ea1bbc42996ad351e10c4bd784810d3e40bcb1c92c8b65f4374d9782892d394ef69de9370b5f36d0c4e0951b13726be49ec9af910366d0c4e0922b13726124bdb89bb302e47729ecd3d9270e26fc3c286db1f6e4f04d5053879036270491584a913720b341d5805721864e1c4dd920f0d3e47747db91b327124a74b3f827100ee450ad7cc9c135f227049fe80ed1376546c4dc920f33d623bc9cb80fb302e20b4d5d870b368612a4b7393d910b61a7c748913b1efa65249d5898508f64edc92a9a55209210dc9b88f2b230e674ca9092c9279258dc45a93e332694ff64dc89c12a3667acd5d870b36865edc47793fd33d62704bdb89b9272e546c90792670db626e44779397105a1c2c915919f279e5c4c2a1912d208669549ec869f0b1e58e49375267a7b22704da19267062e0c54a8d8f7d1f0a59fcd64937110ca10dc73353fd93760f24a0090c127fa21e49e793b92d7567aeda189c1137e0b341d58057253a67ac4e09b432b0a1c2c25489b901f2216cac6838703de4e52ac6c9bf218626ec4e0951b059a1a7c9ec83ab00ae4a7414f9585283a563488390dd1c9621e477c88ef277e483c7e39ab11d223df47c0911126dd67aea2299eb062a0c5c138942305816d0e12089c0a25b150c2c1912c9e8b036c9b858cf937a05f4c67561b886a216cb0d87491e8a6d0a913c603244d47668ec814133a65e0ac92d18b32495c762878086a70f0b344e0807325de4e1c14182c0b2b301dccac58f393822634bc8d7911381522e915977cb66f6cdc4e05b1781ce26ec07889bf00ae02fc0be82db362e522c8c498f3005610dc42d84a9010e143cacc527f81ce49fc432971caf0f5e1c4df54779b3636aca3b53cfa33e0eac9e78f0f2f613fee92589b89f3b23f47ce559581ea2704c0b80e72b2a49aa8cec947138156564b789baa4d31e3c4e057918f1e5e42bf0c8732fc1672617299c8a4db27049369269302e4156ce9896f1cb543d67d88573223d6c4eaaa96a722c7458c9315981a892660290cd8d3295d5516aa29219362653eab6ec315062e461cb6e8f83241e399aaa2c4c509825512b8ec17d2e3a5d5adc4c8ff086a1a8c7909b88a8234d847495459a8b25042915d22b00f243d482a959508563b6476b922b233a133c2538ffb1f625552acac9b9245601e4aca90559f761a8c82a5595a4565b24aca96d924566e2ccf396d9137e60541209595245603d4a5a85cb30a226fc41884a91e9a26fc41884a9233e253cd0999f3234e430443c99d313765324beb85a935fd3d367a684d53051679ecf391811f02154421a98eea30326fc4188241275603d476f918101ea61428c0d1811e9a3d1c8cf894f25fe684ac28d851102e1e143c095eb1efa4f042ab9860b3cf137426f9556ab2b141c91582412b2a6056915807921e95656aca84a930295b66915960f01ea05f403c82372db20b34cf38fab366610d4a82922b2b3a23fc21a8079046e0b34d9990b930761b94c489983317641ec3a589bb2fd63d2cc0189112fc154169a78f050952) (ReplayFast.packedGroup 6 0x400cab0924b17a24c3ccd1999c9fc3154437788d11fc25d44a6d4ed59daa522cb9f89bd2eb202fc47f941113723ec4b2c966f20826d8c377885f289e473c8f29b1f28fa4eacd068eff2fe2536a76ad48b2e7e26f4bac80bf11fe50444dc8fb12cde605c76a973d2c9e55547dd8f1d365a12ac42f8509239e4794ccd8ef2aeb326e4bac841d1db23b5ca45966f302e5cfc21585092f4a12acc35973325b95e96bac842b29165cfcb3798171372217c76c8ed7137a5964bd290d52d6650448e88e550e5661fabacc85f2eb226e4a45973f137a5964820967336c61bbc817807b00fa513c7c090af323140bea45966f20821bbcb2c9759205e1f6477f89b92e7e26f4b3997a530ba57a49cb97a331a63df2c2ed85d36555d66a459b631372150c4689759283e54acc255939827a64e27c1cf8329164ef4a8d82d11c8e090491482b710ca01dc8c395831f3e4804076993b13763e244dc920f086a399a7c1d51b097a10c47c1948b277a391c8c395831f3e4804076936b13761a7cacc99350af626e2c9ad48b09b664d28ded1bd1ebe12fcbff922b1d9626f2bffd7ff137241f44dd9b372e461a8c2188f20ae4726f40be80792e4668c27afd1bd1ebe3b2c85496c9229e26e27afc9bd24565b24bffd90d2ffe1bbcb2c944eb6276c1cd89578baf163d7c4e055fdabfa26f2ce5d9cb2915419683289bca44f26f491389c0b66f039cd9b5201a402522abafd60f2ebd49d6b079274aa37546ca454ecb9d963b347649a0f137603b435191bd24565df4900915908623c82bffd90d291641028ded1bd2ffe597cc868e931372473e7658ecd239e10c4764946123ca57c2b2fc9bd11fe3b3476489b920fa51844dd80e7137a05f4b6896c905a201e49329b6510b63eecb2f51bda37a3b2c7668ec9341e26ec7c1948b048240d4c9251bd886223fc2bf86a3237a40ac25e89b932623f7484d85870b1659ccdb198e2a05b26f4ab696d0ac1f583c9b057ffaffe4d8298dd361180a4c6c99f5423a06a2704a11902d062a0c5cce5502da84626e481689c1245626f4d5d974d2dc9480681a9422b26364c44e05583a06a40b29ded03527793af64b789c09f3b3e744e05053a0a62702d46da8d13815a1e81a9686a5ab4b544e055cfab9e27028e3d1c713816d06da089c0b08361044e055abab562702795d0351e555e26bc489c0a5eb4bd44e05acfb59e2702c25d84b138160cec1989c0af475e8c4e05775aeea2702b86d70d13815706ae089c0ab5f56bc4e05537aa6e2702a00d0352801453e8a789c0a11342244e05093a126270284dd09b13814e563cb89c0a59f21ec4e05445922a27027e9c90f13816b8630289c09feb1e0c4e05b6390e62702ce3c94b1381408e4c389c0b1e3180c4e05423a8465ffc6028bbf20064cfc4e098f1199a3384168922b188a26f481199c71b366d8c9de8e47056e0afc5ab84c300ee3fd48c39ae11fa65114967939506be0d9475e8d1d177e2d5c7fa8865180a27049158c45137a560c14282e1324a09c46d58d33240226ec60c8d4722e2517cb8c979b29516d8e4e09023338e26e491589bd20fa26ecdb190c12d0e430c43c8315233e444c4df99193711671ece389c0a04709044e05423a846270491589bd2e9a0b44120902333ca4b3c4dd99d30d4610d42ad96e511fe42d4a909807056e0afc261886534da3c1477a92313431508e4e082d1245626f418a83172846423c91299cd0d4610d4a6589b8b26364c4a8c9035215264cc26096b505a2216c92990a70ae61a8c47f843523da6e24bbc8e852c2e1b94c5d8f5110163bec98497eb1e964712929d931206a26ec92988792a3264cc84f9035244a42a284fc573213e5cbc79e5933a06a5b248545519a06a42a4b64903510e6253cc8c90a9244a6e22c98d0352152263432e866b0cca64c4a8c50a9ae7e6432734cedb1dbe39a29fdc4c300fe26f281ad22b229e26e2723d48b1c8e39340399034a5a3215c9684e85b1a63a12afed2652bfa03148c45225a77a48944dd90a7137a4fec30186052ffa42a43c1993336be428c9b686eb2c4d6d7e91289bb137212a49de90a7137a2634c0393fb0c061814bfe885b21521e0cdaf913b26d2209c4179abb0af610c47f6938f005e626c8cb904921ce2594a1795c0b26748944dd90a7137a4ef49fd86030c0a5ff44c690a90f0644ec9b49b5f095226e41b09933244a26ec85389bd277a4fec30186052ffa2634854878322764da4daf8f83005607d4a0e92f4b26764cc7c496fd21464f84c7b50a9a7f6605c85492251376462c4df82cd04564b041db937735de69f4cac9b0aa58326fc11582cd244a26ec85389bd277a4fec30186052ffa605c25489b925823e34b4292971cb641548cf941d07a221cc97a97e11e4615ecd6b52c1937e08ac02b82cd244a26ec85389bd277a4fec30186052ffa26e4960919f137e216c91289bb214e26f49de93fb0c061814bfe9807131a12a44dc989b10e65614ce99ad30af610c47f693930d12163c2c89947113556168cf93bd244a26ec85389bd300e26e443989bf076a56141158057059a4fec30186052ffa605c730918b236a6dfc91289bb214e26e49de89bd27f6180c30297fd20d610c4a4b5b7fa1fa6dfc4df8f891fd6505c7bd96bd1cc639fc14b835f32be55eadbfd0a30862525a8dac9bf059a216c91289bb214e))) (q (ReplayFast.packedGroup 6 0xd94a0e8217137215cc9509b6305b6605c95c9aa92bce015c83489bb23225e44b8899b31f5654ecd6a8123027a5c9c12999c906ee0f3c148812d24895f8e83082db2fc63dfc7398fab1f1a467cda09ab72a6d413e8308e6920d226ec016904f037e395c8e398f2a09f41848a786a3137215cc7ee9b6305b64ae402b9aa92bce41a44dd98172fc63dfc7398fab1f1a467cda09791209e4764a459774a3b308ac8ec4e69b5c263c4bfe89b90d4639a2acdd59b20c14a8695089b9326212a47fa914f35524fe4dc49227237a4b54bfe96712961515e83092b787664ada950d061137e0edc02b92a1038a26fa8a7d22520c164e6830818501c2022cc9c51bda0c248948de5061a0c2453c4dc5061a0c2515cb0d89bb01ce4d84db1990d13725044895842311de47bc72a8ed525a23b6c2a18edf0b966ac4c7d91272a6e4a3436787190aea51848cf96a7211211f409392612dd6511442b9784a5a34b44c8694112256586c4dd945720c226e48f7905136423b540738e5511de108cdb196eb10ae20dca8492630a7a580cacb919b321a5044895905136c64b448208ead2fb9466e8cd958b20614b46c8694112256515c83089b91daa23bcdb18fb12dd64b44aab8fc90d22161ca08945720c2586c4dc990d225647bc4dd905101ce395421188ef1f6263ecb7588371f3a0584d908ed536c63e9429e9a6511de108cc8688cb11ee4af43b987170e3a1c7c8cd8f812bd66a3485f84e8b4cb580c8189a6522024674bfa52d1a822515cb0d89b9321a44ac8f789bb01ce395421188ef1f6263ecb758ed523364b447c05031a3363e0422c9030a0a33b544dc941111de108cb0d945720c226ec0739b63321a41447d880c5018e63ec80c88571f3a555c3489b2d1f765124ca2998134ca3f24880919d0b0e5fd447b914ca0a3586c4dd80e71372515ca08990d084623bc828907f0a866e1c76a912b2f8e5baaaabc8371f3a23bc2119b632aae57bc78585d12f12699276ad61b1376039c4dc94571daa41846cd941123de39549b08c0526363fdcaed952d228266449928b4520065aa45df8bd1261e6434895923911de108c68f8ffb1836550c25584a709524fecd4490fb188e356c11a962132e62d5cab6900724664144cf6983720fe3f0c2a191509cab23bcc868e550e2e1c74d469b070956128ca3098acb60f395438b990d0e3a6a34af587770eea1c7c2e78509360e23bc2119b63208250c4d8884e922c63ec47ee8fa5273614f478c919d211249da8b1d6a722c664328f7d61b1376039c05f91ef30da5044c86912b2c36515c4dc88ef13766ca4073819528723b5c8f7917b0a0e4b44b755411ac3626ec073990d282202fc0ca91ef10be10d4c368fe128b6567c7d79099364e16dc94c4fe1b21a410447f8fe10dde6d8cc2388bd0b6e452a820d48b208164c6a4599309f87522c7e1570da9165c32c79d48b31e55e46a459790b42f522cd0b5227a916489a75ed48b1d793e76a458f9ca853522ca14526ba91649aa829d48b20a56b8ea459ae313813e56a458f94b51b522cd4652d5a9164b52ae7d48b2b9d471ea4591c6b683522cda0578ba9165e2ab4dd48b2d355e26a459788a1fb522c87e5acfa9166b3ac19d48b30655706a4595c0ab5f522cad75537a91654da8f4d48b23d1453ea45914ea113522c8445093a916424a9cad48b27294b3ea4592ceace3522cb385445a91651127e9d48b1fa541a6a459068b5c3522cd704ff5a9163fd28ced48b23396d8ea459b62b38f522cce35673a91659ca93bd48b24ed39bea458a7d13816aa6a459aa8b1e3522cc7852b9a9164ae28bdd48b13766d8cc869041308e02b4197832d2b3e45ec7378faf06f64eac7c08f91359644942db90cab0db6434c3685b136253b5ea4589bb36c6643476b8edb1dbe5b6c2da9845015a0cb49415411a8ae5044ab8948b1daa4d84602931b1fee586caed952d13764504cc89325199a55f468f90611b362d1480196cf24da504491c8bd1177e3fec60d9543321a41045ab92a71f7a676c906933d28ee4d5c81388ff1fc26104af05061ac3641848f689baa0c3522cdb1990d2082504437788ff20c256ac46385ad0b46221c4468fa4a0c3504405f837320c13b5676a990ca8af643476a89beac37643476a89bf2c3608aca2b93fba7f63f52b0dd48b321a4104db1961b208e1bbc42b8ed5137e49a4bd7829f2bd2424ca0b82c904565af2b0dd48b321a410493484a91daa26fc42b86ef2f5e0a7cb0d926b2046671c8ce919f2bd26d8c164880f0456486cda989b92baa41c44e055d5abaa50747d092f52c7e14f4285850d27dd586ea45919f321a57a476a92692126505c90d5299a7564492a96cb572a594496a459b63321a4104892552da6c230145a29543177e54b2931c9b9084641fc7e496a724c63eec42b9980af8f1c2cd1897c6b5ab0b94d6a92989cd323fc26084351cd2586acedd9db1e9226fa76fcedf0a864d3aa45d48b04825a1ca0083153396522c0769200a91726eca45855b048248ac4de8f831c92508cc0b8f2b3276674c7c48fc127ea5b92724d48b05a2090491589bd1c92392cbda99cb34a55c76168802b2e3954ce4de80e72a653a76b678e9c9e033c0477f84f8a7f315cc9fc8eff25d93a1674289b8a4db347c4df91051d396a564dd8c1b35295c368278f7f2e1a49b2801c9b9177e) (q (ReplayFast.packedGroup 5 0xb9c47f982ea43341848349219137e63c44de80e700f26d94254885b1fea20949b496d1018e39347e782c0a4336d94aced06920c263c44de80e702fa429c03c959d24ca26e47dd9218b6cb205cc789b6531e23c744df9757086a29ccb4d906131e201e44de569ba0c241a4c7889bd01ce05f49328fbb2d363c047425757a0d241844de80e72ead3c76830906931e226f4073817d1e3a3eec03c92649e3b12a478e870b14e6691aca1d94321a5691e834906131e226f402b890101ce05f421a9a47305268c47d780792da23934b8e91f5202e49944dc8fb1069e0d2c816820d20ee5a740db94b50de262e49104f1da0c241a478e8dab0e164fc44df82db31e226f40be960f01ce58c402b8d1f1f2a45c4db187150e263af4d0b8d9b220a6a4c832927f27ee01d48c49797273e06dcc6c970d052e398cc9c9192b52741a483098f1086a1c2c4de960f199a6a4c6238c0516ae51e499f95db32ba55f460d80e702fa510cd4a994b1d023a74ac992651f7641a4c788b570e16333438989bd2c1e45046028c4713725c14c6997f32ffa53ec90693a52a3e50a2ac9d06100f226f278ecf1d20d241849f889bf31e226f40be87150e263af4d0b90652b26462278ed06920c263c49f889bf137a1c543898ebd342e039c0be8f1d1f7626e447f843514e6634c84297fd11763c049354f1da4ca564c8c453f1a0d24184c7889bd01ce5d5c4dc906120d223fcc788435137a039c0be93f120d24184c7889bd086a5a6c53980e702fa3c74bfe8f011f7601e493253f1a10a3eec03c92649f2b41a483098f10e161c4c38a8a73137a039c0be836113720d6c43c83050606462483292651f2a3eec0cb843511fe634c84297fd29f615741688f0127e2515c9da918d25116d968349061137a039c03c96d105a26d9275ecebd212541a683090692d9241844dd922520fa26e2a14cd331a7650a295bd06105be4ada849d09324d539368308e4d1ca203c48165069937226f425389bb0d3e41a489958f1b1e26aa4b7d89b8b1e341844dc857331e26b84c0b92a135521304af3914f22be5164a8488ef272a4b3c36795af307a3e748f489bf2f163f4c4538f0caf175e2c87e8fab2b9e4674ce388cb2f3d47a69509aa923d2229cae0514fb5c263c48a789bf35526b8a8a7d14f13724ae4ce9954736c65efcdc452b9a0c241a495c89b90ae66aa4af398171cd23a244dd813f36924a22734d0611cd20b6c8279b3b2572015c8a789b90ae66aa4af386a320d226ecc0b92a11f3a3f74bf18e532a9245fca0e83652322467c8ce99c73066049cae781452756232ca628f7921ce21347ce84c1328d4646830836306be) (ReplayFast.packedGroup 4 0x26e4830906931e25b242b986a3359d63c64de90612d9241a6834906131e226f40be80e71f1257f47dd9793137e54cc21a89b91dfa43d4c678f852c1e5424829560fa0d24184c7889bd2c1e05f477e80e71f1257f490c98cf009648ec1b092b7032e0b448c64efda0c23e2490c98f1137a01d40388efc9f134184c7889bd00f241a483098f1137a48644dc83031f1205f4a99843510b6039c93290f51f7623fca65954534620d84c5e835b0dca650c21a870b2f89650e0dc9942af2741a483098f1137a05f4b0780e724325e4c93a843510b607141b082db11fe42cc834906105b648641b081c531e226f4073817d2c1e015cbc9975f24ea1c2cacd95ff03fa3dfc751979727a542ce859906d0ebe404c3a6506d83fe00ac836934d2bf141b6834906131e226f40be80e7137254cc03c926521ea3eec83694aea16741a483082db06c20714c7889bd01ce05f4b07805724765e4c93a90b32c3a07f290cd219103e56748309069243263c44de80e702fa447c9328fbb2a6626e47d8843510b639bc4df9673290259cc47f9b632bed447e83098f100f226f27d8d06920c263c44de817d01ce3ec403c911ea4334864db284a910b663c48309069137a039c0be807924ca3eec85396d11f62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000800000008000a000000004000800088024000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000800000008000a000000004000800088024000020100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000008000a000000004000800088024000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 74, 77, 87, 91, 107, 122, 157, 159, 175, 207, 229, 231, 234] 0x4a00000800000008000a000000004000800088024000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
