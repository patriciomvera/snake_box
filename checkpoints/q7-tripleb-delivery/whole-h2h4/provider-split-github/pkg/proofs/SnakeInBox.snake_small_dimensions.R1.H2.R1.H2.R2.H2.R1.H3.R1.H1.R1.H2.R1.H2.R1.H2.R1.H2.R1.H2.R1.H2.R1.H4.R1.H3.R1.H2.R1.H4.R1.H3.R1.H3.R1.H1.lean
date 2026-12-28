import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f821) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2744a815) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635469893)) (.fork (leaf 0x18628c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x102139) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2744688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x18620c21803)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x17a2744d895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021f43685d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1cc29833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16625449883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e635c69893)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de33c6588f)) (.fork (leaf 0x10c177) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b42682d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762dc59833) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21a432829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2844e895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233448851)) (.fork (leaf 0x2022043e879) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1822e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc2a835) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227448821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1941a825)) (.fork (leaf 0x17a2e45a835) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1151c5)) (.fork (leaf 0xe21b43282d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x19a2b44888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x19222424809)) (.fork (leaf 0x1e62d459893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da334658c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x15a29451825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c23646b899)) (.fork (leaf 0x1a626c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f62f45d89b)) (.fork (leaf 0xe619431823) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d432835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e634c49853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d19b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0x1021c437869) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ea2d452835) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc59833) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae35469893)) (.fork (leaf 0x14622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1171a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f636c6585b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635469893)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc34867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128820))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3446784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec568ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0x15a2744888d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be344678c7)) (.fork (leaf 0xea1942a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1e636c698c3)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d6394718c3)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d44a835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca19422825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b839) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae33c63847)) (.fork (leaf 0x10216d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2cc51833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17a2844e88d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x2022043c841) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba15429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10115f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1722dc54839)) (.fork (leaf 0xce19431843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c69853)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x79072)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5388f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x10e1a1) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xda1a432825) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de37c678cb)) (.fork (leaf 0x104177) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2744680d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a432849) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c234466891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x101153) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2644a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39837) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11519b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1a233c66851)) (.fork (leaf 0x102a03) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4688b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12e25449883) (leaf 0x131832))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be36c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c48821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c698c7)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61b43584b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x13a2544681d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x14624c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba15422815) (leaf 0x5)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439835) (leaf 0x124898))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e821) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc32855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e6354698c3)) (.fork (leaf 0x10ea1b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x87)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b62744d88b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x120890))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2b44688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12222408809)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234467891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2dc59897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619431843) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1e635c69853)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2c45788f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda19422825) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021e43b859) (leaf 0x12789e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a432849) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043c861) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da344668c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be3746d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69893)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6b056)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3746a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21e434867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x17a2744d81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x107607262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b435865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x13a2444688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x102159) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e6394718a3)) (.fork (leaf 0x11219b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a233c66891)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1de2c45782f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4768b1)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac2582b) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x18622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d439865) (leaf 0x124818))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10c15f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1822e45b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b632c4d85b)) (.fork (leaf 0x111195) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c698c3)) (.fork (leaf 0x15224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c698c7)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe21b43284d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2744888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x15222414809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d88d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16626c49883) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de344678c7)) (.fork (leaf 0x1ea1d432855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e636c69893)) (.fork (leaf 0x15626c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2c45788f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x16629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc35867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x118a2f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x12622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1161a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x10415f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xce19431823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722d452835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xea1a432845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c6588f)) (.fork (leaf 0x108177) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1942682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44680d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf21a432849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422744a88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f879) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103153) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2644a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17a2844e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c2344678c9)) (.fork (leaf 0x104a07) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61d439853) (leaf 0x122894))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c15d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b62744d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c69897)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d459895) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x202304588a1)) (.fork (leaf 0x1d61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x85)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda227dcb8913660c944db44f9868e13de1ad835706cd13d604580de868f0c2c217434186820d1c1c044f39ffa4032210c4211ced13c62108e7489df108473944ed884239c2275c4211cdd0f7e1ef8d9289d30f7c6c844e787be363a272c3df1b19138e1ef8d8a87f70fec6c244e187f6360a26fc3fb1b0113761fd8d7e89b30fec6be43fd87fa359a267c3fd1ac912fe1fe8d6289630ff46b044ab87fa357a253c00b1aad102e2058d04894b102c68144a38816340224cc40b19fd0fe61fc8ce487ff0ffc66a449787fe334a200c401198d0fc62008cc487cb32dc1f283f1195111261f28ca4888f2dfc453444596fe1bd2219cb7f0c090bc65c082f082b72e040ad40af970202ba056cb81015902765be809c809b2df4026443192ee2e2a217c3c5076510b63bb8c190ee910a63278b6b1065109e3bd86ed0e89109635c86bb1731108e0818b86884339ac0008e6c88371fec3fe87ff10020e1c4b6896f173100b65c38101005a041220cca5d14be0da220bc745181e1d0a208ccdd19be026e300809b1711100e30d8b8a87fb356c1ce8d5c87f735e43818d7a87eb35a45e38d6a87d7365438e8d9687bf361c1d38d8887bb351c6a28d1b17823472005cd09001610142058d4107ba33d46828d150016102c1fc8d4107ba350c6948d2b1a3634746888d03082233ca1eecd331a6233ac5df8cec8017105c20c840b1a0e101467c840319d20ffc66d83fd07be0fac1fa83fb07ba002c805900918d5002e0058c7887bb0f7464343fb87f632421fac3f5193d0fae1f58cae87bf0f7c65f43fd87fa333220ccd091a31105e205840507f234b46978d1b1a3a342468a8d0519ee10466728cdd1772337a1f2c3e519260e6464a43e587ca325a205ccfb074233f2202c3f90806339a1fcc40508160fe41f883e5197232ec6598ca71952328c64b81db1929102e2008cc8880b0ffc66b4403880610041fe8cca88070ffc66c44019982000c66143ff999e0e6c66843fd87be0fe465e43df87d60f7c65643eb87ea0fac64e43f587f60fd464743fb87f60ff4804900718d10ff60058c7687f70f7464243f987be0fc465543df87d60f7c64d43eb87ea0fac64643f587ea0fe4803900518cd0fe60058c7487eb0f7464143f187be0f9464c43df87d60f7c64543eb87d60fc4802900318c90fc60058c7287d70f7464043e587be32241f283eb20023ffc63043eb801631ba1f2c3dd18f90f7e1ef83e52006400463143e5801631c21efcc7f07bb2e0463d400b96fa31b2004c009181a002a1edc0091816002a1e9c0091812002a1d7c009180e002a1d5c00917fe002a003c00917d2002a002c0051752001a1d3c005174e001a1d0c005174a001a001c0051746001a000c0011742000a1cec001173e000a1cdc001173a000a1ccc0011736000a1c3cb8316fe2e521c0cb8116fa2e4a1b4cb7f17062e421b3cb7d17022e3a1b2c00b16f600221b1cb7700150d865b9800a86bf2dbc0054359969a002a1aacb4b00150d4e5a4800a868b2d1c0054343949e002a197ca4d00150cae4618006864b23040034323917e001a190c8bb000d0c7e45c800685ff22dc00342fd9116000a17dc88700050be6441800285ef21f400542f590f2002a172c711000d0b86387800685b31c3400342c58e16001a161c709000d0b063838006857f1c1400342bd8db2000a15dc6d700050ae636a8002856b1b4400142b38d9e000a158c631000d0abe3178006855b18b400342a98c56001a14bc629000d0a1e313800685071894003427d8c46001a13cc621000d09de30f8006849f17a4001424b8bce000a120c5e5000508fe2f080028467177c00141fb8bb2001a0fcc5d7000d07de2ea800683eb174c00341f38ba2001a0f8c5cf000d07be2e6800683db172c00341e98b92001a0f0c5c7000d077e2ca800283bb164c00141db8b22000a0eac0070b1e00120e9c0070b1a00120e7c0070b1600120e4c0070b1200120e0c0070b0e00120dfc0070b0a00120dec0030b0200020ddc0030afe00020dcc0030afa00020d7c0030af600020d2c0030af200020cdc0030aee00020b5c0090aea002a0b4c0090ae6002a0b3c0090ae2002a0b2c0090ade002a0b1c56b001105862b48008829b159c004413b8aca002209cc561001104de29a8008826714cc0044131880a0022097c401001104b617f800482570bf4002411d85f6001208dc2f90009045e17b800481bb0bd400240cd858a0002065c2c3000103261608000818f0afc00040c5857a0002061c2bb0001030615c8000817f0acc00440bd8562002205dc2af001102e61568008816f05ac00240b582d20012059c167000902ae0b280048153058c00240a582c2001204cc1330001020e098800080ff04bc000407d825a000203dc0cd000901de065800480eb03240024073818e0012038c0c5000901be061800480db0304002406b817e0012033c0bd0009018e05d800480b301fc000405580fa0002028c0770009012e03a8004808f01c4002403180de0012017c06d000900b60358004805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17b41c3409f813e3f82366c09f1fbd19fe33f8b888d97291c5c545e7806a0dd40148b85080603e42f3868f10ea1ae235fc74d0eba1d022d8c5f30b611aee0a582b30bae070c106851504011ae612c8bdb04a919ce17f831f1209198e435868e8c3f198c339861f0d4b305435146979262248c48446938cc219c4350467b8a3a232c48446218e820b1439f4575855215d230fc6630ce61a822bac575070d1876162851c8b2f2e2c2cb87b30a7d18162bc8b8d06ea100c5c58a47006e00d45c2803b005200ac00183990cf621d43028621000600ec01b8035170a0dd420180f91716291c01580290cf6058c43a8a211456187c2c589930c391886310832e8d1f29242e185e88c43214c12b81d1042614fc38086ff167e18843f9461d95721c6c3a086270c3919ee5c58a470806181412c8bdb04a918165c58b85108218e42be87170b0e140c5108a2b13261ab4354860515721d0232cc6350bd5162e5168a190765161e5c285530afa28b41d9437586ea2e322bac58b065624122b3c64511921a3448482870a390dd601b8029006a00ec5c3856f01ea00e401583990ace19642ab8b8500062ae41ba867b04aa2f6c12c45678ace155c55c8b690ae9159e5c3856f01ea00a43478b8b006a2e141cc800d0ace1c5c55c85868d1f09545ed82588cff0e245f6838a8cf72e2c5218ab9015e2e1400188410e2e166c3a082c50b16162445883870bda161a2c5c2a90b150dd65c58a430cfe0fb41ba825517b6096233bc3870a3a231c449890a86eb286438b83750e8119be3be87748cb32ae446586318e362b4c317caa518be2a8a316c77d0f022e6226dc3af09b517967c2845f1f0d136e24a8457096e136a28bcfcb0a2e3f322e6c9511832253a1bac7810efa2e2c5108a25145a28ac5c483b30b260d7430289d513de2e645af886703cf2b545bc40b1923224ac48440af920e312448240ad93de2e6204fcfdb07a63f7204ecb8b167e17344ea85470bc9006601a8b85013602b45c3840303ce18b401d801b005200ac00685cb0afa0cbc4298257038602bc43880b10032027c04e8375170e28f42e185e88c5b009c0158029006a00ec01885790ac315845c245e98bd22e1a2cbcb8b0b222cfc2cb462b857e0b0439e41e78af2079a314c7010b21189e5c387570eaa17a2312cab911961c9455145e7970e170c2f346238f7a1eec1b446218b22151c2f189d48b2326442c8461f970e19a433c86a08c3b2e2c3be87810c0a164c4ea89ef1732186e5ad8b788c0b2e2c3c0877b0b26151c1c341e7815a2e1c5248403006a2e1401485c30bce079c43a85e88c07256455f89088c032e2c4c4853f167e151c3f982c3070d17a634d8c250d39179e5c388650c721a6a1a2c5d70fda0d1459e8b988bcb178429f87f30586178e15883868bc31edc3d98368865f0cbc5c245978fda273c3db87b311660da22becb85108218e434540ad815a232c55c871b15a62a8c5528c5f171902b62ab80ac85ef22cc3808368815b2e3417b856f0b2e15f407a87010159177e5c58a3713ad177638d8aaa815b00d45c2809b003600ac1cc800d171602b459f80b10032027c04e83750afe28dc4c485cd06d10dd61d8837507691766159873e8afb00d45c2809b006200ec014802b004e158401482f70ade00d45c2809b0afa079a2cbc035170a026c018803b005200ac0138bbd0ac200a417b8bbd006a2e142b7809b0afa079a2b0c5cb0b2e21042b04591931e0da22becb8b148600dc01a8b8500760fa455c8399001a210438b85670afa1d04159874f0e9a16441b44581921216042cd45d78fee30f43f745d5855a0b641c345d38eda30bc3b745d1970a1a242cd82ad05b214742e445cf92ae25645cc45c9870e22744824597970a0964211858390a60cbe3458c250d110bde5c685c90b2e155c5c58b3f006a2e1404d856f006200ec001802900560e640f380f701ea21bc29f87ef0f6e1ecc0e8836904ae263c42985cb0d161a2415682f70b9a0cbc36586cd0b06196451b86548b9b2e2c45989ce8b9728b450c83b483cf09540f382588b93155c5de85970052070c12a45c790a614d22dac2af070d16c62cd86e50dda0da41c388d11126241a2cdc73f185e1cf22cbc035170a026c2b78399001a2e2c5c6856715722e3438b85868b2b0abc28e8387064a24122c9cb3516762e622c8c8c70b1f22cc4a3458d887a2fb421f458b864a0e1a2c4cb8b13ae315c4e8458795a6232c5b38419155516164a48c49128d154e5c288410aa5160616c851c89f713ec5c4457f932e1edc31f85ea8afb1cfc3a5873c8af726541b445798aae156c2bbcab90aeb1c6c569857391962a8a2b8c7af171914ee1e9853a8adf18745c5456b852a097a2b4c7af0a7d159e4c8863d0f7a17aa2b2c8410e4a15422b0c553170a108c1da8639145a1a2a2aac8c7112e241a2a9cb851432191434545518b562ae439f454f88721104055845b0701151e4e7832113a914fe59f87ec8a7b0e743d386e50db914e65c687a716462c1a29bc39d0dca1c8436e45358386097a299cb53163a2b145ba452596462c9c1c24523971a2c3462c8b088a432e1404a826b01c514764ad8955070d146e2d4895b121514263478b848a0f28bc51c8b988a0b277c28244fb89f626dc282c9e3070d140e3498b848a03039c27fc10b021a0e0227ec97512f2) (ReplayFast.packedGroup 6 0x1c2e5598aa48e1318dc2cf85988e0f18d431b83688e0b232c5588aa48deb2e1c306869d055a1fca232cf8508ca3e1a379c771058207ec1c346e9970e0a0c157869c8db726c45c442c18eda0b043b846d990d61c043b646d7971a2c146298b0c810b0e6c36b808501011b5e031806b04011b565508c3315511b4e52a8a5706d11aae35583868da30fa41da46cf89fe011407046bb8aae0ed2357c1d7031a155c14782548d5b071c04046a791ba238c1b4469f893e104c21c4693881a10ec348c45b08ba0e0233dc6cb170d198e5c3869f04f21a6a315c9b31711089611283808c53025406f460397120e1c2f88505137117461008bb50409172e0a2858c8b0311740a2843e821304242bdc387000a13fa2bac9970af515564688368803315e400c45178c76282a0f3cfcb1f9a145c5928b888077202c4028b98807327c44f68386806f14541c24035901e2e6200cc019171900a64e98b8a80332b4c01381e70062006408385c310d600a43bd86ff0e361de2014c027006200640f381070056170c01c8037157221ac01a8b850b9600ec00183990aea00a42e88661171203dc51e88c90b021812014c029006a2e14013802b000600ec01c81e7006200640838ab90aea210442982570f72172c2e1886b0732003c0068603083219ec35486910c7603dc5c4855506d21c5438087790e721b72302c51d1211180e31a86130bd615fc4cc83b08aeb2e142e58575065d17b66e68de28bb338541148e168baf18343f945758aea2e2c1ba8619167e29044ea45c7913a0e1a2cbc9d91842274a083c107170d079e0f38b8c8b2b26ec5c4423f847e0ad41b4434593b2308c4eb42d9970a15d42ca868883cf165c0f38035170a00dc01d802917160d14435861905b10d162cb86ff0062009c00c8b87021221bc3bd83450e3610b216ccb3f0dfe1fb43f785690f720b6412b88531572166a2cbc1e70b8e0e6400186cb10d62e2c30c85968b8f079c5c58031004e00641cc8003170e04244378a430b2e18441c3851d11620fa446585cc8b6317b42bf4297970a0ab414b86888b2f2e2c20186290b2d161e5a885ce8acf173c48442b985721762201cb8b167e151c4ea89cf070e22cc15885e10fe50d165c382950211084e4b3821285273ed41d78fb683cf00a401a8b85006e177c00c8039006200ec015802703ce2e14001834505262e1455c87170c421d043be87810b861b2c43286390b020e1c5c588b10b0e2b5433d8a211456162c2c98b99132616c2149cab90b86100c3bd862b0d722b4c14682930edd100e2eb8ad30d962e2c2e1840283cf00d45c2802903ce159c429857d0b8d159e013803100320d1401b8035170a00ec0018b8b0c060a3c14682930d1e183c5698ab90d96170c2b384028c0700a40f386b88bbf2104429857d0b8d175e13b866301fe1ae22d8c9eb13b1161e2e186cb10ca18e4201858184ee0a1c353457d97be095a2b3c77b0c561dba201c3870a3a22c44658952868b2e1c147810883cf00dc01a8b850076000c01588410e2e0d14365857d0b0e219431c8a21144a28ac2818b8917161ab4354835d157218843a083870f0222c42c989d913d62e640048b5f03cd0d16018802700322e1c147810884271abc52840f982122e1a04ec387113a26ea00cc09d006e00a401a803b003203e401c800300560e6410980f9005600a401c80370732000c01a803b013a2ae42d8421395722e345c285cb0ba22e2407b88c91212255c30182130d7221bc2b784031092214c428825703a20d1437f851d052e18143f944038ade2e1410986b910de172c057859b0806159c5c480f7119224242c085d70d761bfc2ba851d0bda0da44ca82f90bbd181659b8b3d0b9d174605785fb0bea155444e8567070e0da43bd87150e85160614b85808acf02bc2fd856682072e1c5de81028b63084c2b78b850d722ef45c385c30b620a4c2f445b194822e2a2b3c5f50aaa22741b486df070d100e2e585ff0bf22e242d880f684272e142e588410e2e18143108b890ace03de1da8bf90761027655c8027005600a401a803b006203e42b08b8510de100c0148031004e00d45c2803b0732000c01580f90d26172c2b0821310de15bc07b885304ae2e340e8809c81ef009c0158029006a00ec01880f90ac203dc2e84403970e100c2e185e914822e2a2f3cef11e01160e38d8ad3119618ba04ec5e70139084e5c28bbd04262e1c2c182568d9b3d3c1d58f508ba32e34013802b005200d401d8031007200dc07c8561170e2ef45c28399000615bc14d85cb015e0034344859b0ba223242bf890912aa17542eb870106d20bec38d8b650d4b2b4c55546719fae1b322e8cb850b961a2c2b783b507622fe45c486710ba2092c3f98b3f17151a4e013802b005200d401d8031007200dc07c8561170a172c00183990afa2e1c2b78bbd0aa60ec41da8bf917122e142e588410d1618f44348ab90ce3166c2e8855506d21c0415a87f68c4f2e1c14a81028c3f14144e94605908202bc2aa889d0bf617d41b483870e3e18822f3cb8b0a7e2cfc51b8c470fe60ec41da82c313262fe44e98505171102765c5809d06eb26244c983b081f300dc01c8035170a00ec001839906ea181436585e7171a1b2c20180f90ce2187c2ab8b690c4d19c633086710d4a1a4a313c71b15721d0431086270aea2a9c2c484190ce6))) (q (q (ReplayFast.packedGroup 6 0x393421044b19c9612c224cce4909311ee6722849689d7254c27587b91c8621bc72947b98f7239824a9ce2d129f38644a0ce03126337bc495cde10f7f372c271cdb709b30fac6d244ab9a9610421f5c7ab07d6138c26c8d6d1a9212aa1f5c3eb1b311eae69a84f39a16347a1f8cca307e1129665083f0881713cc20584a51fe5102e2058ffa89e713cc3d584a51fe11eae2058ff885270a4c7d987ab1f550a4e1498fbc8f2b1e547d887ab1f511e561498fba89e313c43658f4c89e31b347ac44ef89de1b2c7a544ef8d9a3d5a276c4ed0d963d1a276c6cd1ea5139e27384ed0f423a52276c7b51d45139e3d88eb089cb139427387a11d25139e3da8ea089cb1ec475744df89be13943d08e9089cb1ed474f44df8f623ab226ec4dd09be1e8474744df8f6a3a7226ec7b11d55108621084dd10de396a26ec7b91cd112c627884b110de3962258c7b91ccd1266277849910de395a24cc7b91cc9125e276849710de395224bc7b91cc5112622484e7080235c426f444987d63672208c41109ca13742588d6e88230fac6cd43f189321e54208849707e211243df492394b61bac3d386dc8fb7290c5c541098c322e1c2b7861102111c2639086a706d216fc38446ad8a3214543ed41538736029c3564135873a060c0a981348be309a40a482048bd70e6c2f885ea92430e6c044808090732ae42b9467b96422c9c591883908810fbe49083ef0cf524864f983b6923b0e74207813f02691d2e3bf874a92330e6c053808090372c8440d468f83ae0a3c2ab818d04c11a361cc87088b9711742e5461b873a06040aa81348013002430d457f873619622b6c68f170d158e1cd857e854b0a6c152453584d614d2264c4c900120f9c2a4856c89432e143468c1d0a050f2e12b8bd104b505b61e583db094215042b14145874e11740a781b3028a05b2081c103020d151e2a38b8a819f0e840674881800e22021c2c38517112246000889092270ebc56f43d387a62d3a462c0051189240e1ed856281c7038c5c2468b8d162e12344c689170924063468b848c670e8431948ff93722e2247bc9d1171523d64ec8b8a91e726d45c4415b8e06056a163c001058d23c64db8b888bb7000c2ed48ed873a04d21c1c38317110e261c48b88871b0e345c444078756101a1c5c38b17111c4e1d3871291d70e6c04040e781ce2e1206fc0df170903860708b8481cb03945c24033873200ca180c005060123a61d3816c80f3000c03c46dd873a1b7215bc007056d23961ed8b7491a327545c548c3939e2e2a460cb09171922fe5868b8c917b00245bc48bb960a2e3245ccb0f171922de5858b8c914f2c1c5c6410182022e1a350c6a1170d1a8e1cd85ea8d371a6c5c3469d8d462e1a25fc69d170d119e004856c88c311842338b9689471c6c55c8742880312fc2518d4f1aa2351c6a283dd114e128c6a783dd1a8a351c6a886b11a6634dc6908d090801229e5c281131a6234dc6908d090801128e25188a7116e128c68484011a46342c24c87950822125c1f887bf089232845d78ca2916f128c68e8d211a121002453cd1b1a423424200488f83862236147826080733c5401c8f1691170c4c18c836691130f4450883b4910f371c3c18dc8882b10541b34105820a2e1a2ccc399119a17042cc4885954e312c54f47bf8f7e32d20f3c1e71fa1220e0f38fce8947128c69e4411882233823cac79519dd21fe0e6876a840f080c5e4820690fb133425e8b9690f7228c4dd43499daa0d2476b476b87360d6c3b548799c2a200c70b487597120b6c17c82ff088d21c678a89e51e2d21be728829b1c9d21a67118e1517ca385a422ced512ba3b5a41cc2d7171120ae5598710904f253c22888b517151cee28e873b070d208658e8b171731206e5918b2717120b5c21c4819876e2fc41d8481395a61a9c54f480985ae145421c47e793c227745cc47e585a6116c21e47df970a039c5d680e28fb72c2c4bb8b8887770efc1f083ba8fab186429f47c591b21f0e2d189068e431c84393836885370a6c4388b868f8309bc12b47358c321a6a253c17d04ad10160a585d087fb07c40fc890487270e4c4f28b8887f71cd439b836887f30e642cc43f58e621cac1b443df88b21632005c3f50f820f7c1fd83ff1aee0ff40058d0907f2344425383dd1a49002e25383dd080a34a469f800b1ab11f061f58da087eb36cc6d887c107ea368a3e0c3ff1ae6138427484cf87d6367a1ffc4cf0f82128c69f83ff080a34aa3e0cd55094634ec6988d331aa6351c5e18d4489470ffc6938d0908030f9468643ff87ca0fe468943e589461f043e183ff08021efc1f247c38822338a3e0c79519e11efe65885c519651ee672e80071cbd1ed674b80051d311ec675288cf1d4d1b2e3658b871e860fbc7a246cb9e861b2c7a247ab9f462aec7d241e783ce2e32252cfed07b63fba205cff500123fda202c3f91a2e102c3ca840519e90fe625287ab08220fe23d5c79519e5104666e8411170a025c66f47a197163a2445a8e8a8f2f10242a7479599d615bc67647939a8a351c36486c3070d1e2e7678edf1dc23b5476b8ec917ee3b123b5c08d01011d8e46b8a190b42241a3b0c5ab143202ba3abcb8d16421e7c586474b8b4a1d1a39dc89d121d1ce65118a1d17311c8e3ff87fd0a391c3e4af870e8e232a9c6268aa08e1f258c1c3470d94a6) (ReplayFast.packedGroup 6 0x2ef437a42e583862e2c59f8ba706a61f6c51f8a33188e2c141db8b8907b22c6c58a82e50a0a00a43088ab90e750d4e5c58b3f15a60d4c5db8b7a8b072ae42c14bbf9cf20b6c73d4bbd971614145bc87db188e0edc01483d90c221cea5bccb7917152a965c586191482151c46885e30fe51bd65c483c9012a0ecc0618384835b042c0d6869108a1100e5c58b3f154a2eec35c8295170e1864520840316f616fc37a4bbb975a2e1c14a86b897733cdc1ec8f38922739e44528e7a85cb2b4c0e786ff0fea201417082e510162e645568912976f184446882b10fe50d4e5698b3f00122e9c5d486ff0c2e1fd41a9880505c21dd41fa8a5d116622ec2c38950969711645a54baf91ea0a0c46149d9962a2c6c5c58b3f175a2e1c14a86b9030a06245528367157200045d48617175e2ae456781cf122e276447a87f513461bf43e28368975f24242d1841906d21bf436fc6df0db92ea65d4853e975b2cfc30c87d517530b0c3f94aa5830e062441c8ab915ca2a925d3c8b718be23025cac7fb17292e961c3873b113a2e8e609890c9743170c5c3436185ea0d845cc41299a8e3514091c12302520e025cfc6dd06d12e6e5cd8b86897712ec24a84928dc30da437086dc973b0e1c28288b113b52e6e14a8100972b20045cc4b939e1a3c7a5c8c1fb03de1dda379c1c9037e07bc3794b8f830e095250fc065143d2e0e0f881e1097d2e065c588b111ea0cac4a84b7996f22dfe28288d096f714741c388b112a12de65c58c230c222c2a5bbc3c907652dd644f890a83e71cfc0f9874496e72abc55b8b9896e31c845504b6f9586146a5b4c4a316b330a43a04b578c322e1a5a7c3e907612d361c983809697115c5cb465b83de07e425f42ab8556196a5a4c7ff070d2d1e14384be968b0edc5f983b296731c5438c8368966737d47044b2d964e311c5964b2f8b522caa596c5bb15a62532595cab916532424620890a964f16ec569894a8b6b2e2c5c3861911a2151c2da86a0964b1ffc3f94b0f8b460da2586c7ff0c221fca584cb8714822c22585cb8b0a0a0e1c45888f496132e1c30c85c30d352c1e2f986a2960b0f241db4b0384aa2f3c12d4b018b5224240fd874095fb0284083459d8b3a0fe257dc6ff0ffa1fd20fac90703ea243a04ecb8909f614142fe809c95eb14141c3889d11fd2bce5c488a3166218aa578c5ab1586241a576c6150d4512e625c849295d3099c142825a95bf2e1c14a810495bb21045634adb959e22f256cc83b158f1c5c41944c7898e130c4a3480b8a3a202c4ec4a8f8b420fe2546c72d0e520da2543c17906cd2a0e56687810ee129a6146826094cb251c4a5831f0de5298e2d183f894c3103c206836694b300f43144a5194c22e32527c72f15a62a7a526c8991121292e41d8a498e4a20ca09ac1d70269291e0e681cb13e5026e04d8b8494871c945598aaa882b104c20a4629970a09ec3144a2f829212bc16b8809180210da514c2cd058d287e01e81730065287616882c6836706cc0da8380942702541c24a0d8e4a2ae4388482b8e4a20aa500cb8d163e294c45349f7807e062c01949f58c8e1a8a1ecc3d9144e2e224f9c31b063a0d9a4f8cc11170a16bc50d8a1101be27b604a8b8893cb296452d836893b3173c402851c909b2964299c8b311210f6e50b83db109a14ca4b1cb8501ce2edc0704953970a048c4a7c09101c513b67af8f3b09d9250678c8f2892633bdc785492b9dee3c1a454ced91dd521de24b8ec68f7f3ad476347b99d6a3b2a3d8c7b90f611eae70d8e2e8f43386c71a46f989c63812367cdf11c0919766f88e0a89d7369c6df43eb87d636e226ecda71b71125e32e849709ba13ac740465d8f423ada24bc65d092e254c723465d8cb2253c71846598c0e250470e460789c624c470344e389c624ac6f944e389c61efc6f244e389b2138c6e744d987d613646dd43eb85260fac6d445b1803e00743678b84842728841d5821287e71f6c1f940818736022c0ec80808abf26442f9839b0f52185432c455d8736182c2d8452d90ee1be2279ca4b1151135e525865c85572d14303415f8556057a171c4d705c5065e26b8196896b157c29643f78abe0fda153c55f054d05762af815c8957157425a42df8aba0b7a1f2c3e512c510461f28d3708221eac6a6429387ca12ac2798d3883cf0a4c0f348838526220a3dac7b51105275e7c18f9293ab3e0c7c849d39f023e424e8cf651ee9273e7b28f72939b3ccc27849c39e263c924ddcf111e4926e67898f22936f3c4479149b59de23c0a4d9ced11dc526c67698ee2934b3b44772499f9da63b924ccc4e71d81108671d8420932b38f4210498d9c26389a4c0ce111c4d25f67098e2892e337ac6fe400b8016376a4b5c00b1bb1258e69b84aa87cb258c1f28d0e92c7342c691440b9fca102a274cfe3081513867f28fe8899f3f8c7f443ff87fe370a224c3ff1b81002e1ff800b1b8910062248daa87ff258c26784e909c210041ff8d7492c711246d7495f889236b2205cfe70815027e7ec809e83cf3f240f348839f8e079a437cfc311050a4e7d082928f6b3e7c14947959f3a1e52366cf9b0f2913c67a084f089df3cfc27746cb9e7a1b343658f488d9b1b347aa44e79d0e139a272ce8509c9137e74184de8f6339fc26e47a189d61ec43da8e7d0f423a323dac7b51d351ec63d88ea88843)) (q (ReplayFast.packedGroup 6 0x5f4619c4c3092530a632685bd14c5309e5c2826f007a037a02bc057003200ca26ac4d5098a2a8a52ccb8514b20d4a610c94d0582147260fcd470226351260ec3c9077908ce11981dd06d1306e324864d06d13056195831f11ed30363bf8b698e362da2605c0611809302619282ff11e9301e195831f11e90bb61638b7505da2b4c4a34c05807a00ca0f6c1ed03ee12fa601c6a103d21a6a5ffcb8d167e2e9a592c60d16492ff660e859497e72b4c2e183f514c92fc62628492827310ec21c8139169515fe309857e97df2e1442585ab065d2b3e59e8ace97c32ae42ee4bcb953a2a6445d4bbd830e2ede14a86b8974b2b0c378859a974716ac55c87210c412e461688b74971f2b4c2e1894686472424191890696fb1c6c213413786d20fd437d813696eb0bac1634b7386560c7c0144b47970e16e43b74ae3808200ca3b7cb870c3217a235ac2c30edd1ace35a86b317312b86137817d04b127663bd86ff0eed26a628e8b75070d21f63bd86ff08591b8628e8ba48c3f14741c3889f121d175e5d1890e8b2f029c04044278ef61bb42138c130e8d14ee24a8b968a5f0a345c7452996762b3a269c77b070d128e4618b8111ea0a0c1c342ef8efa1dc20cfcb8b167e1864461402d84d600b203cc5e51f1900b603c8b45076e0ecc5c6802d0796095c12d84910e362b4c317819f051e0bba1a1c09517c10bbe5698b870b861f6c53286e912962e2c30788d1097e2cd459d83430d662dca0cfcad30fb62e2c1778b3f017a067a208cf7b1f15101670a880d1c2d0f965a5850b0a750f76287890286773be47848f1a8673147439185d6866f0f941ee841085df0b042e18b87051e2cfc5f142e38b5e16ac06f42dd861a0c1c1a942198a3a2ca210bceb91d9100c6071803101bd06de6e381b71b91067e5328b810b760e1a0cbcb730e8105365a5844081b3020c5bd40bd976e2e2a041c95b165901e603c8083005a0f341ec83c917120f3c1e18b8d032e03645c683c91712065c591851907860f3c03c8083005a09ac12d829115d22d2c55c828f170e1c6c12b8b8b029a14a410782170a3e02f42f8840510fa0ec422887db0ef60bbc4618743178618542d1841906d21bec36e414d87860f3c03c8083005a09ac12d829115d22d2c10c80ba81b309ac12d828f170e0f2c38d829104ae2ba45a5819f09a60a3c5c38b230a3209ac5c5814d0a52083c10b820508a2036417782dc829b2ae41478b87171602ec22a870302ae085417582ef124205341b38505031e03445708ae31541067e58f8519157209ac38d825717162f2c317831508fe0ec421f84410fb603644528505121e0344468831f033d0b7628280d0833f183c1c34197971a2e2c59f8ba6829b2e44597413788321b82068c597171502ee2278bef08a5020e03c83c917122e3405d826b03860f2c12d828f0e362b4c5c38bcb010502ee03c83c907b200b41358b8b0796096c147871b15a62e1c52085c312962994160895b0c1e2d1c27d40838b862e2c5208a6500fb278c30788d080f30f341ec83c917122e345de8bf116462c7c1358519005a0f2c12b825b0e360b741e48b8913520ec41e48b8916462c7c1358519017a02ec5c58b3f01060c4418b8315079a0f3c1e18079029a04dc03e80bb026e21f203ecb4b08a20ba4295852f032e0b8c05f84410876067c03e819080f30f245c489a917162cfc1e783c300f20cdc19c82ef01a2114c5528b87175a186430f433390220e1a16ec00301b207fc4ec8231811e1a4206cc14b029216a43bf84a2817f2e244528b7d05b902f61038205011201f440240838e06020c3f688050ade248203cc26b079e0f0c5f984cd06760ccc068844f08b611745a580bf017a08c41c080bb00f203641034231811e08c410340d1967e1c0c068856f0fd926a63ed83e913522e1a5accb590e852fee26784e881a31c0c04187d5100a041c06888ea97e7112c22a8703154a1f545c34bf1971a2e9c59f8b8a97d337b46fa4be78dfe1dd417087f693b310fc21d8abb13b12f8e37f87f505c21dd25e5cae115c62ae45554bbd977a256c5968b8a977b2f2c5de8b8d167e2e2a5dec3cd07922e2455c8bbc97c305240ff4bdd8b8210625e8c95b165d2f2e5c6802d15a609ac1e582570e661bfc3ba82e10fea2cfc5c54bc78e421b7a5e1ca5d15bd2f0670a88111c2d2eee0a4843e97531fcc16187ec959f2b3c0044b0f95722a82154c595055218aa56fc89711212a961448299169500b65c6802d154a2e2c59f8b45079a0f641e48b89039607345d3880507621f6c1f48b870c32196c4688b8313462432552c02d171a070c5a283c917122e2c59f81cb039a20141d887db07d22e1c30c8bad16fd276645281f493532e2c5d68b3f0c322dfa13ac27504de2ae42134805862e0c441b3402d805a0f341d9830d060e0d4a016c02d12b62cb45c546f583ae07641b34403851209621a9c1cb039a0d9a172c94b188e25320d6c5b91295031e137817104b100b65c682e503862e345c58b3f174e100c1a98b8d17162eec0c081850a3207341b386f5171a2e2c5dd818503020d9c0008bd1167e2ea42b78bad170e135440287db07622b7c5cd802d018e06b2402cb1515722e2c59f8ba90c2e2b3c56489d9133a26a439c88f5100a245c3fa890b0dfa2c3a1a9c519039607345528b87052a1ae40c283671572) (ReplayFast.packedGroup 6 0x291c0ff49cd837a29744e64a4d83762932614c26b06a6096a5d5c63917552e462ab826b030e29a2188c31106ae2e42509cb890a2a284a439cad110e52f0e38c8c28909b234c5e147a3931e21322fbc7a30bee27d24fbc30f13ed2dd65c283c90a410c4e1898b7498f7236463d417380be05ca64dc5bd1995262e4c58c9a88d7168c66644659f0a3e1c232846a988331045c44529947e14a2219c0970865111e16d844689d71ec427545638bea185c2b1494f929e2e1268acabb1a2934d614d828f186d34be55c83229a5b228c55889069a571f6c51b83b69a532c8c45b4531967e22da20ec41d083e0d9a0afc15f0a61349e2d3890c9a4b2c7c5c64d2393ca2302690c6451a3f217c3d78adc868b0d145c54b75883a2dd268ccf2f09dd14e65c68a5f0a71090e12183b280cb01940194c4f84da098c5cb48e7971a313c4738d17883222ea68ac457088134366868b8c9a27294c58f88b89a230a6c14a8ad307ea343e2e08a649a1b25dc5918d0b8f3e2ffa683cb8b12ee2cfc4684d0592ee2e3264ac59f19291bae37586dc98f716f463d46378b7a18da681cd03171d2e9e5d38b8c9a0722cc5f94d018efe1dca67fc061020d0536481814c99fb07dc0f487768df70a6c58146df8df61b7a65dc79f197533e61f483bc97632e1c0828bb1020d1b4e36986d492bf257c4e7417382e630125d9ccf9171621c45c44203970e04145d980f880c7018c03582028fbf2e1404787de991b3c6c365cc8d1e561b2a313cb8700d2189a03ac07300f6080a037c06f00ea080a269c77f09a533ee430883299f33c541cb8f16822b008c0108d471a8a04a408a8b850d622e1a5fbc6191715250676a8bf71dad13b64a084ec8aab235c2aa4cf7947a252e2e1894a99eb2e1c51e869a99e7285450546c382261b0c5c248118c222044678c7f3185a1fc2677c45d02a202ea3cec79d0c2e2c1a66cc63f0be61e7466c412782ee05ec1b340e581ca2e12090cb4b0242049c3484ced8b56214c39f407183fe01c41024ceb9c0221e47048e1e98c316ac6304ce98a2a02541044c53970a34746294ce780ce06ca672c043036a069a439c87300110896111822499c71dec37f877499c32b2c56887e699bf300c5d485b499bb185c3db853e99b7261c4c5836899b3262c66bc6170d45334e0c7800d061e00fc6694cd58a2a0b543cb4461821e044423084fe8a77126c29d48699c4a21a47008e0899a700cc1b34cd18b821c641fcc59f07f1333e2028bc1070d11ae2358b96999b1c642cc4ccb8e321a324f6cba90fe6178c0144553812e154c50889ec9993322c7b74cc78bf60e1a662c6530ca20da2661cc070b9933062b788c2997f286c5088388997b1ebc65dcb3f162132e643087ec80b7016c081409b907a17fc3454097812e026a65bc05b070132d602d8106996701145da4cb1828207fa161c2c30ee532be13d81fe995b23545f04cab95722aaa654c28103fd329e0228380994b0a6c3fa4553970a16ac2a940678846019c0804ca3908a3b6a650c3c906ba2d1264fc90f03ea0cac1c34c9d87b209ac5da80e9144a27b264dc64915d9326606f806f01c121762ab8ae085df217417744b9892a12e2355c6a90d5502a60ff80a90405325e0878111172d32563788ab30e7d324e4328ad8992312744044c8f80ea01bc0fe4c53866e0a4c60f8d3097fb13dc5bb4bbf8b7e298a526c9e514992ee65108a2b1731273616d8b7111212666566895905c923ce5c48bfd11e5257e5dc89cc89db314c5dc84ec8d972ee436547b1977e257a24bc9130f610fc65df891307e2125c76544df9226137a272c91309c925c6489899888932efc2244401977e10021ffcbbf07fd21de1f88bbf122621da37ccbbf07e21be2303cbbf07e2181a1f5c3f1177e0faa32cc3f1177e19647174293977e0fc41494337977e0fc419b44e3977e0fc42718e0a8f6b002c4b844a5894a1ed20f3c4a503cd220e25288828f2b12943ca46cd894a1b324e8cc5313a1273e62989ce89df2ee427744f197723cd42784c8d98a63d82645cc531ec5322631e864106d1229651588e485b7229416d8b888543149c26083ed054215242334c878c7a190420c4c8582ae23b229ac28f0a69320e23f8abb0c5d2eae41e8baa99030e0434882d5087531fe0c0818506cd31f623f8abb0c5d18de31b873107f1225e5c4836918ee225c3154c7b8c6e1cc45474c2b831a063c1b3474b8e9616943bf8c2a98f312447ca4bab90ca1cbc41940e581ca2eac0714c4191e631044784c77930626141b44c75823a0e02639c747185730ac3a043cb8ab62d9c1e5430d860e0c341b34c719712025428a838298df2e343d78b3f117531b65c58b3f18d718440144c6984d60f2a633c1770f81293e5b38a4e98cb2e241e4867e8d63351c3588d4498c7155c1a34c6190961cfa62cc28f04b513661f88bbf09b2221c2f64c49946e282a5dacb8501c22ed4072407d80fa2e2a1a1c5150685311604f886f0ce2312261bc7ef186e1fb25b8c8c7119a0da24b5cab916e106de3ed8a3701ed002e5df896b18b236d40db8c4500153166224800a836f06dc6d14c539eb629447ae4bbf9ad2052c6b544a595a63eb21f8c3f10b5e1292489c913177e2e225dccf391e6e2ee4626ca2d170931267f5840a988b10041ff4af595ea2e2261dc295018d302e0bd8c0a986b)))) (q (q (ReplayFast.packedGroup 6 0x5244e84d099a12121c241826904ad1ad617086b49c0b170c52086631a0537fe5ff8b8a80a71e9c3d4889680330064029487790ee22a26f5c8d50e62375260bc94d182e25426eec5c5020d2fee2d3838680df28dc0374403916a0b1a132c265080521be7848d191e3633243658f7d1ed63e347bd88831f16027c3ca8bfb0ce321bc3384d0988ee12045c6814913a239142188c8716ce34245888b3f171534264148e4493a3146458f843889b3377468484d89153381445443f19bba34244e883f0936b38144da45e79c0a179a43bcd091bba21da37ccd091bba1be2303cd091bba181a1f5cd0907d519666848ddd0cb10cde68483368bdb37742f644e39bba342427147b59bba1ed2005cddd001637ac6ff409f9c0e027a338ce070ce1392e7028eec9bd337746f44de79bba379a724ce051ddd39164208b8d16ce1ebc72246a58e5e2ac45b38a5311961a92723ca411a053916397885f10652bce5128af29c8714741724e4199121e72029c053006538fe1f483b096931ff45a44e3d827e23b271dca41171d38d65b68645106531167038883188938c65288bf09c5f17647004e2d800a134a714ce211bda1b3a713cb1f012a2e22712c5c30cc6299270ec5c315a61dc23d0c7a109311eee3dd8a5f1af5386e0a08d9e9c332ac45298aa0825b04b405b83809c2721843cc8a4a9c2316a41c34e0b8292367a4a0c9411d89381e7e988531fa938167738e051dce2e2c4bd8ee89c0b2e241ae8ee89c072e1c348806707c60fb45a54509951a219441945038a12304428143fd87fa07e4625890c9bbf08ec11b83809bbb37740e88dde9bfb0f341d94df3834a17046294bc988822f2421e4df1844a081a6f7c04b070137962ad88b89bc733247be4881908e2202198c3d506612a1e0bf8a868f571eac24b4331808a0cc2470c64311c2334221bc2d7086d37861478b0297eb0ee45fa83b68a5f155c2974ddb87d20ed262acb8b0052315447b4c538d4e0b92149cd090526314a6eccb431d991b6e5c48a250bfe1b6a5ddc49f17751ac646988d906d10a4e14983370d6234ca6ebcb89076a0ec451389930b292d5e3ed83e90b122d5c5c54bc391ae2f0a40fc29b103e1ae240bc281102e095a1f0c3e107860ed23f2c2d30fca2f242204dd58b82372a6e7c38105aa153a6e6cb85021a36b26e5c643151d371624c8e1f1c6536ee6dd88ba9b87070c12f438d827e10e2039c38500e60e326e0c157123912664e88498892f274424b44b193a212c24cac9d1132910864e8842090ef274443b4dbf8a2a052421b8c01087136ee61c88b89b7318ec50c8a0a9b6f0d9c09f8db394c21a442c64db195a60fd45554daf80be00ca6d6cb850086258a491c701124529a61348a689b572e1451285ab0d1536a65c68b2312ee23025cdcb8700d22e6a6d3c14904d20d4c04681fe9b4b2e345b589891175355631c883d1065295e0de81b90b863552375ca570dd52fa60a3845d087d21a6711886910f22fa2652c2590afa32926d0c51d0e7616a45944d9f8a2a07fa533cabb14ce294421c4d018b7634025f3cbe718462f8a687c8e11a1d36765c588b113be0d126cdc5c310ca0b024b2ced512ca3b5a584cb0910d62e1a609c4d3082d09de5c589e304ee23423a3c29b19b91d163a38c130e8936660e481d315e9365e03e8b0a9b2b20dc4218b989b2716ec3bf8770998f331c5c44c938f4a324a6c8c08f01d1363e11182049b1b02ac220469b8c2a1a6a663ccc709f522865c489df1141362e3bd87429b1306940dc87150dce1c045cf4227844e08845cb4d87847e1a2a6c2caad15962aaa6c1c7a70f520da26c0c6ed0ffa1dec3894b2d8de62cb26bfcb8504d635f65c2810b0fbd35ee5c68993117535e628c88be99172e345298b6519151b1e5c286c70b4e1a22069cb8707d2018401980d30845274672082811c7d0ffe4e883ff17ae36f21ffc3ff1ba92f5e6e38dc917ae36d26bbc641151d2e7e4f28b9e9aeb09a40be888e9ae7146458f83888d7b1adc35e83869ae3155c07b441f838a107c6424d6f812a09ec6b6c1ff1ad72f640fe4d69921627c44874d678c32337a6b2c8b30b7e0da26b1c619180535861de83cf07862e5a1c5c0dd022e0e2a65fc12d02560e2a08eca11143632fc08e838489eb2e1427a836685cf0b9c16346478c8e192c1b44d5f8bea1a8a502cb8b1186314447b4075940a233c1d9406f8fb60ec2031c06f00ea018c0674d5d8aae061c1304d5b84de15f62be82589ab30fa440280f69aaf09a41a982569aab0fd43b64a69838629a26a9c8610c721a826a8c29b051a1fca524cb6710c218e45244d4f96ce0fec4308d4d8c7220ca6a5cad30bb935261358256815b27a40564d438ef61bbc3a24d41947634fe3ed83b49a7b22cc5c548b5916a2e2a4c9c9931715228645088f28d1b06bc3464d3b8d4e334269cc26b04ad34de44c8af0999b2e1c520876e991725fc4c6468d8e421a325f2ce15046e385a4c6cb1f139d25f64c6897d1c2a385c7068be51c012406508897f14150a1e48082870d15273e5c688a7187a22e2489c6470c96106230dc1410c3513c6278891289bf13c44e744998932137a224c4491ba927461ff8dd69227322c4e844e799163dc2272c4e51226139c7614ccb89ca3afa5a1c4e51d7913be79884ee90a72d0c5c542818502214c5c24a4784d6) (q (ReplayFast.packedGroup 6 0x10844b8409f813e1382267c09f099d26d672489b49bcf392477f4dd79c923bf2224c4491bd10ffe1ff8de8896338e42584dd39ba6379a61cc0f71bad014e61c8052826f360c09b48b991722e326eacdff171114ce4ba85328d2b069434a47bb8f762e326e5c19b1be5366646b8dd49aeb07546cc4d538aae35d266acd53170d1a360cd868c939b06ec4e64b918046007c66a4a4d835e2932579c40902ea127c5f8498383862e42375c79b0dd5205e5798b888dbf074440b45038a062e121fec8d71b9507c60f883fc881b1c5436f4311881a0c42426c98310990bc645a82f0888b052c222412d80f604b273fca111891016e5c3810d00b52ad61378ab48b3b16cc2ce491981122462094cd471a8a39fc09442ad855a1fca65cc61919713a6e78f8f051e193a6627f842294d3029c0804153811a054a32cc17114d1125e32c849688e711cc7c24e9790be3a563cc88328f43387c3d04e939e0a3c2204dc09b17093a464868c4b1209370e1348dc29d1f18fc32183689d1b0f2427b8b44915328ec4544e8b83863782744c9e311fd17b62f6865c9d0f0c0c36848b996a22c6c45c451796ca235451d851694db16dc25f447594da11d23f8cb490fe1392e76e8e4a956b049c44648a5878a0ee2427cb51156a213c4524e85861a2b8a737c86b1cdd04666a381191a892f162208bc508753a0e14a82609d0315bc27f81049cff001435e4e7d824e095a19dc33b0d9539ee2738f7c9947328c7254e799d92182a73bc2891ceb0d4c1304e73829212b428884389ce3143422c843a99d733ac2ec8e1e9cdf1c0452b4125824a0482605c317181538de71b84b09ba337446f34c5b9546316c54f4dc182ee37024c6cb8d14a62632305cedb1c9517ae30585ea9cdb13742f640498b5e0124483473b944a1cea239c4731f0d39ae2f68df694cf299c5514e698bda1b3a733c6cb1d723c6c7648f091ccb3b6c7258ef8841308341044e299c0a00146674ceb9bee38046758e091c51398e7848c8c9c670e6c1fa44999c661262730c5ed1bee3822537c511172d11d6537859488e711cc23a83808e77147439d4e5f8b4e242272cc85f10f908c65da8b85008608c40724dff91462c7c1544d098ef61bbc3a149f780be27da48ac725181d223e135888e9153284446a8a0a8bef0da430a85f68de72e1c6ff85c314821a6a333c3cf1205159e3df88a8890f278c620448391aa2aaa05cc2550172095a11fcc2d0ee105365c6823f15ae1c6c0a68c8716ce303a0a6c487090608fc35c8e5f051210c4262871b05361bcc43e8bdb03a22e2c59f852917fe146458f8b15163605345b288e10c7e39820a6c4770902110422c8d090e36130c26084b7047e12142418915172e053472c816d145a199c42488cb1572159a730c4190dad397e24384830d720a6c5c385c3199a2e2a72cc48108ee144421c814b0aa11bce24384830d720a6c68484c50986120423b848515ae095c140826d1cbe10c438d829b10fa2e2c59f86f317162cfc3a58b790fb606dc7278e588de72f24552891511be28dc3798b78922b2e2c1e083e31c9e232c2d58ab901061b844848b79122a31aa72fcb870b8633345c54e5d970e170c6128a411cba18d46814e5d8c1e12fa72ccb1f0e961e22649cb67192508fe72e823f142a28b45c68485090e120c56b84c50e361aec5c584310d721f6c14d8b3f1b3a21f472c81bf16f139765c68b671a3d065e31681969cb30a6c26983870b761dc272bc14111d9361e14782549a772c545d34cab8d8a0da2607c8cb195529263d78a488d8b0e64384423f971a120423b8b8b12ee08fc0e88d3b05022104607884910a22ffc28c8b1f162a110424384830d8a232c55c89090d72173c14d85289a772e3411f81d11a121c6c5c58977090211dc5ff89d102961542362c485090e120c3628b0902da0f045528258847f121c241823f0502210412b423f9a121c6c5c6848108ee08fc4e8814b0aa108fe72c8b8b1a122e3438d8977047e2fcc5448a8b117108fe56b8d09171a1c6c69d8b8b1cae11dc2408d871cb2121c241823f0aa1396e3d986dd8e021b7211fc977047e2e9a72ccb8b167e2e326c3cb8d1a121c6c4bb848709062acc5298b1f0b561cfc3738695167e2e9c45c8b67153634e42998d869caf1c6c243848315ae338c14d885f0d7139562d58ab90c41365e38d8ab31a8534ee2408477090a121c2418bf0912b1f6c5bc45a5971629046cb423f8a0a052c15a84390d2a14542d28cc70b2a225411f46c596ca237c6244695833634ea2d2c71b11e213ec4ee89e10b4a2fcc34a8aaf156e1b140f48b990536219c12a4c6b9716278c6354d5f8f5a357a5f9c77f0b4a1d02306c7db170e0fd42e1886b0ada1b6430686a717e5394e0e887af04d2095a1e0c3e307820ed2379c6f3164d1bae39587010dd5357e30b8d5e8f1f0fec3c74e5192e62de2301c60306d1393e5168a150769226e14282608a67226c2994c458f2a3112579c5ff15e521be03b83808f1f2ac44658aaa8beb3b1475d878b1d9239246518efd10dd15fe2fa857e8f132284663441f8f121e3c1c342c385c20b0a09ec13d083d381670a8ddf1c2d21be7868e4b1e3e3be44374dff8d4e38120f4c1e903ee1dc239dcb290b4e1cea684cd0908ee12045c68e07086237fa726c15111d1391654b8a9b114d37fe0e88dfe9c0f) (ReplayFast.packedGroup 6 0x14202ac149195d01462378055170e0fa4034829d171a2e2c4bb806702063b5402c84cb053e056402882eb05d2060c5a781b10e2e051c534845d0f06077442984c90879014611a833f00a21a420eecabb093e125424d81dd170a2104145c5ab0e8107765c3805b192e1a44694405588de2e343d78ed505162e343d78b8707d23b5402c84cb1dd6280402a85491dd62e1c1f48abb093a11e44448627152e016476a8b8d0f5e28045c383e900d2132c5c585310a32171c2b786170202041c20c82a303ba11c459482e912b9171e5c58b3f0f5e2e1c01488b518d6171c42f8ba88c4f3bac76a8c6f171515262498bc90a82152422e84610c4d0a2e5c28c870dae2cfc5c5402997162cfc4ae85d7134600a449c8d0680ab2e1c1f48069171a123c23f8bc908ae116c22e845909fe108c5d8828b0546358402a8b8b03162cfc00087bb198a0f846ed83cf16953bae4b28b8c88df20a45c68ed512261b5c59f8b8a88db11b42378c969b1b363421c4471821e044427f8147087210ec238853a846f051c11b81fc9d2b151c5a44c0390c23a52289ca3b180505b6289816c96ab21843d78b549dd3179c4db4ee7901e18ca601cc030b692396174844c869f08941a78226836705d40d981b09087210c472491b8502246a772c77f0e853b8e4ce89a30bad3b565b38b8c9a9b0afc3a1409d96460272694c51f08a5344e6cb87888b8f14744878b2f0b8d32f61748380995318e468e41f583ea2e2a02cc31500b1018e11280630701315651285ab015d2d564208d4c8a632e343d7853080b3102402c8beb0996288a5a7cb87053a01a426583e90306108c0338def0361288e0c385570925239651188e493f72e343d28d2885e70bcc05f491b9ad632a202cc059170a28942d582db157202ba472cb55163623923e1c8d70f8513266898b8c80b3260c02c429f8a4e0a7c2644603815607f211ac15908a101662ab8059171a2e2c59f87af1b4a08d45f581871c6108d65c58b8d167e1ebc02c8da512ee0b6c55c860309962e2c5c68b3f00b22ae4508811b12ee0b6c11a805902360fa45c34235923631ac11a4603970a357c3b18418846b2e1c03482db1422246c14a8101197a15bc1d38c55140a27ec64f411b97162e3459f87af12ee2dac45b864f14761864683899d16e6282a02cc0591a1a2e2a02cc6030aae016206bc23503f901665c58b8d12ee016406b8a5116ce31ba02ccb8d171625dc59f87af05b62ae476a8059170a16ac51280ae81af2fac2658187092501662658b8707d201a408d8b8d171625dc5a78ddb018a0de405f82df06da0dac044805500b22ec427f80d701513b5628c8ba68c07155c5c58b8d12ee180c5b9cb8d16ce2a5c6374603971618644308b8d0f5e2eb459f897705b62d9c5248c6f170a2a2452e8a5f122617dc07b83b507a20f340fac5d703ea1f145b986028bef1f6c1f48cde88233ddc2f2841089fb0f4c5cc423989fa17da0c5c18b1da908d611c82350701101e08884069dbb023c0734b4f862a2d3a179c2df05e53b6e2df8a6280c7023c0314ed99752327a76bc4eb110e374274cc8610e6932f65c38e990237037408d833e94d3053c22e80ba8447088c65e4183970e062c0c18a6906cd3b560c183669da716ac55c86b1120d32f60a385d092bb01a41f4895d067d26965298cbc92cb25dc5c549619d8a26cc4d28ed51dae259476689611686333c70fce1f09612a7e5288a9e951b2a342fe4e39878603a25cfcb431c711b8e37e86e3173d3b464168831153d026e5c28641013501c603883809d7b0a4c75e4ecb90aa1fd2763c6190fe53b0e1a98d5c98a309bc3e081d119491b6e62886da936b3b7c4da4ec18f5621e424b4ebf892e1be443c87aa9d7b13ac6e84a6794ce2a7a48dc8c91236243a2b3cec5108a159a75bc8cb1d113ad61e683b29d630f0c1f183b69d5f27247444ead87862d2a755c29b16051cee465873a9d5322cc71d4cc78c322342479c8f3198d37fe3978b67149e20f46438e969a9313dc6ff478d8a0a1e343f34a3994722d0443688bc91e722744794aa9955218bc398841899eb0d4c6a44ba184d20d4c12b4667974233d2221c49f029214542214511874e1472205c5110ccd027e04f840a964f23545b68aa289d32c9c2dd84e89d4f1f9c74fc8d1188e00a26e1c51d1d3d1b6642f87990f0d1a6e5c385c314821a6c58486d90c8d1a6e4328729151a191c34d45fd8b8235da243c5fd090d0aa61548c9f0b291ad635a87f489df3c6c277428d851a370a752c4050f253a8e0be8d5a9d43332c7664e9f8b7625323c3c6ff0ffa1e1a744c51d16f616ec17242e185c20e1a3fbcc230fed2bee37f87f482f317ec744413d82f204f2274c1fb0ee5133e26784e88f0f1fdc6118afa8f0b1e143c38b9881372e1451285a101353a766238c6a94ab0c0c67c453394aa14ca724c33709b938e67668e2f9dbe375a6ffc3c5076535565c386bd169216e425f4ceb8f323552666cb870b8621ac666465d9bda37d432e8cea909b22cc4264df39e1e3c7a24bcded0c0e1eac717849695b72d0456d4de9839e06fc6634d5f8c7a357a20fcdc7083e37226d3c5b70ee134460d7819b1a21034e18b80d29b1300540068da6949321045244cd3837a1ecc6c4461b881e072c30d49958022003c66944e5932a1392210c42109c925c64ca897089c3))) (q (q (ReplayFast.packedGroup 6 0x138471b849916863ae43c58ecf1bae267c78685e713863c7c4af8d191992036476288451d923ddc30585e51efa3be44ea8f8d1e123c6c3658f6b08221e540f384cf0ce23efa06cc55705b1001e042897710ea22ac296898f13221c842a88ba3000e1e7c3d98444800f26244c98f950aae232c204898f13221c842a8814b174602144bb82ff0b562ae44de89cb1712315c06c8b5116b62b9c0038f95029611f428a8438800f2ddc1d9858b01ee0efc580890907da14541c38957087604e414b845f000e0f4c0cb40d98aa2052c17f84791f2a155c46585ab157222d423e847f01b2162c50e8b0112120e1c48b8297155610641cc8ea519e111e628a843887772d9c3d78c871af20e141e888cb1556245c484412d825a07f21c4c641151e168434b42c59322263c3718590848710245a5858c843b3e542478c7916ed08465c483c901162f1c0728389040b01dc63a40d99f2a11f423c8b76810b26444c786370bc2164420c8a6907ea1b7404280a7053616444c88419131e17841fa86dd02961c044c48f950aae25dc5c48993062a38fc5c387d517be0a1410e8211052203642c889910832263c2f087010a6d036643f8b73062a155c1dd84090a2a30cc10082050a76090c669837d1ce1029e14d8701131e26441fa88cb15a6295c2168b87058a0a3c610853e810b26247ca855712ee2e244c985090c6e16444c88419131e17841fa86dd02961c044bb8b891326029c06c85370a2a2dcc0e6808481b303640534509970a15a45bb427f8812155c18a827e85b30c5471f422d95a6390a06cc6370b22264420c898f0bc21c0429b89771712024c1d08a690c6e16444c88419131e17841fa86dd02961c041ce89891f2a155c62b89930d722d9c42f8cc701b215bc30c89c910fe2e1c4f98e3f1196173430e842c81b314fc3fc822d03860802053c9771712264c4c48f950aae15a45bb8a690c6e16444c88419131e17841fa86dd02961c0463180f707661f6c1e88cbf014e15bc4df861110fe2d5c5b988cb0d722b4c42f877501b1029e1fa86dd02963e542ab8e6d0fb60fd436e814b0e023e542ab800d002a0d4c0468589014e11fc2458cd3081a2ae42d5858d1b3e1a44140800305b1029e006801506a61ae4053826116ce33545c38281184a1422736cb730d722d9c55c88cb1b611dd6162877496e73e5423f8c2b0916334c28a8b72997f1c0429b45698c6e1644380839d1f2a155c4bb8b89119e0c5424889f31c762e1c053c87f0d7215bc053885f0ad10e2e65f838b08a12f1e5c483c901160e12534cf95178e0c5431b8591073a27cc467898f0bc225dc5c487011c762e1c2ab887f177a15bc0538a68984318447574bc7932218dc4c489771712264c7ca855716ee2e147ca8ccd15a630845de46fd8dfa2f1a164c2c905cd3046608890a98432d9c028463793123e542ab89771712264c31b8e6d0b823082736ce3f01ee1f6c73640a1814223aa6bbc8d907f635da610cf95132618dc73f8b850b420c54248831b11b20e642ab899118ae263c56983f50bfa251c69589c907a23a9475f8cf1177a0d4c35c825705360a0414b8c209d7f2be457f8c0e9d4b0a3c37a82549cff3e5418a899312ee2e242ab83c91a5639b62e08ad30b09393645f87570a32373a707c26b1d8518de7ca8b870c6e233c18a8e3a8c6f2e1c4bb8b89132626247ca855716ee2e1446c859f0c6d380e168843a9b5f0b940ed8b289a5334a45c64dab971a2dac4c48d298a6231746374d2796422302190c32106562522587c725161d331e28c88be995f0f441c24c6b95621b5262ccdb51b46221c7364c4d9d7e3a943d540e187020b4c2a74045970a011408680e097cb106455c8d4a868b2e2c51b83449763330407c458f946e163a5bfcf1d0d95178e2a385e296e70b4421c434b8696089a5a7c09101c929a642f853e9403022c072469f82921a7a4b3c3d707b9106e4648da08207040c4b3841a8f371e6c36e48699bea383c434496986d2306c531495d919e235407b49398fb628ec1db49158702089472640d78a1a035a34cc717084d189e1e48cf88bf72e1c1f48b9a8b9321845d6413d827a27ca2e3c95b1a4d015604480548a930d9c4f98dae8a8310243488bba8a2f201c40544fd9d66159a1e8c3d11899132e5c58a3b198d12b62b78699020112863d788ba88e328644c4851688df0734634443d83a231a21eec4ad07b9102e14786f516050cfe41084fc854725dc5c5429f84d6070c62c427f893e30d211acc2b111d088e7bb8f6d1ef63e3c44184cf0ce210443ca41f78b5231ca0facbe5025107765c58ba916fd00a618a802882072e544b4841a80b3051c22e843a80a3106448a40298e4a00a45c2884100a236ac2d585fb094228942d58841099610245118abb093a127c31087410a3a07dc2e4402982062e1c0348ed5171a0a541f48423021a019c08781010ade046c5c5897700b2102470187af0a622cfc3568b1f0f2e10ec0a3838105d212745c58b8d12ee3b5429883e909962dcc23c88890051060e4648e7e80c7088c0314103971a014408187af170a3b544328adc8207260c081411b8936150413f840a8207102402884cb14461c9455d849d171a3b545248b8512ca155c3d788611716046c5d686190a622cfc3ea8b7318de17dc15e8a5d1ae222240fa89ad15da3b6c20c40518812) (ReplayFast.packedGroup 6 0x372a092cb8718f63e544c480070aae25dc5c48993170a0f245bb831b14b102c62ab817d1ca50136058804d170a001c04289cb12ee2e244c88c571f2a04946a98ccc824b3e540be8557024a0a6c42f8258824b14fc5d48f95093e1c0435884090b9609fc04188b1070e0e8428a8dce8163001c04289cb138e264462b898f1f2a000c058855b16ce2be45a88b5b15362a4c0be82590afa0a6c29f8ba9024a1fca058c0071f2a05f44c789911312001c0268b8501623e5404288b512ee2e244c9812d15ae121424080f7143a130c579860d07ea00644658d570bfa2f92096c00701623e5424f812d000e01345c280b11f2a233c18d831d1aae263c4c883fb0bfa2f92096c409092504967ca870106d209fc6e58b7b12ae256428b80348163155c7ca404d9f2a001c04289cb138e26244bb8b891322315c4c9898f079208745fa812d17120f247ca849f116a0c6c18e84850912123445881251f2a12242468485063a0c6c18a88cf171204bc5c48e5312ce0f8c05882610dea0132097c353068504965c38125170e394c4b383c91f2a04bc0cb8b6707f621846758139023e04ec225870302421fe2092c1491aae025428a8a49024a1632096c557076504966328031025904863fe8d54823f0484092811f0d2104e66d68138832f0f2442e857d05361fcc5d48b491aaa000c5a38139929e1a42097c45108aa1c0c10f8c371972013e14d885c809b020c5a48cf0800f25dc5c48989000e2e144c98f950aae32845bb831d063608741a38b05079201344bb8b891312001c5c289931f2a155c5bb831d063608740538b04809b2dd4135809506a604bc17180df006209840268163009e0fdc1f940b19a6a2a94381845080ef2e145c483c916ea09ac04a8515006231945f480771b9d029e5c28b7504d60d4c0798260800f263c4c88007010a334c1b486b1014e294c5b38d771276290a053c085157216ac4c8898f132626244bb8b891396001c66986b11f2a318c05c836914a626f405386f10dde1e4c09c8e2b1d66368c20083ff001637b46fc897d09c23ddc0428ab90b5626444c78993131225dc0038cd30d6202e41568369137a3c5c7828f271dea3e545de80d91b6a3b14443808318f636f44228dd1199e34cc4d98869066e179c7df8e3718b226dc5a1865d1d9a126476f8eb91bae3b24786860b1e3e3be468c8f0909e23c6c36584e71efa275c11184ed1256159c24b87ab1a3602c4367413998f62e1a058c29f1c01029e39086b106d216ac55c8f950aa21d0c428884918f62e1c06c85c109a636c4569869518a62d6c32f86611dce173a003c977171226244c980071f2a0ab41a340079572263c4c8800715f22bfc2f088d91b61001e04289cb000e3e5414d8557014e16ac55c89c712ee2e244c98139073a0acc2f4808d13e6162c0584139931e2644003829b010a272c4e38c571312264c1b486b1032e08a44c886b1131e0da439080070536029c75980851396271c4bb8b8918ae26244c9829508d62b4c2e081390ee2154414d80970b563e5406c828f1a221fcc4588529037e1e043be85d5101e2ee404a8688845308a45c342ad8aae3e52114c7070d41065e14d8f9518f62e1c06c828f055a344205cc2ff063e242a003c98f132202e41b486b1151a3e544c789910172065c5c38557000e124435c400793221ac44c78369014e3acc2d58ab90e4202144bb8b891312264c1d9858b06fa3b4c0588a8f0272001a0cbcc7b06d102e67ca8557014e16ac55c898f13221c8404288b512ee2e244c9839d0f66297c16c86fd011a27cc2c586730f26065c52486b9091602e20cbcf95132625dc5c48989010a297c0d285571d663d9c55c898f13221c844de8f171e0a3bd45c38d3301b2232c48489171eee1794555847916ce2ef205cca1d1855029e7598f670b562ae44c789910e4202144de8f171e0a272c4c489771dea2e2462b89931f2a123c4bb8b8907760b445f682db131e2644390898913263e5405c897717120eec5f682db1d6616ac55c898f13221c8404289cb18ae297c0538ab905b2297c3d981970db9029e5c381390aa2029c5b38228814f1ecc4c489931f2a155c06c88cb177a029c48386b918f2162a05cc36919121c1c7698399170e0f4433483530aae2fd41d9855107c60fb4248847d0912052c12b80b9087e09b45a5448f891e06943d98a5f05b21bf42ab85150a122ae416c8a5f0a2a1ecc0cb86dc8a132e1c69980d9119622c47bb87930bca0acc23c8bbd16ce014448b890b12120b6c657448f8d2a0da223ccf27108a3b146d1840107fe002c6f68df912fa0cdc76b886912e226cc2f389b712be274c4c98db518b2221c5f2865d16ce12c471586b91f7e2d0c24c821d0bea346c24b42b38f660a6c14787010a7d08a6465890b122e2aaa0cbc2b302961ecc43581970ff214fc5ed822904010eee55c898f13221c8404289cb12ee2e2462b84791d6616ac55c8085132625dc09c848f0b562ae44c789910e4202144bb8c5713260eec003448f9712232c48383d10a2a0e1223ccb870e0e1ecc52f82d90a2a21ac38086dd032e1fe429f814b17b608a410042d98dca31820cbc7b310d61c0436e853f0296070c6cf41399ece368c20083ff001626f478b8f0513123c9c4bb8ef513263e5433588411096346c7158ded0526155c5de8df91dae31644be88690cba)) (q (ReplayFast.packedGroup 6 0x1ebc67d424384e6240a0bdc17b1ab504865298120843f3a7c5c5421d95a6364a0d9c71b09a62d620a1ca3d119236e209fc29b10be0962042cb8b0a0a22c44b9834480cf06cc033864b0c822e1c5c283c9027e2e2c5c68b3f00ce19043298b8d171620a44188a53010904fe24f84090b962e4432f40a18aae223434781d913e62ff2042cb8507922e342b38d7b0dae050c0924067971a2e2c4148823105a20c40428b3f043a155c0338d29058a093c4c9859113ca318c1ce87010ace1b743f68a7114ee29ec2b78611139626fc43f89f30a3a2ddc1d988c5170a0f44371406797162e3459f81b3105220c424f84090b96087c19080c3010a2e2c13f821f199a18e44118829105a155c5698be7171a2cfc41883a10672232c744851d0fb606dc17285c500ce092414c828906fe127c1e383bf06fa2fe4121813f01410dfe6958c871af50ce61d080c3010a2e2c13f821f199a18e44118829105a155c5698be70812127c19c83c7077e2fe44658e890a3a1f6c0db82e50b8a019c124829905122a941218bc5027e0dfc05043398742087c41180c310522e2c4168085043a155c13f8ad317ce2e34418833913260ecc69588cf1d110ce65c68c8718dd0c866e78c871af1028605089f2843f030c13f8ad30812127c2e58b8b171a02140d98829104620b45c283c9043e197c16a845b1791087e59f8b870d36170c5208619000222cc4c7877113b61fcc37281ed06422d2210ecb8b171a2cfc414865108323692042c0850c9e354c5c34085843a127c2048659170a0f2413f8b8d171606cc0618829105a20c43918659171a1e2c529835706b62e141e481b30cc202144898b8c810b2e1c10f833901091e2e32c8b8504de155c5c6817d024a0c6c18e86f5111a244c5c347238ace146459085810272008c1d08ad30cbe2e1c5208d9b1d6d087632c8b8504de025410e46598c72354c5c346298dea2ad21b9ccd306d10ce616a83730cbd087e5c28c2701ca042c6db41b383662e1402183c90c51084618e8018836718f432088310c1a2e32090cb210acd03f65868b7a8187030c5c48b8b01fa06cc20480c31712127c0908831171603f469441218b9620c45c580fd024204e40118b8d18de244c6438b87032e2e120d9c831171a31bc4898c87170e2e141378dcc832f0f2432f41398b96087a090c5190a6103f607e8b8b01862e242ab8af302fa0c6c18e835d03661c2c2ab8af3063a0c6c010801b1716030c0be86591052208c4188249052a2e345c389130faa18e46bc87030422105207ecb8b01862e242ab8af3119e127c0be84090cb220a441188310f16193c31c8619170a0c5418d831d06ba09bc1e48b0503661b9411186970fe6200c0a280fd04922e3420a8913011600c472640fd8c322ea419c87f30d2e102426281970e46171407e88b1104e048409c478b970e0a542ab8af302fa0c6c18e870a8367315c5c64197898a1a5c0d9801f004a065a3bac4191719030e0618b8b12ee2e32061cb8b04d2127c0be855715e610244188b8d0a6231bc703891301862e1c741831d06a51d5e18e81728e5b0c2c5114385861637f20a1c26f0a322c847138d73148e038c018814307091c8e39185cc8e1709a473a46598aae196237ec31d09ed10561b384151c791b965c28a5906851b8e5fd80ae835b256c0d6439385aa0e4c1c146cb824e1f02356cb7115bd14d60e888ba85e718844ac8d9485e30a7c5e985348183030417982f08d432e2c30889e3167e25dc74e8d068d3b2e3452987568a672374299421f87021a4410f46978e0605643f645ad8b5a0cb44864695913a2442339cb6708322c3a335ca611cad0a7614e80690361198624f85ca8cbf2e1427f8b4f07011826608890e868709ec1a145ef8bde1824351465d97d22fac02c428385620a0c3f746378d5a2e32224c4491b8e0ffc2008da317aa37220c8c71d032114ae5c58b8d167e14aa1b5cb89171625ec1b544b3957612ca108c211170918762aa89688c1b232c5f2405196ce01422fecb89144a23ca2fac2631ced15263d78d4e8317062c2a445d58382370a28bc97311510fce3d283f2856706f41594223946e088a1b2c3650a2d060e4b981828b133a645c345878e5a17f20bcc1791711121e2438b888ad3074c6f44567971a22fc62b88a68a6f1fdc3fa44ad853612b2296cac510850c5e18b8a1e838f071c48c4509963a213a276c9791abd0fbe1e883ee827704ec78a44a18e361c2a21bc5191646206c5c48c01086d125e2d780de891f282c507882089132ae438d862e84db294c635416d84da05b2242ccfd070d12062508b8c88fb0e9c01c447995ae2a9a225c4d30859110e140884104b50fde5698c0e8427279c51a821287e72d9c5d543bb8a2a0b4434f431f9f163efc62242ff88aa2f3422842058aae3a8a0a1c14304090ace3908ab905b10ab64ad85da84530f1c1df8b4a84471f6c5fa421f85aa2f1210ec1490a2a35ac705419788120e0434882d5088504ee78b8bb3169904be4588584825b2e1c35583870c1e1a72092c55716ed02c65c482d71425024607880e8810b0244026c6911791001e00382691f2a001c058804d0d4a3e54003817d1312155c058804d010a272c4e3899118ae264c4c7825704b215f414d87f30a7e1c041b486b1024a0a6c5588a531f2a03646888807101e2b4c2948db10b0e) (ReplayFast.packedGroup 6 0x2d0e5c6898f18dd113622e8151089925067178b4312823b2202dcb8707d2016a4d5cef313563bd2537c29b10ca0952491c18f00ad1ca639489228a1b14345374c4388122f225ebc8cf161d0a4e1498dd11ba62f5c26e4c378b020382171c09505c530c63d588871cd130962f68dc5093228c62ec8c1094270f2450949eb87920f445f7478d9462283c505476d8a2a35ba1a8c4c305fd0d3e20d86e1150a2ad2034c0690ed90cae4f087850f190c96192832b12150d2e1a5835104490d2e1a5834e87a70f4c4f789eb070d0ce642583389843137473442e7946e0b9a608ce011cd1300642f87ec97d710fc5f5843a969b382470f4a7994f22a040574337866e37446e98bd71c912cc65d989b08db71b6c5c448179b46221c75e46db91462cc436d8816933f1ed44cf4b439dc2375a562cee11bcd27d676f8de689db332c27649e599963b3a4c3cb4309d912c671084b08933388424c4449889237e24bcc4491bf5002e224800a87ff0ffc6fc47b187fe37ea367c3ff0015136626c86ce89d713646fb4293852613aa376c2930f610cde19b84ea8663073c3764305860a0cc2289c513171523de5628b8c89071f6c47b41ab94be120a0d4c1ab0351203e204880e87270e4c5c446ad837a1ab2335c0130cd524665b58d2090af1c5c42b88371065149e24e85268a7b1c5429e488d93ca2e323d6c303169919262ab89788bdf261c48c45d58c9217ba231c88d171507160e2846288d30fa4234408583aa021212cc98904b105be0df85d482ab05bc0aa46139b762e32187c30f031e00622bfc9850afd14d630987ad13e9037652885348183037406042b383720aca2c3c8cd0b0d138e5c38d33183e138a3a4c8c918911bb626986ed0e912fee6548d3297f32d9c489824897ef2b4c67b499f92fa267a5f8c3571855293e4658a4e93af09bc4eb4bed9226324a4cfc99f08412a8655c8b6511aa2a825f2c7d90e7d2f565698704979b0c2c35d4b8f91662e3a2dfc8e30b7d2ece19b87b090572e2427b80b08d1b2d9c529882a8b7f16fc3464bb19c0221e44864bab949234725d2c59118dd247620482e882ab055448e46078c0e3b020a9c35b02a52e8e5c283d901c522a61e6830b0769128e45484a296e7108c3ed8bb0950f02dc2e84527957616ac05744158a3a175a095ca870829028e0958438810f021c051835b03b223aa1cbc3970705119e29384669403008c00d826b044a023c0e18206906b051c1128ce88f3328045c241b58f3220d40da48a99152251a173c8c91d110b2e204831b05960b9a143cb850b560a1a5acc1d117fd2d5e04a8d9e969f264c5c6442f8026003427b842e8f7f182c72589410f7d2d361e68cf881632e241ea80b0968f21ac38087d4961b33042fd4aff971a26446944735970e28ec39a457f8f6e15fa576ccc111d52b9e56189a891ef186447b40379712023401b46e38dc61d0a56fc0351d96173a563c5571a712b1659f85e111752ad66c98c2d1a012a9e140883b04b50d062678559013d0cc616b849d081236342a78341066114f6380853c951b0c5436849fb971a25dc4fd4a7b9566105a387c70f173129de1698380869b0d341a54a7182e22eda362ca5d0d8929a6086804301d1295e16d89068d8b106452f86c492430d4c490440b82f6102a523cb3f1d8d290e0ba849f1c61287e14a8e0e943b0f341818dda8ad705c42b549e5966e34ea4f1c5571779276e0858d9093af05f42be48f18a3223c24d8cdb5110e0c224cfc8691c6d265e4478e0092b309a473e44c187a22d1225bc4b709822e5a2f7c9970bdd16b616d85ac89071cac5b2848288fb11f409d459f8b3e31ca174c2e908b60bfa405c3c9076513b64cf89b112823b3226ec29309b90d96276878a806b25644ab8365006a202a202c4051782187a4e3c8cb1d11270e4658b7a8c3f147472f861e8e470ac464f45c78b8e256c2d38722937b27cc1d8497392e633ca0d4c1a919cd0c266de8dd0858f0c2416349a590be2b1a4bdc08b11d525e60be8e52850b0a141488b9684bb07443d7825c92d30f3c756496787b6173a4a7cb8d16ce120249dc5ab1a5d246651b88b31185206e182881a922f21ac30c8c36921b3834711428b95720a2a481c1191c5123ce37f8d8091b73b144228e78917f28dc5bc4735970e21ac39a479394ee1b720dac855106506c641a879280bb01740da81b091572d9c5c648a983de2542289cb8710c2186428948a796ce2692446c6191476151a43ac387169218443fc485990c218645d4484f96ce3862421c6b104d904860908b8c905b051c6c74827962e2cd45d348238bf2140a378cac30de2318240dc49d1865203e24e8bf0900f2aec24e8aa68fef297c20c859115d9142e5c4850b072a0e0a38fc7af19710b6638f82d8829b12740a684928f27216421442398a7208e2234cb870fb62fdc66a446382823212230c46108c611a464b4667970e219432786668f170da45b885868e47310c48446e596721b72371cc310e791a3e25b845705fd19862e581390046197a2c7c8db0b1d16265c38a410b1109f63fa827d0fd919665c385c30dd10efe0a581490b350b8e1e482e286ff0d4c69c437d87320d4a19cc5ab17490c863bf85b30ee50b160e481bf09a616a43a042739c2206ca12cc97719422e2205ac0b51bdd093e5c385c3148221ac30c84be8493))))) (q (q (q (ReplayFast.packedGroup 6 0x17441d855b0d7124ae4c8898f0d6225aa491cab917162e343cf8b3f0ace184c4c8898f0e421da23e4c54704e502863e480a090072d944c486128e7b2e2c5c38619171a1e7c59f8d5105361f5c40187cd0f8e1cf214ecb8b167e0a7228bcc1b0a2d1f5e6858b8c8ed31f5c3b4409f869a027a441cc9b1a3920ee0c38583171920d651d8d628fbf2ed43ef8ca6884b10941c346cd9f2a1b32326c64d177d206e4658bd08e7b07b45c1873c90073a546a8430d879a0c341de47f7965e2ae46ce83ef1b411f3e42289f48f6b21144da438f871e0e445cb4767957206ca39bcef516fe24ac61884fc88070b6c20146e590c62b6a367c2cb09fd1ab656989c68d4712bc61b467b8f4a2cfc430861918de14c43f98a5d14be1f443e3894d0e6e1fda338ca5118dd19ae24e867a80bb01745c68b8b0f4a2cfc6d287a516d620ec52f8a5d198a26922f7c34d099d12967b584a48bab3b1442289b28b2f22cc0cf450f9d66143a2b9c95f1a3214964e98de3076e3e3426784eb8d9a0d32273c4e713a913562738f7e89a333244ea44a599923dfa241cf0f1e4110de78689ba881f1b3c4c043f78f6a26021f2c6cf12f9002e005897c876f3efc252438b9f7e220a1a6cfbf0ce10d2e2c18b8c812f025c351416582ca0f9213bc1cf04ed0cc600e883486570034742431793ba0caa171c01317f90ae60ea833084a7127c2b9424d8e360fda124c34d069509160dc81bd0dc9090e204881a83e706ec35641c5801e19aa0d4cb21086d05662a1824282ab0c6449141458bde2e2a09ac7a90ba903f620781c4810b072404240758ab601d2061c29309d5028613587cf05c61cfa02ec05d171a2d9c39283f71226324a032c35b0b2d01765c3805d171634345c4806502e209bc06187570141030e2c18b8c80cb1c9441d8b8b171a2d9c6868b89157201941ae87690a61019602e8b8b1a1a2e2441d8065170e165c39288cb171a2d9c55c84d507922cfc15084090aae061c092822304863ac418e89f301420e7409a826702962d2c39f82ff0b4622d45d28591053a1062032c583171901765c58159171a2cfc3d2861910c21fcc02e8d0d17122e3459f8b670f4a0d746bd80fd0a62244c39b87c7049101764018cb90e0634345c483c916ce030c5a2824d04a6094402e8b8b1a1a2e240618311171a2cfc3d2815919720f245b3883b0e4a2ae47098a4917f2192c6bd8ba5168a0e7415c855704a609142d78bd700ca13d202ecb89062213441e48b8d062e051402e815506ce022c4bd8c6500da0e0416a838b0a4a29442b340fd9a1a2e245c68b3f16ce1e941ae8d7b0a62244c3e887f681872e2c5c681a902b2290459f87a50c3221843f987fb164a34345c483c916ce232c07e8ac90ece2a445428a950aae159c6bd83b70f9a1f1c4108c03018607cc45889e709051d9e5c6815916ce20ec3928bf914191cb620484c50e5905665c38b8b1a1a2e241e48b8d167e1e943b383e906222e6c2b78b7b04de09fc6788159100629625bdcb8707d22e6c2b78b8b171a2cfc5b387a510761c9455c8cf118021c043a887450e821f342d18b7a94b3052452c8ce896f716442984767971a2dec3b3476984d60b8c5f2476791962e2c569885f0ed21d9c2e08cdd00a12dee5c68b8b167e1e9430887ff19e12cbe4658b2f070d14062d78500965f14745974b4d916a113a07ec1ad01f91fa63f587e9043d293e2f389b8929b191c60148db9d6625322c2c1ad16f50b86520858483e71d140f982e0914b2e3459f89fa8ed31b64116461f919e23241d945fb83f22e0c594450f9d72236c77c42e99432187a14ec617118506a6431852882b313440b88b8707d2143c0ac829d03520ba4527450f8bf615bc3d28b8b167e2d9c41e872f1a423004643876911090ba652882e889370c0c45243d79c0221e45a642438936143c1eb82429a5b0b6c21d472d893a1cb220dcab9083520fe41f8b98973f3acc7628845173d106e508841a929b3ae446d48ad92aa22b44a641978046008400d819717091b266a386c91a8933de7628ea119ed34863978e969a033aec7648ca290ef211443b41b18f4a06c267ece17101a385267bc8451c5d07be5c687a519ed07860f781e1120903f642c80fc99f70f641d944c1943213023dfc7bf1df133de5b3812099e72e5429b4abf957e1d02675ceb3198112b62568a04909f232c4274ce79dea38ba672c017002a0c346a44cd585b60b5c3044ac58c162b12667c9711366179a665ca2112ae2422636c0ad18d9331e3228cc6813b2e244bb809c998f2dac3dc4cc19d7225024f2ce6b0bd925064f2894095472b245578aa2816b231c05a47b993121ee245eca3f117915ce55d8572997f1a4462145d98bb23712657c5a9181907de5618d4309a607dc1c3491d89862472654cb8502163b72650c51917d1327e5f48dce813b02745c44c898d6234b2642cbb11bda21a263ccab917e501a62e2806882eb05d46724c7589a60e1c2d486e284f31a2413c8cf08d872e1436185f90d1131ae4f98af29427284c5c44c618e2e396234cc83b0d3131665c58a41033d315e221829b10f9314e5698ab497a722cc5c5460587a20ed2143c2870c091ee650c874889f73aec3dc4277971606fc13b84fa8c0702dc301425f84be2f4c12d40b591321e8a017c0b5005e041a624c30b1d6931165c685911a51) (q (ReplayFast.packedGroup 6 0xb862f28f27156a09565c58f05007210dc7848b9304a90a362d58ac31a122f0420289a90a3a16ec3a5877f050f19e42ed42639dea1eac27e893109063c1421b873705190956646828c81432b4c5298be080f32e340508b850b0e01e43de8c3f0c1902862c1855701422e142088b8a8143160c2ab807903a20284114c269094d028603c8b85014209545c240a181421edc1dd40a19e4e2e1403c8b89050e02841148af90f661edc61e88cb06b60d5c5c58c2b0dbe0d1c17042298812098c3d988cb17122e2c1a38af90f661edc61e8ab90b56074428a82e10dbe110c334849108fe0a2414c80af076608a41a040a19b6a346c6d184dd110e37b47008e6900f21edc569871b156a2ae477a831f1bea38ac61288db1df22e142d586ed07fe21a471b8b9f133e17542f38f67181e18343628f770b822e1c69985e5035a08045c5803909fa0282143c7b715a61c6c55a8c3d15722e142d58b8908d618342f08b5b16a22be4000828706b62e2c61588b3103e1b7c43e828b0cee1df43c08c6c850f000455c8b850b5607441438491185603dc2c5808d0fb602bc17c8aec850f2b4c38d8ab51572232c5c285ab103e1b7c43e82870cee0fbc5e98bae877737ac5b2860c868f3aa4383434185b61102170cb5116b61c6c465855105163954222877d0f021bdc26b86550b8208b430880ad043d02864dc8df312620282131cccd171504b64658ad3170e170c52082e1010622c409641ad8ef635343b94079971a0d2c2ab80790b0500de5c4835b006d04be77a83411df22114305407980f22e2428a8a2f00f22e140978b8b123206b45c4412f80f204bc22341ad868e264c24e8409101216ac42083bf16ce2a24637412f970a2e2c1858b89036e12742d584090e362b4c404814102960eec5c385c3025e098c464863b129606b409688fb1b15098e0e184f9031e29bc131444780f212745c48b85088e2464420871718c2217c1a3830b13262e2c56981b70b562cfc55a80bd070e2e04204880911de0efa26ac71b1569111e03c84471715133e2ae8368888f2e14208cccd07772e2424e82d70812310c404814107760fae4c488e114322d94306863f0e910eee0b6830b09f20f040c78aa50d7101e603c8b8c869b2b4c38d8be7138d01e65c2807910be0a062c38ad316ce014431e8adc80f3139c2ab807909ce2e1412acb8904aa2e2a131c71b11962b4c35c85df051e39545c38e5d0b86119c520866284ab070c2048ccd051e1ae422185ab0a2a2ae423f83bf08720b440a98c2a838b30946e283eb0232381203cc07916ce01e45c285871a3e18f4306407989ce2e245c283bb17163bd46f68d1b063e37d471588871b6a368c26e8c2511b63be427381c50dda0ffc4348e37173e21147628eb307ca25c44d985e700f22e120f3c61719e101e659f85ab0ab22e2428a88cb16b62d445458a9d081201e40c7849108fe063427b858b12762424483803505b633c421c86110296304a03cc5e511962d9479380831ece1ae414d887d007226e46f9895f1a3213447828f09191a3dac26a80791ece3c246468f6b08221e540f384cf069908066f687ab1206181a0e2c4e70aae3bd46f68d1b063e37d47158b851712139c1dd88871b6a368c26e8c2511b63be44658ad317c2297c52e8a511c0239a455c871b0b563acc76286ed07fe21a471b8b9f108a0f944b889b30bce1494140826317b633b43108741077e111437b84f3088e2e2c66681c5031e124423f818d09ee03dc1d9858d07da08a20e2cb3f11962b4c5c48be11c56145412a829b09de07143a6808d045a204410041c58536232c5698be10e362ad42778703038a13aa292c8cb15a62f8452f8a5d171214545c28525031e124423f818d0e12232c5698be114a22ae438d82d108722e2c0a581b7082e13dc17685c10e9a1d4c66e860c8e1330ac1a9839b04be10643848deb170e03dc07a887e8a4b3bd446d8ef915a61c6c55a8b9f1c5604fc12b8ce3039a072c2758b8a8143257c68c80a0888f2ae44658a190ec224ec22344ef95a633745ee85d289d72b4c7b38ef517122cfc01c89f3137237cc0db84df13862f043d584fd126213bc292800701790eee13483bb093e05f44658ad31b7e0b6c2d5871b157233543b080af0aae04fc6ab8ce3063a147407b858b0fb62e2c4c98b3f0179139e2c18b8c86833c1421b8f09090615ca18fc6ed13610a3668c84f109ce39ec1db8f8d09d60d02063cb8d167e36a2050cde3191a3e347b58f7b063d017602e80c7014205c4146458582222e1a063cb8d018e028413f8582863f134418f40c7971a028406385830aae2bca246c55f18f61062063c0c7171a12342c1454d971a2cfc2c88612818f01740508c3b018e0a6c5c388cf171a1e7c5c58b3f175a2c9456984668a4b3ddc7b385e50a49119e520858487cf0f9c2a6846687173dac7c6841107161e541a6834090e7212c1454803971a2cfc4018b8c9077190c4b9461b967621ca050c0a10c36017441d855708dd20ee5c68c5f0aed1da65c58b3f128624f40cf8b0c8c372e2c6868b89171a028441d8a990ed2264c4c481250c3627ca41dcb8d0142317c2bb476997162ae46868b890ed21f5a050cb8b1a1a028239ecab90d621b52050cb89124601745c58b8d167e156c21e8ab9171220ec14a8b871482186439e8d511322263c39080a09077) (ReplayFast.packedGroup 6 0x1a9c4358b8b0d42391a08cc1790b05045624e8115023229dc65f417980f205e45c280858e362b4c55a88df16ca23844bf8b8b010a1a8459f8a390ac60e1c20c887d1556216c55b8aaf0fce0d1410f88b30fc610341b44179970a05e46668b8a82f32e2c569809700f22e1412a897715a61c6c55a84090aae05f41348229093e04fc5ac8ce31c0e0b6c0bc425584aa16fc737857f14821a9c5c7836884ab34cc7938f671a361bb46f683ff063e38ac4cf88691c6e175404b8ef30bce01e44388df5110e36d46d184dd184a33dc4dc895f0bca3b145c28a250b562ae446582551e0a2e4c68c84d10569095603c887104a905e651285ab1572232c0bc82bb8a3a1a541c342b59eee3d9c6f68f050d422e4c15a849d0812045408c8691197e1f9416d83810a22244215acd190c0e378c680833b02990a1e28285fc84ab17947938f671a361bb46f683ff063e38ac4cf88691c6e175404b8ef30bce37d44438db51b4613746128cf71372257c7bb89d311b63be46f98d191bc63c9c7828f09191a0532100c5e117fd025e04b858282db31340e48200812f2e2c5c28097199905367b385e50715025e03c8b8b12ee155c04b830b036e36743508b85029a02d40b68563050d05b65c58b8500f2025c35089770aae0c2c0db8d9d029a107c1e2816d1a361bb46f683ff063e38ac4cf88691c6e17547628df51b6a3c9c63180f7056a0aec1e0842f06ae0fb47008da31856137435c8ad3184a0a6c14480f301fe3a843da8d451a66181c68087cf04aa3bec17c8cfd138d053618585570a2a127420482d7145e20240a6814b0e6616ac2698ab90e85025e2ab8096869b106447b409780f21a845c28a251716025c1ad835718561ae414d834c812f01e404b8b8486e7228c5618c54869b232c04188cb0e3621f437040978d422e2c4bb809712ee2d644d7834c812f1c6c4658229012e1fda1a6cab918a9025e62b8e5480f32e3403c86a5012d0d1e3118adc86832e041c3432b8c5a10b2172c6ef14f5025e5c68097056201e216ec1190d9211f2158cad314a6237c5b28ab30bb9025e5c58b8500f2025c1588ccd17120aec16e8b8b0ab6294c59f82e50e561cc42c88de5117623dc3db88dd0f4629d436942e594a62b4c62d871111c6237447b85e10b221e4c2b342dd85ca0b741838b0312b221fc1ad80f510310b961e283b5085e0ecc1ab895906a6049c0e5832b01f61ae215dc3c50616155c0be8bcd18c61ae41ab80fb15c62e82158c583171201e41588097078a0c2c15a81c305ca2e145c385c30aae0c2c5c483c518c60ed4217835717161f6c61585df14de17a430786151326170c5698a530e361a9c54d85291b2e087417785d315060e1c15d88b11af639144a48b3516321c3a172cb89012e0ac41728b8485f33b1443b42e99c4a2e1a172c3c506160ad45c381c30aae318c1da842f06ae2e2c3ed8c2b14de15b430786151a050ad60e185571b0e054c5f883b28563025c5c4855706160f1403c8b85179a0ecc5c587db085e264c1ab8c2b0d720a6c52982b11536238c46e88f685632e2c59f8ad314a62acc38d8d4b043a2b3c5c0887d16a20e1c2518611017a22cc10f85e10dbe27bc4f4862d0b3d09564658465171602d42d58ac3167e2b4c529871b17c208745678d0904aa2d444e185e10562255c6e5425590fa2e2c59f821d069a02f47bb800704a90a1e4708372837f185c10f412d8b82178204bc0970b0502860e981bf17162cfc2c88611017a311c4f64097825a2e140508b890a2a01e450c88c915e229f45358a730b5629e456183231a6e238413481490bc2334c143857506d20ba4269863f0dfe1c4c40681fd0a461f8404b412d91961c6c050855702fa09a42be8f771bda346c18f8df51c023824050855715a62ad45c285ab02fa2e2428a8d8904d201e42f28ef50dda0ffc715899f10d238dc2ea85e70c92095c0e5813f13e621f407b8ae70fb62f045c58dc5167e0ad409642e18d52140a15ac0070179028603c8b85158602843b08a6b051b23245698b6517c10a1e66984ce8143232c050426387c61aea096cef511b63be45cf8f2718a60952050c0a1170a16ac03c8ac319962e241318ad316b62d4462f871b1a120a1c0e1812d0aae16ac5618d87051e1abc0c7849104be13dc2c5828c825b2e1c2e182ef171602d409682e50e0e397415a829b05c10b96569800705ca26642e7859316262302143c5ab15861c6c6848b5116b62b4c6658ab515ce0a1c5778af905610a1e5c58b3f050d0ac638d8ad30b562e2c05a86110bc2087c6e589ef0c5a173c4248c72851b29e46764287800e184410f82b119e10286050807884c73c9c77a8ded1a360c7c6fa8e2b1b6a368c26e8887184a236c77c86ed07fe21a471b8b9f133e17542f38079170a3ddc13181c3170a37b403c8e2b1dea346c37683ff063e267c4348e370baa179c5cf8db51b4613746fa8887184a236c77c8f770bca0a1c38e8c2f0681098e44385e51c020be41318c2f05190d062ab8f271dea37b468d831f1bea38ac6da8da309ba221c61288db1df21bb41ff88691c6e2e7c4cf85d50bce01e45c282f91b0e33345c542f98b562b0c4438e0104c633f45e08405135214742dd851b0bb62a0433c859a85c333b412f42878bca16ac5618d091e4e0b8460c82550b56171c3a5877f12b60a1a131ce6904c5))) (q (q (ReplayFast.packedGroup 6 0x3bd475c8cc1025d014e5c38b8518f62e342af8b890bfe2894591897700a6159c44b8d75118231045ad81bd1382271409b809d0d5605c42db8a6f097d031e5c58b8d0f3e031c5c4821304fe160c5c642138a7a2e142d5879f167e139c284871b157221cc0d9878106460a345c3886b148e084c2508b5b17290c8e5c2871b10e61e04284879f167e139c191879f167e139c5c285ab157206cc38d83bb0a12212c4358a470906084c4008b5b08210c8e5c383e912ba128c2448a2115a21d543a78cf2841314f439e41f99eee17944e9814c82072e2c0818b8d1642156c2ab85670f5207e2081cb8506722e2c5c68103065e2e1c1048b8b170a040c19c86db06220c8c5e78127011a2c0a191cb8b170a040c19c82690af90826275833a83f7369c282408d829214543b5808d041107e65c68b210ace1e9c421410395622e34284833916421e7c59f86eb0fae1a7475584e7132626442c88b5b0f0e1ac42d083dd0646241c484838714e625b44b7810303f207ec67889bf11020cfa1e3cad31b950cee465833a85c30b845c2432f9bc2361c38e86f0825f3b24097431795722e144258b01078d05c60b88733170a14245c484e50bfe28942d385b718820cbc58188470536338418b40d1864a02e406843dd89820fbc56989c685c317e417043c7970a16ac425893b093509c61e3827107b913be05a85870e521644720878a89d7157c4658c7b1c7622cc09b433b970e29042e1822d0106074c19d44e78c221ffc67844e59712289404e44d7970a255428e86ab1045133e1598caa894f20f40338d20894716ac49d876684f32e142fc87ff04f1128663d848d0b2232ec3e687c704fe1c6c2a8449b870e17e4197448390d61e7c5c285090abe123463d8b47148e1ac4442859110021fec6c28ad119762ee45ca87c70fa2084c3638b4888fb3a4c241446588ca1aaa199c80d06650fc61f88b8a88eb0a345de807888cb227c60a8904888f2ce43a381c4888b0c54619444193462242217c4f7078a0ef2140c141039623b20c0cb890ab60ca45b2818503023394140836685772e2c520898f0b2d0a065c482d7057504b62048c90810b2e340428b670aee2e14042828116ce2194096824c810b2e2c5c28ccd010a278c2c14281971a2e1421787af10be0a02217cb8d085e160a218c925121110be04289e3170d0ab62dc82ac883f16ac595440d862a155c07b43f193122cfc26543c1804a1e0c48a4349893a32fa1a3c2690ad50ca62ad8bb6863f0fa424d4317862e1dc2143c6d511b223da042c34b0aae2e2c1438b8500f21034042828d19990a1e5c28287171a11c45c542bb878a00da143c079081a02145c38287051b0c540b64287971a2e2c1f58b84838b1c5c38e86b882db0fa407b4085810a2e3208ac935124e2422042cb8900f210345c2827f010a2ae438d85ab144a1a844658ad30e76242449381ac810b2e2438d83f1170a2e240428b850b5601e41468f77081a2a2454b8a91062a2e245c383e91c9e10c4699871b093a0d2468d86ed1bda0ffc18f886907ca221c6da827f1b4613746fa85ed043a139420485e51de63d9c7938a8d17163c141948871050e2cfc6218e01068e116c22e81791c56071408a83c102da13b45c98ebb0bce34644db84f109a2378c0a68c8d1e123be430586a1156a0aea1f8cb8b167e25dc4358ad314821a8455a887d16150a36146807915722e142d5840d062a2e245c383e91c9e10c4699871b093a346c3768ded07fe0c7c43483e5110e36d413f8da309ba37d42f6821d09ca10242f28ef31ece3c9c5468b8b1e0a0ca44388287167e310c700894f08b611740bc8e2b038a04540b683c109da3aec5c985e71a3226dc27884d11eee378c0a68c8d1e123be46518ad30d422ad446582bb857633f41f842878e3612742d581c3171225dc1478a8d08860ca41df8e5518f2274414344118c5a2afc5cc440d8b062e321e0cded1a360c7c6fa8e090932221c37683ff10d238dc6da89411d762b4c55a83c0880b1ecc5a343c182da1eac6998cfd0b490eee38d88490efa0a2a1c5c6c10c590d1e5b38d1f190e253a0bccdb502f10d1628a8a2e85cb1cbc5568acb164d05b66f68d1b09ba39a40b68b8480f301e45c642b580f22e3204bc975012d087670f8a31096100d601a8afa83e72ad41c341799b46221c6104097916607ca03ccb85012e01e45b38c871a3d01e604b807916ce2e2c4bb8c6e825b2d9c52e8a97190e33441a34097812e0466569871b1569025e04b8b8700f22e142bf8178812f087415a855b170a01e4745826915a6046458f8097171625dc450853316b2095c581873305361a841c38be7025a0b0210ec21d0232294c5698b8500f22c7c04b8cd30e361284353898517162cfc4508617043e1a8428284d305c90cee5c383870c1e1bec2f4421d80f2046410e8b1f0c9210c45ff8b8a843b0ad419d834505361c6c10e43458ab21ae43998a9315690cee04b807917162e1408c8b1f06e60c2c21888a1167e0ad42ac833b1c9e1a843ed8b0b09a61bbc1a2829b0e3621f21a2c6b90e6629ea19dcb1f0862228459f85690f12134c38d86ef0dfe21f420b886d10b62b0455e87e7043e11d43ee871285f32a7410e42b58232294c08c8cd300f22c7c5c58977167e2c443db8a530d4e2acc6a542558aae063c35c40fd831a03f20bccad31cde) (ReplayFast.packedGroup 6 0x2e344c98991025e164418f86a7155223ec6e541a9971a2cfc309812f035108a6003872d0aed06a65698b8d0f3e2cfc3098567131e26441fa8813100e1b740a581a882432e340428b8b170a26244018cd914ba23841a640d1824203445c5412182de001c5c48557078a2e2c09089e300f22954114835b1856090a090cb8d0f3e0482114c2cd02e104be4c9812e82df2e146668b8a825f2624631410395a61c6c66986a70e1902e63938c94813728fc37240538b562ae415c4007800e070c029408d82de1b82003cb8b0206023404d8b8d011a040c5c280b9011a014c12880068173232c6ff4007971a023405c8b8b020621e468d86ed1c02103c4228ec51d66001c09780671062205c4528296825f040c5c2808d107a0a1a003cf77170a2e3405c8b8b011a040c27785e51ece33346638f27167e21e47008ec500a607447598d1b0dda0a8431c80670c7a001c4188d331b46205c11488a5110e1ec46428db51dea137473583d7173e04ba150cb85171a0234081883d050d0a5e3d88c851dea333a143cb671a4109a674787b8811b02342ab834a811b2e34081808d1646014c5c5897716b102b6465841e811b2e1404685ab0172232c55c8ccb171a040c284884b1716014c0e883bb16fa1c6c439878103862e342c988cb01062b4c27389c3147e2084056408d80a6070c046817d02062e2c02981d104d21e1c14d86b884d305f408180b917162e2402981d1171a2cfc2738ad3138e06dc18d831d174102e605c82690205076644581d884f316ac4258ab90e360ae2134cd0d171502e605c834a841304e43488abb14ae2f120ecc49f081230d205cc053171202e45c581c30aae0c540b68b87171a040c02981d1170a2cfc30c886b122e33c413f88010ff616ac4258ab90b361afc3e5876f17de27ac3ed8a45146a28ac1dc841106ba2f2a05ccb8b171202e45c2810300a607645ef855714320c545c688d508e22e1c1f4827f0622128c37a8c2b0b56212c2fc80610d86158205ccb8d020609fc05c4103971602140818dab170a014c0e880850206082415a8b8d016a2cfc0e6825103962d9c5298ab111962bfc6bd83fb04d2213c4f9858b0712311463582788413070c0e68251039607441438805171a2e1c2e48619171a2cfc5b38a53156234a457f8b431af60dd42a484c10fb611a433a84648207021402981d1171a2cfc0818989052506ce5c681b31175040e5c68b85020601e466689e30b05040e0298b8d167e02140e88a5304120a1c2ad85571176159c4c7899107ea29fc0814209810a2ac40298b8d14a6072c0e6880503862cfc0e88b85170e21ac63d8619080a2eb42c88b5911762c7c2ad8b89052e18d438380f70d62226452687db0c1222bc104428787d2072c0e68805171a05b41ba828717110a5e5c3861910d62e3459f85f701ed0a4e5c68b6514a622ea143cb1f16b1082605e865b070d014e5c5805304122e345c287a5107a2d9c3978d210c82321c2a685670fb21e6a04dcb8d0f4a2d9c5c28b89164617fc04d89fb12ee159c6208419190e27145834209971608245c6808500a62d9c06842798dce1592134ca530f1d08265c6805316ce0822114c7170b561a6442f883d045108265c5820904d2014c0428b85114a129c5c4426997162e140298209010a2e342c382690c1909b65c6853d0a9909a65c28b8d00a61e9438b85ab107a18f44c885f310ae2b743458867145628842088b17166a2e9a114c8cb15720b645f987410f161d443ac875b115a21d2003cb8d190e001a109c2af0e021212003cb8d167e001c4a7412f9a360a4c26e8e6b1c123c1421b8b8b170a04bc2b987a117260b7437c4209971a1a9402941b398ba22da0b8c3570625014e029808502e20ac45c6417180a602145c2817106e62e240d9855708e906ce2c18b8c81a32e3452980d082e32e146668b8a826f2e2458f887a81a3334c49580d082072e3413688d914a6034472d859081a32ac45c68a5304da234c1434053971a014c5c58b8501a22d943dc40d197162e140298cd90c86031e5c68419100502e61ed8b850b56212c3cf8a1911aa128c38d85f904f221cc3448b37167a0e2a029c05314a22e345c28a5314be297406380d1017203445c68053170a2e2c2468b870af2378205cc84b0e3615e42c18b7d18f215440a58103170a212c5be8ab90b56232c569870705c2135c05c81b282072e1c1478d870542096c23f8491171613942c683df01ee115c1f18c4e81a32e145c68053018e1e7c4658a5f1716020c59f84e7109616ac38d8ab9057208b41c385c1064a10642c881be818f014c5c28b8d171612345c383e91a1a2e242068582817302e460b405380a6156c2ab8b8b171a2cfc30989910411014e0298103171a2e1428488cb15a62e2c04180c704520232063c3bb109616ac2c1871b157209345be88730aa2332c5ad84e50f0218b40a58593104202b40638b871b0e122c0c6847f0922063c27b858d00de162c4e3829708be0f4a063c8cb0abe38ec45984ce815b2b4c5c6879f172a1f5c2738cf11392271a046c5831719014e5c280530b56212c5c58b8d0a120eec159871b15722df4606887309ca1e04046828d170e157c63d86b10b220c5c510859301a2184c13986ab16b617e430780ad17722054319408d8b062e32029cb8b018e37840298311160609a40468958825f)) (q (ReplayFast.packedGroup 6 0x4941588357185610240ac84b9026a2e5c28f82911696102406180bb02a2055c0aa84f6826b099c44d40c3972e08ac1ca8164813b2ae45c58a3b1786106409a86150f9100e65c68583171634345c483c91dea017438d8ad3156a00e45c68b3f0f3e21e4782809d1eee3b146da8da3080226c41668979110e0b24467830b1d662114061831d06360274447805d064a0dfa061cbb109ce0d744b8846713863c9c4d98b871a6628cc51f8d2b1dd20b844c98e1f0fae01d45cf8b1d16422e4c3168f6709be34644398de31a3a07e40618e6685932e2c6868b89171a2cfc3cf805d0e362b4c55a81b705de0d141a0809d06ea2e2c02e8ad31cde0b244718a9b152e1532164c05d0e36170c4358ad3171a2e2c6868b89036e299444782c886eb223c5c3434591c6237454d8a9711ed0bbe4c4837485932e2c30c85c310d606dc59f82130dd22ddc4c9821e84d31f6c51b88a883af170c1a285a48357217c6628a4a813b2e342c18b8d092206340c78ad3171602745fe835d15722e2c5c68491091606340c78ad307922ff427b898916ca0bbc65681ab170e2974032826918560b240eb435d8f3e0e3204ec8cb01062b4c5c4809d164625dc44484870fb6270a1a0c4e706810bbe02e8b8d11be2b4c38d80d117ee170c1ae82ef00ea259a069c28f1d4a034c2be41c1967e1e7c30c81c0877302f430043b78fb630e21c6cb3f09ce0b9a194c427065221f2170c99705c10c965c58b8705762b4c34d40c381862e1c3d0899706490e2e24e82d70b62153a1a7ca1111920d3a1b0c0030f2d0d7e5c58b87049e21ac2e1861914820c0c541821f173a151c4ee89e10efe2e0c55a8ad506a20d841af874084272e2c5c38b0904260aec38a8c1a84272e2c4c48b3f170e093c58482bb10d60fc418184630426306a1c4c0ef01d10dd64c98b7686e713dc313435d8f4e1ea42e1858f0c390d463598424869b1af4290409f9dd233044af8b931a323ddc2f2809e82a302ec1a8815119790d2e4588cc2868f2d34263434590d61fac2e9433f8f3e2d245238b8a867701844ca433995a62cb461684e8866328dc728432f8efe369a194c29b154d07ee4358ce303f50c965c38d33183e1be2191c87d16f10c865578ea6863f17142e18585020d0c5e72482c483af09ac0e1852103ae13fa09cc10d021604e2117c22f172d0ad625b82fe847f2e1c39a84051835073e3bf83210b6608fa0e0c1d5039e070443582b4861f16a4772430390d621f2171c85b0cdd0b865988db51b46221c7248e6082df2e3459f816e85bb0b6c5e442d990a6184a005c44900150b364bc800a82d3051c010801d0d2205a2162c9e50bb2304424c42b9972611f443882b8855f257c16242a189f61efa04fcde309a20a84157809e858b2e4c4e98d190542378c15785ee85733bd473242b596920e1c37f87f88567279410e4169803a00841e0416582d2059c0b24291899a0a441f342b1801a0b8a157cf8d0d990a867ca83b6852f26d421b4287936a26da13bc51914fa34b2104c6a3041109c633d8b8c84db0d345c6420184022e32121c2771711075e012833083032d9c194412f90be3aaa096c8d70c9900be41a8b868037007c00d802e8187138c5c38d33183e030a05ccb61017104862a282708207075c6e040d1948a186a05ccad11471026e32183f8810b237c06880b919b501e641e8c871a41014e5b1809a809b2e340268b67171a014c042807917122c7c5c5804d12ee14c203cc053010a2e34026868d00a602140268b8b171a001c0978d2880a72e2c0268053170901d64138b8c80a72e345b3883d1a421904643826c809b090c0908053171a2e2c03a8085009a2c7c4bb8bff0f6e040a026c053024201e45c6804d04860604003407593c601e2029c0531a1a2e2a029cb85171601d45c6804d18be14f40298b891096160c003812d1709014e5c68b3f00a616440b74075848601342ad8e8b050e2e2c090804d000e01d46868345171101d65c68b2115a6156c59f879f1a1a1bac3eb84e71712264c4c789910b220f14695807507ea17045328947185a22c44e584e90fe10a1e121804d0ab629c2096ca8b025a16ac1df4243970a33345c542299856090a090cb8b024208a46868084845304845c58b8d163e2cfc4bb8ba703a20134114855b050e2e1c14b811902422e2c5c6804d0ab625dc58f8229167e2e9c1438b87170a001c181816d11423a1c516856909a61c6c3db83870dde29ec3248102850f2e340908b1f17162cfc4bb8ba70f6e1ecc1438b84852f1c6c559800706062e141f4816d052a0d1c7278443058a344a143c533195508a65c68b65009906a65c6899306b613dc3eb8a610a320e320b7cb8d0f3e349a090cb89171a01342ad8007078a04845b28e8682432e146668b8a809b04840268b8d010a2e2c4bb898c824301346868b8a81a3285451b88df1d1e282a05cca371075014e42580b8809b001c5c480d1010a2e2c0268a510351013609080d1171a05bc5c48b8b0e3602145c2884b15a6001c16b83c51196160c2bc83eb00a60c2c24e86af036e35247438e89061e0e84026412184522e34068808517162cfc3cf84e702de2e2400381210352297c1438297171203440b7812107d210342bb42978aee1f5c5288ad3171a1e7c59f855706162f2c54b866b036e117c5c08ab511e60e1a143cad31712) (ReplayFast.packedGroup 6 0x6662b786110af60412041c85f10fa020c5bc419797162b4c43e8ab5117d05ee5c5800310fa22fa0bbc5af0cfa32a20b8c5af176905be5af8ad5168222f2046cb8b0a0a2de410f87db188e1844444808c82db22541da4151971a03942404139831a072c5638b8d17122d9c4b2898c824f2e3458f8c771a45048628a8a510832380c1be4103970e186432d81ed170616dc2ed876f069902ce01c804c814b029405940e5967e2e2a069cb3f1715031e1a98cb106cd030e19b8db5110e0c5a05dca19174502e65c482d1142502ce05981fc815733f40fa40a18396386a04ecded110e087204cc52d0e2e0caa045c7171569021e6f68bb307fe2cc44348db51b46221c72482b281072cfc5c5408185ea176a03cc40f07ca21e46f683fe80eb023c08580e280cb35f41a4405d8536217c12f405781562a1a024c55702d900e601c85570b062e3201ccb8b007234345c4403980ba01245c5803900ae1b645c383e912ba019201cc05d0072015c5c38c0b171a2e2c12c804900ea015c14f8b8680eb1e7c6868bff167e1ff437f80c317121464628817705aa13dc1b98bc71009015e0248b8d03822e2a024c04900ba2e2c03a8057170e0fa44ae8d0d171101d602e8b8b009201d45c6805d1716096402488d311b2360c03c8b8b00ba012446a80391ab605ec0bb8e8d1a1a2e2203ccbff10d61f4c5234075970e0fa44ae8d0d1711015e0f78b8d00ba09645b3872f07e602ec46988d900ea312c46a805d052200e4081827f119e09bc1e48b7712ba0ac41ab8bfd0242049c01e8057180a309c4b18c99067a0cd41bb837106f6047c1808bc50702294416c809c80eb08e45c44049971602045c6879f00ba00e413782591a1a2ffc59f807517122c841e480490e5e2d9c637885f00f2297452f827f062202e45a2835b024e028400780bb170e065c6e68db715762b4c3174049807234345c48b8d00ba096459f83c904de034c01c80811a1a2e245c6805d04b21e7c5ff880314ba297c13f8083170e302c024809909ed012602e8b8d010209643cf8bff1006297452f803904fe020c5c38d0d1712189c04c88051c6601740408d0d17122e3412c879f17fe200c52e8a5f00722c8413f8083170e189c3d68c0b062229441e48b3f09ce146413788050736022c5e380c705b6021c09c8abb0ec603941e4876309ea125c024890b07de301a072c4f5070e01244fc859c81a72d141ab835b024e1b2c09f81cb014102ee5c68b6718de297c52e864704e102e65b3872f163a0b9405c8cc5036a141c24740a187922d141ad8e8d100a356401e8c05076a2e1c2e287db0c3212fc3b7854702e1026601c81cb18cd021e0458b8707d20f243cc80e909820ff42d080430b8a2bf4104408381722d9458e879f10d6306c523878d172a1f445658aad13162aa2040cb8b00ca34345c44065971a017401c826f0792021c5c6805d1716096401c8b6504fe0c4404087a505ca01d40418b87181601943144087968a0d5c1ad81270afa09fc0818d5902a22e1a041c7a50e5e2d9406888650362193c214878d107d0206188810304fe0a440908b8b079209bc6ad817b08161ccc09384f70dea2e1c04380810116096c49c8db9043608340728031042a037c08f819d033202ec4748a9f07022b5c472406795a62e1c754869a80bb2e2c02e872f15a62e345b380390d4a094c465826f1a1a034c5c483c9010634345c4803900ba2e340338b6710be1e7c56c40839bfe2a7c6e685150cc101765c6879f007209bc02e8733027e15f4395873111962e2c05080830b221e1c1c3822d11621d7466e83f50832224c448405d80ba2e246868b8a80bb232c5c68ad3091205bc1e48b8b0132232c02e8083171a2cfc0d5879f15a600e4102849f09ce1e1c20481651d1214741c385cb0b8224dc0db82690446001418e899303520ddc27f84f705b62734072839d0bae0da4336879c82df2e344658ad300720a6c570848881332e3459f81ab11961e7c01c86eb14a602645ea816f09ce2b844c985911a5634420d5c8cb171a0174569803904de2e1c73781ab0e661cc42be886b0f3e2e2c05081c108cd06ae5c58b8700ba170c4358b8d007209bc6868ccd049e05940d5822917121adc1d08d5b02f6026402181a1033a0f243cc8db284532e1c2e1886b1a1a3334127816517121adc4b141ab8b8621ac3cf8b3f09ce05920b8c6bd12c5034e3978b8710ca034a0b2c8cb15a60b041164157931233143a440d394822e3402e8ad301a62e345b387a5164625dc2b3853912261bca069cb8911960ba403389131da1026635280990e66356a04cca5315a61a944eb870480e73ba4157403980ba00e43bd80730e360ca413a887d027e0e9c55c82790b5e0c0c4658099170e2b4c5c6862f031e2e2c6868b890792258c27b86cf09e9030e3cf87fd074e1e1c0e08b3f05362e1c67883e91d010276677844d14a211e2039cab916d100e601c8583171900e655c8caf00720c545c58b8d1a1a2cfc12c8b890792030c01c8b8b1a1a2e245c682590f3e0c441e48073167e2ae418a88d510062d9452e8a5f013a06ac5c38cf906b630ac06984e704e628dc28e826b181235a2061c6d1076a2e1c3ed886b0c32151c19f81c3018501ce1e68b8d1a1a1e7c12c8b8917fe0b5c0b8851916420c14039835b045105465f68b67161d030e18a83e10522)))) (q (q (q (ReplayFast.packedGroup 6 0x21642894009801220a401c826b00ca025400481d10a2a02a4563818f031a13dc0ba8b8d0f6603942ab8c69140627fc5c58213016211ec4f98b9115da13fc4598e8f16e902c62ab800903a231a45c680e5158e1c74135825f0536063c032887d031a13dc10980b1183a06a407a80b910fe30aa032c00903a201942ab8c6904262e32032cb8d01ca002401c824b1406281c50489f913fe041400481d104d6097c14d855718d22b1c38e81df13b2190c5c48175140628244fc8409033e0f340b08d7f008a2e2c032851905b6273c2ca8a9102fd067e00481d1158e09ac12f829b0e3a2e342ab8c69035104162f0819f17122e2c0728aeb116604120cfc9cf04860bec17e862b033e199421982ab0cad05fe0e7850482eb05d400481d1158e06340c7826b007213dc5ab84351916284a0bacc8b1711002600480e5171905860868cb28223043465a40098012282450186510ca601d2082c44111e901d668b8b8c8013155c004831d063612441bf4009971a280c50488bb14be297460d8b8705e2278c0d98a89152229445e5826b140e27e40048ac704be0174641828905322f8c03a83cd079225a416e816080eb2e345018a091176297c52e8c1b170e0bc44f18bcb152209ac004805d17c62b1c0c6818f140e06cc6418e8f1512294445b85190aae27e44ff8075008a2e2c05e82e706e62e240b089ad05b60d8457a4009971a280c50488bb14be297460d8b8705e2278c74781b315122a4452888b70a322f2c2ab826b140e27e40828075038e2e345018a091176297c52e8c1b170e09ac747810500ea06cc08d8a9114a222dc28c8bcb0aae281c16d805902fe320c24a86b905120a6400480950a4226bc1c1838f09fd00265048a03036609ac45b8519117629445c68a5d14be3a3c0828c1b170e01d416d817f093a2a444ff855705e2278c5038bcb190604fc004811b13f201dc5c4888d1636268c0ba8b8707560f8c088862d0ee21714083856f043d071e0e38045120e05842d78497074e338c5da81eb09fe04fc22d8c7d087d0116022865d04cd071e03a809507160b820bfc54f087207ac0184105839a2e345018a091176297c52e8c1b170e278c17881b302362a245488a51116e14645e5855704d6281c4fc89ff00ee0f341e483a3073e0f0c0ba8c7d1856091c5f482cb09fe0414211856f0b8a33c416182ed05b605820bacb8914be297460d8b8715122a4452886b9027e2a945f18161113a09dc0a5830f017a0e1a0b0ca5d14be1f0c48384190466090447f872319e101de5c6807713122e2a03bc077009a05f456381cb039a27cc5c680e50aae394c42e829b04d62d945e58293174e22ec06e85191486297c52e8bbb093e052408d827f08ae1164249843903ea05841328aa512d20f8c6b080c506fe00f400c89db0a8101de03b8b8c810305fc01e8091180901de2ab849f16d6071c03b808102ea217c072848114a22a640be8c3315222e2c3088617146e343c20c41c7971a26245c540778cce155c03b415782921db203bcb8b146e01345c58dab093e2e345b589890a6214640a88a510b021cbc05184ff17761ebc42f8077074608c43228e350d0e2a5c5054077971a2e2c4c48b6b02a2039446182fd1b56127c528808102ea1cbc3d7885f009a05f46198a9114be2a5c6718cc50672282c41983310d0e01da0a2c7af01ca300209ec17f180902065c681c7062a2e2c4c483a5009a0eb41118667119e09ec09e80e506961ebc07281451716262410f885f02de2dac3f98ba90a7e02f41ac8701198a055c173851d070e283c50b89f1159a30643af874f1732020441941c785de013413d8b8b038e0b945c383a518462e346d58da5198e294403a863705d22eec086823085df1ebc5c641c796d62e3209ec1c702790ba631b854085cb18645c54175971605d45c642e1892e241a0bac1750ca619445b58989083231ba0bac04d05c22e1c3d780e516d602cc13d8dab0292127c204863702ea028c5dd8b6b131209ec66387490306286c5c4865f012a180a170c2e10f5e218452380e516d6013431b8dab016609ec24f814902ea10240518ddf03fa023c2a042e193060132051c49f0292028c5dd42d9971a294c0a842d792ee2e2a168cdb508020c2416280c309ba220c69942cd971618642828d068593156c5b38d3885672d945c642af840e07f428c81d1116d0ab610381fd054314645ac42799ece12940fc4275971a074407281b281a72e2c30880d3043d08e61358b89047220aa139c3e3080d09c64bb85a4833314145c38b79043e1f6c0cc426f93122e32133c49d01c1094e069825282132e2c084854684b31ebc06988b684a7178445b4239812a0282115c8bb02a210f201dc6ff00761fba114c71d0e2e095a055c4991b8a02ac26c421b801a005467a42199716262430c83b883eb2e1c51e88df170e306c0fa421597162e1c52088cb0b4a17ec0f68b83055908365c58619099634fc4684209970e2e2c30c857714820d7c32c821e840b14141db41299b6a030c44382a10c0e0c0c09441f595a60ba20f7c8051c7d070630f83d9015d06d63508218836328945d141ab8dc207246d08387150a13520d4c87d0d420d3a058cb8b016231245698ab50661067637f880d0fe905e66f68db51b4610044438309166611244348e37010e12c47158d33175605e204ec9e50139) (ReplayFast.packedGroup 6 0x44427f8381020e033c0348ad708aa1144099815b02be14aa06dc29305561ac205bc0e5067a239a035c0ab01ca03140668b4f00d601341358b8b06ae2e2406280cd169e04bc09f8b5903460d3a035c0b7025200041ab8b8901561c0406d8017002a07640a480c5019a39cc04f80e51716032c5a781370e6602ac0a4804d018a0334739809f07d20d5c5c48b8b019600045a7806b1bb60cf40dc81da826f01ac1a68ddb11962e9c19e82b31d1e14641fa836914ce1d945474129978a04a40d18bc8825314641a68ba6816f00045c5804d04d6027c14f812901962d3c19281b9016e31ec17a82fc816f02ac026826b00722d3c0a48b8b055a0334062809f1ce20fa414f8137034202dc22d84ff064a39cc065800103b60f0c552825b040607442b782fa834339cc026826b178a2f240f284a903422c0c1448299172e325c71c40db98f60e2c1b4406b809a117422d84ff04d600e41f483c301b62a941568423040601ac65b41db84d600e40a482ad016e116c27f8ddb14d20acc348826d00d637741fe41b9809a036c6ed82b31b3209b209bc149009a09ac01c80e5069a32945d382fd05f614642b78bc502221a44047823b055904a61fa8733027e0c92055c04d06ae2e246928b8b169e02ac072837d174e074463440ab86ae2e24692809f01ca2e2c0658001169e0df426482b3174e08040e8826b04b602ac1e68a1d07960dd44718d1081572e2c5a78357171234941be826b01ca2e9c0e8825b0536000410084c90566027c06588d90156289c1e58ddb06ea3442055c8d915622e2445187311a4a03945d38293055613241338265191204dc15481db13ba2784094409f81ca0d5c5c48b8b00022d3c5c386190482013413583d9013e099c13281e9065627744f080ab1a4a2e9c1008b59052631a412d8721053616f40dc40ab970e0d5c5c48b4f01ca07a403e8b8b0c320cac04f83d90482013405581ed03c231a40e881c316b226744d181dc83db02ac5c3835717122d3c07281e900fa027c0f0872d060102ae0628241169e2e2c02683d901560c020f0c0e50e360d7a0eec86b157207740f685a90cb607c40f085da83d32e2c5208b8680c7143403141b9897e030c094c6ff0f0a1dda061c9df13c214141a88acb03d1027e5a780c51716090402683d9013e0d5c5c480e509920c04055c3c105421a7a04fc35717122d3c4c682411c560f6c1ec804d17162e1c30c80e506ae3bcc5c480c5019a00045a780c3009a2e2c5c383d914823d9c1208e2b007237b46988bb307fe368c19b88691c6e267c1ed89870c320d5c5c4887101ca3bcc7828001169e21ac0948c690e5a07440e18cdf1c020eb460d870716663c9c68e80ab013d04a65c3835717122d3c0728b8b148201f430c854709a61c6c4358e1c81872ae4435871b01862e1c5c58c6903a2070c1878214818708245c58b8707ba34747828871007237b46988bb307fe368c19b88691c6e267c4c38ee91ece030c6608b9309be1c6c07281290e362e1c4358ab91716186407285bd13b20852094c2f500ea18dc0dc80590a2e3c9c0948d19021609e21eec38b18f609b21edceb307b61cb418043db970e0d5c5c48b4f01ca2e2c520807d0c32151c269871b10d638721ecc5570601041608282fe87af12bc1a74241970e2d3c120833581ca0cd2120c57117162e1c30c80e506ae2e245a7894f174e09041cf8589043e35944d3853487a7368c06143cb8fb627f41da43c598562b1a1e0c17d0f810cd619a894e807300e4026406580ca2e320fac1f51719073e0e78b8c82f305e45c6416f82de2e320dac1b517190b361668b8c85af0b5c5c6425984b22e32138c2711719020e0418b8c81a7034c5c6425384a62e320bac175171905fe0bf8b8c824304845c642c985922e32072c0e517190efe3188b8c813302645c64137826e2e321dcc447171906060c08b8c85770aec5c643b7948e2e321d6c405171903460688b8c874b1da45c6429d853a2e321d1c7b917190e7e62c8b8c816b02d45c643958d1a2e321c6caa117190e2e2bf8b8c870719245c6425d84ba2e321bec8a717190dee38f8b8c86ef19cc5c643758d422e321b9c48917190a8e1518b8c86e318345c643618a5a2e32028c05117190d765aa8b8c86b321345c6434f9c0e2e321a6ce5317190d2e4e88b8c868337545c6433f99a62e3219ec56317190ce64808b8c866b244c5c6432b9a0e2e32194cd1f17190c9666e8b8c864731f45c6431799062e32188c3cb17190c3e5d68b8c860b18bc5c643018b062e3217ec7d517190bee29f8b8c85eb17845c642ef8b262e32176cb3517190ba652e8b8c85cf263c5c642e5962a2e32170cae517190b764c88b8c85972c6c5c642c395ee2e32155c7b317190a4e3db8b8c84f7296c5c6426796a22e32132cb5b1719092e5ae8b8c848f2d4c5c6424194be2e32119ce650217042c5c54055809a00e40e6805484631454640421990be0464191410b9e0a21c473140e1821604340704213970e359c5c540658f5e03945c5898900c9071e56181c6840b125464f406597162e1c327806483eb101432341df8dfe1ad20e7cb8b01ca08145bc41c78b5202ba0d4c31d1015067e113820682ff2e2c5c38a3b047e03942f0886b0b6e08620bacb8b14760862088c111170d01166be8044820b00e4500869081630cc45c54065970e)) (q (ReplayFast.packedGroup 6 0xb741738193014e03b461483c501ea02720c9c04d1716155c5c3819309220dfa0d6cc61082903b63c5839d0e0227cc064856f0139029e2ab8b75014e03b443f8c2a834709bc5c541a18ab60f2a0cdc71718c200ac2ab8199809a0a8c07288a915a60dd409781f2832f01341e482230dfa06da0cac04d0022005c18d8bfc832707d45844171835e2e1c2de8170832301340d2819b0aaa00242e08a6283070d4c12f402b809a00ac004830082f3008c00f82d30691024e5c48093072d05c611f8b8c82cf160c5c6404183a2070c3f6403d9bb23c140b34007807a0104003416f97123bcc660815c827b04f45c4416d87a637146988b33046a3802056cec51d66211410b80ac82cf37b41628217108a02b20aec15d171505865c386470b11057e55c8b29083e05c2052c1c3014905764388e9a82b73304527411797163c1408b4071919608b202bc05700e104f677982328263266c4d788b6825b267408ec9a31d2102b656280ac822f0a1c14b887119cd043e26e8bfb1c9102ce46485cc80cb2ccc03240a5809a156c63440658f42221c734402b971615c45b6802b0a2a060c5c4402b84de01945b68183016600e40528b6d11be01341358a3704de00ac5054065818a043c0a08b6d04de054417488df009a0394052826b146e282c50d8a190306154c5c480e300ca13fc1c9811d043e13dc30b839904d9043e46f8b6d009a09bc3388039014a09ac51b8a0b143628640c18553027a2e22015c04d171202543928a1b1432285c50789f1017600c40ad815d05aa116c1c98c710262045c1c8802b021e057c0468161071900ae55c804d012a1c9413788df16da2e1c015812d17b208840ff814b0e7e20dc0af8aa306ee0bbc30a821e82c32b5c52882fe82bf046c20482b482bb089427f802a82b7286c33f811d10dd051617282ed116d02ce5b68077072a02cc0c18b888167237c5b680a5009a28dc1378a0b1436286404a814904d602cc338813d8a2a00c40718c8f046102965b688df009a09ac51b826f141600e40a3845d004a008400e83a704de237c5b680c501ca14c4338863704ee19745f48abb0aa635a405281fd0a3a24544084137906e173a084c1c903aa042209ac015124104ce5088604825f074c0e481d50fb62c2a094c0e5045504560e0800682231f7c5c24105820a0132083c2711715031e01c80c681c3218c0b740df84d6276a06dc0390471033e0e18134819b09ac07440cb863a04f2064c1451719031645582d8814300e405040ad85722e2a055c0e5129d027e45587ba813b0734475409b839a23aa03fc0390be1014601c8a0080572e1c5c58b4f0a2a081c0fe81d100fe014427b8b850792037c015809b0386081a04dc0e5066a218430c8cdf04a23502028c8ab0e4a0d72014c029060101166f6809c8053155c04f8b4f008a014404d8051008a0d5c5c48b4f00520e94392808c8137278c5db8189074a0232028cad300a102165c585a50331014602280e501962d3c04d80ad00a212744a781871c61014606280ab010a146402280ad0d3e026c026835717122d3c02840b78012060a028c57105ca0b2c0728b8b00a60d145e5881b157202dc30b80510b4636bc0da895705e502de5c5821f1dc614142e7885513062ea2056c09b1156189204dc045013e278c5db8189011b232c55c8304810b01140268b8b169e02145a780e50ae22e9a042cb5918d101a61ba8387113a073a022c0ab009a027c072835717122e2c06280cb019a00045a7811900d20f340428b8917161c6c569804d01ca0e9c37f887d06061dec1718773053621b42e285c104d6080418083d7059614640268b8b093a01141a580e1029603e420b856f06410216198816c80d30d5c5c48b8b0e3601a408c8ad30156013404f80e5018a032c0668001169e0c0455c88cb011a0e9c37f8c6110fa1dec1718773053621b42e0826b04b61ae417a820108fe22341658bc90696173c22d81eb015a1404594406980d20d5c5c4804d0196027c1f48889010901a6034885f0e5e027c02680e506ae2e245a78197143901a603480ab009a09ac04f80c5019a2b4c04d83cd143a35f40b088df06921a4438d8bc915760c1204dc3571712027c02683e901962224042c8cb15a60dd4072871b060206ac039c6ff10fa1dec3b985c5128a24fc256406b80e602ba034c06b00d2026c0268069013e0d5c5c480cb04d62e2c00081d10556096c144829912d2376c159808481372b4c0728b4f174e027c0268b8b06ae2e2406280cb019a02dc072871b00020cf415988e704da170404d40b7943a376c1f083cf154a1ae44658ab90b561c6c191834b0296105c3bd81b480e701cc55a889d070e04540d64073926610c2034c06b0156027c1ab8b89018a0324066801700222d3c5e48abb00d211fc0c881950326057425a84ab00e6036c1df4073979211fc38d804d053e03945c58ba70a3201640ad8451089e2b5c26684bd0a560c5c0b380b7143a12ca034c0c5019a02ac5e48abb007237b404f804d053e38040358da3080226c45998db5001638ac0bc84210e36179413583e91ece03941ab8ef317123c145c580c9002e2d3c69c86b9027e07445ac82990a3210ec02c814b03d6078c20b8e150ef61dfc6e284ed00d22aec7bb88710e061d3c2288477060a02dc7938a1d19d601ca034c2fd04fa0bec1c3856f000a) (ReplayFast.packedGroup 6 0xac2ab88a8803f0134135810f0d72097c2ad854308da127416980e880332e2c026818f00220034003826b00320cec18c8061006616bc2ab809307d204fc0998049157200340088093013a03945ff801f15362a5c45d401f813a2ca4483851d1346034a00cc011001a024c0038019009a155c0c7826b027e03945d48375013a087c4ef83870b7601c200cc31d009a185c00f818f000e155c00c8399001a0044049809d01ca0acc03a4019806a00644ca819b115203ec35c4019809a063c2ab826b027e0034008809315a600640078ab9153a008a01ac00d0022024c1cc809d01ca01d2013c09d01ca3494093827b1181008e0268557000e0dd404e826b01ca2f8c55a8b0b070e1f6c0cb8005113a04cc57a80af02ee0e0200fc007009a27dc02f82950022003c1cc800d013a039403683751162131445982f508120c744f1818b0eae288c46585af15762cbc446805317962ca41b081370c41001e026809d04d603945c48ef50602025401f801f09fe2e2c01180bb174632743418f270cda155c14680071b46009c0268b8b04d62e2404a801f09fe008c05d8ba30cda0c042ab81950d0a02d401b82930126003401a4037809a2e2c5c4830104d6025400f84ff004602ec2ab80b517461a0c33681950d0a027466b803507320cfc1b440278142011466b80910732063c10881a9004e0e04702813b074200dc4f1829500da34f404f8368806f01347b38f051d8a2114700840100f23acc01c8ded07fe24344b889b31dd2257c5c5855704d60254050819701f200da048c04d06022e242ab826b012a02840cb8515032a02740728353018e2ff427b809115da097c45980ec80db027407280fe808b01341808b890aae065413581d10ae2024c12f800d012100d6026855704d60d4c1148599067e0da2003c04d17120c042ab81950072001c1a983428047013401180290171008e026801f09fe2e2404a83c9019a16bc18080450056004c5ba8557004600fc036800d012601342ab826b031e04fc0048b8b013a03944648a370746091c1258ab9017a242401a851c80db01341e4809506ce13dc614809b01ea0ef2032cd090dfe0ee2024c0e5061e2ea42b78cfe808b0134011830117120274072812500520d6c0228093036601341808b8900460494014835b012601146158d710fb601242ab809d04d60394032813f017a01b2049c04d03a215c41e2406d809a0c042ab826b027e02b45c54065809a007c27f8b89012a0f240668301013a03944f18295143e05cc2b8881d105e209401380bd021207da022c04d06022e24011812506b600a46158d7107da0f8c3ed8049003e13fc04a83c9019a2dd42ab8f27171600fc1358515018e084400383811c0a04ec1d08045030203e2022c04d1ece3c1477a88451d8a380401c8ded07ee3acc6d1840107fe24344b889b31dd2257c1358b890a2a025406383011856155c1e48045009a0c045c481590a2a025404e80e50252294471884bb0a4e0b6c63880930a1601b410680da808b36d44d88037008a2e7c5c98d19029a01346da8da3007237b4700816d014e01920a6c50f1e12323413c40ff873e2dca07cc04d171609ac09f80ad95262a7417c887d138500de70080391bda0ffc4868ec51d6626c41948b331c56387c6e28dd90a1e02b47848d19191a09e2011c04d003e13fc1808037009a03e45c5801f09fe0c040118b88806f155c01b40f9809a2e241358095014203ac1804037809a2e241358039012a0284467830101ca06541e48b75019a0c744f9803709ee0d4c048809b0b5a25544ad820704be15bc199857119e103ae026855b1156124410d89f2804700241d18b74803f007c01140e9813a039413a80dd1791036e026826b172e325c14480e9004e03e2011c04d17162e2404a809d01ca0f2401181d1039622dc28c82d50726284c27b8399043e185c03a4023809a0c042ab8b8b171209ac01180db009a2e2c011829505320a241808b890792001401c8095013a09ac07285711a5209640a8851914a205645ab820705aa0d0c630814b102231c463a8d15071d036e0098257031e13dc048800907462dd407980eb183a21fc4f940918602155c5c48081832a00f2011c04d0602155c5c483c904d6097c130802b031e06340ca836705aa00da00fc01f115601342ad830104d6004c0118256807b013404a84f706ce2c1407a809a8047156c159804d0602063c5c4849117f9007e455804d039a072c0e8855b003e2e2c09d8f05108a00fc7598039171202541808ef5013a37b4135888701ca38ac5de8db5001613840488399031e1ae409f82b31e4e0a341e489f31d8a1aec0d089b3010203fc05e8ee91b4634cc19b83d3010e3924287803d1e12346464684f1004602d419f83690c2e2ea435640238046007c1808f6708e61344252814c81230c042ad8b8906a60acc0ca403f809a2e241ea8095060209ac048802b01b6265401f838904a9036e06d804c80270134009801703960f1207bc04d00560cfc0048b8b061602743ed83a908d602d41b4839b053a107445a8a2906a60f12048c04d06022e24185855701ee036c0268b8907aa0254180826b132a00fc0484193809a27dc50f410f8a960a6435c409d813a0b5c5c440458072221c71b8045014f043c715409d860201342ab809507922d3c0d1812517ea06a40ca83531716))) (q (q (ReplayFast.packedGroup 6 0x3c00380150e36322c00c4015800a002c00780070e360064015804d002610242ab8005001e00540e6835300520b3c3d6830d058e1f6c45a80b28033013418583cd0aae09ac1d9802915a606641a9805d19c50056026800500161274204871b007205e408d83cd000e027413580e500ba097c0bd8381011e037c1038327065a01ec5e482731549002e002804d0aae064c4f1802900560e12002c04d001e001c04e826b01ca155c0028187052a287c5de8d5d04ba005400b8029063600ac01180d9137a2e2c1ba87db030202ac5488a890016039404e8ba70596014c4468bcb0aae14740198c6b106e1e4456f82bf0e89002e1a280dd12a2100c4874005809a155c007800704d6006400d8b8b000a0a6c42f805d10b621b40098c29039a27cc01480230826155c014806f001602741a2400b8066009a002cb8b0036001c04e80e506ea001430b8ba9043e277c5974005800e0dd404e8005118e2dc459c870108963674497892d0ba50016003800f0036002c5c5801f000a00d41ba809d0e021c5429b842d089621f43bf87810efa22746ce88b112aa277c46286e106c60d5439c403586b20da2019c09d01ca2e9c44682cb0b9d009e2eb84030b99008e0268a1119f5007e04e80e5004e0e6c30b8ba9043e013456188a30aae14140e389a116de16a409c811500520d9a005c01b000e002c026846b119a1c642d1809d01ca2b0c0d98831036a3424027887c80172e2c026800710e20064007846b00123c9c4228ec5007237b46da800b0aae3acc7b38005106238ac27089b300460a6c4358c2915c234cc0ca808707a63bcc0b7815b042e137c68c813d003d008e1ba85c10e32059200fc4a503f1006e0268019000e155c13581d100ba08a45c583750036001c5c580b5012e0b0c002401b85ea17040b24019809a001c2ab826b00320744155829300ba08a45b8887d06ea007a00cc04d000e155c01c826b00361464692800505c200641cd81cd0112017411481ff06ea21f40a5824516e2007a00cc01b000e3494002800f00320d9c01482b301b1006e04e80e5174d006602681cb031a0b22002c04d000a0744135857104be21140098e2b0aae001c007822900ba0a4c155801b1b462e2c05b837516e221f4793801f01023d9c01c8ded1b6a002c7598449080226c464289711c6e261c7628dd9022e257c7798b9f02ba346400c8370803f155c1f48315026606aa00ccf671d6600e46f6888705a2085c09e84a503f10016003800f0036001438e818d003e008c2d18f2701ca368c2ab8375119a0064026837501ca027445b855704d63bcc4d58131032a00f40d68182803300641f48315026606ac0358a8500e500667b38845007237b46da800b1d66112420089b1190a25c45c581af034a00644c38ec51bb2045c4af85c1119a0dd44438b9f02ba346413c810b0a1e0b44715885f02c9008e072809d116e008c0148c2b0736039404e8074804701340c68b8b10e23c14793871d007237b46da800b1d6611246d18401136232144b88e0116663d9c2ab809d01ca03644b08375004601341ba809d04d60394467831b13e60d4c09a805d0ade21f410f851d1dc5008e5fe83b1076601bc779812f07a23ba44af80330002008c42f886b1c5634cc71b83d30a1e05bc0858d1904f100ce026871d013a09ac0728353185601741cd808915da0bdc225402386ea0274072887d089606ac5bc8701156a0da4494829c803f001c02680b71715001602680e5000e1b5c2ab809d04d604fc00280090e362a44671819100ea17ac20d400581ca001c36b8005002a007a002c04d0aae09ac09f80e5000e1b5c528809d116e0b9428c801b0072003c1a985f506fe098414c8023157600cc026800706a6039404e88b70a3200e4135839b011207fc1038b8b029606744088c75000a227427f81b10f8a01d2019c3670502050438185d101921fd42b7823d0a760eac1f1831f01322b542e94023809a155c1358353045217d409f80e50dae294404e88b70a32046c222887d00460134465826b04c20a64072828102821c0c21f827d08c225a428e815e80470d9c1cd8b8b06ea14741e3807480370134003800f0aae027401c826b01ca01dc0be8383093e052409f88b70dae1464528805501462eec27f801f06a6355c2fa870b045201fc095805705321c0c001804312d203243fa8333176a069c2b7812f06ba006a00fc04d14a2155c135813f013a005c014831b171638fc4de88cb0e362a4459687db010600b200cc0391bda36d4224888708020c246428e01166638dc10e8e2b09ba0d9468e400f809a001c00c84ff001e0064011802b003e03bc12a401f8aae0134011801909fe00cc003400f809a017c00f80050022003c00680930196278c0c585af17160dd455c8361013a1c5c07084d30e82207441b81450b9e232c5944033809a007c015818f04d6095c0e8813f1192284418e8009006616bc01a80371192247c1598338806f2ae448440359192039455c8b2915a6256c0ef80b08047013400c84ff003e0014089810d031e0044007800d000e02741358557063a024c09f8023009a00642ab818f04d603bc12a85c5027e00340088093000e02740728ad30116077c0424023806616bc06a86bb17160dd43ed80f309a609540e28ab918c2008c041851d1832176a00fc04d031e265407880ef003e) (ReplayFast.packedGroup 6 0x93c666826b12a6125c01880e30012327c35b814b028e2aec3718e2d02450046006804d0002217c1ba8d0501ca041c04285051616087c3f487db0ade04042e281690ef1003618080030002013400681c30026155c563818f09222ff2006c0010386003429780a50e362b4c41c400d95a601340008b8906020bc45c581c3170e170c135825f05362b1c38e8d05065e0b040eb4005860200145c4804d00060c542ab82b1001900165c5800300020134682811b123a0c5401c826b038609fc2ab829107c208a400682b10112081c0028df104920ebc02d84db01a22ae402580470f0606c407383bb082e0a2c42887e70296246c34088f0801b000c0268001001a0bac18a855707c20a4407e81c304d600e4204891d06ce30ac0aa84b9019e018a006c003009a00040e1855704d60034114831507c20a4408d84c308120bfc082868f08b22d2c08f805b044e0a1457482b710ca1e0c70e400d809a00044c183008017170c5c5833f05760582004cd6d0001001e0268157000100160cf800080070acc00188d515a60dca001c001009a00ac0018b8905e22e1c5c58a3b11aa002419c40038002013446a8b8b04de28dc1e4802b012a070c135830105e2097c5c385c3028600c40268001038609ac01c8051040e1a44204820b041e0d1c2294001860201340028b870aae21ac04e80e5171600040068011063a024c0018007003200145c3886b001600145c3809d0e5e0cbc54880aa800f2e241e48d41066a084a001c04d000a2e1c2ab886b01ca2e2c30c8001001a00440498ba9076e0c7400b804d000200340088255012600145c3886b01ca2e2c30c8ba9063a02740e48003000e01340e48001001a00440498b8b000a2e1c2ab886b01ca18645d4831d00162e241e48d410205001e2db80151712001c1e68ab90429001e0268b8b000a2e1c135855710d6024c17e84091712001c38180e50c322ea41da83b31a82058c1b58a050ede12fc1b788b50d7a0a9c25a80e3054a023c0b586910a56113a00bc01707922e2c0028b8710d60034008809301ca18645d48107171100660268005170e155c43580e517161864006801101262ea41db831d002e0f240838b88802f00145c38b8b0c320274072820d1a82178a00ac04d039200145c3855710d60f246a0810280170c740c78557101e00340088093000a2e1c5c5861910d6027407285a900161f6c195865b025a2e9a005c5a9001a0044049831d000a2e1c5c586190aae21ac04e80e50266002c5c5800514822e1a005c32b0cb604745d34007809a2e2c0028b8710d60394004802f02e900060268005170e2e2c30c826b10d6027401c80e5000e00ac23180091476004c01785b504261bfc0e887ef066605c40bf800106ce02241034007809a001c0028b8b0016004c2ab8e8d1712005402684c3062a00145c386190aae21ac072818708de0dfc21e841d00520bac1898697144610ac2284015970e21ac38d8a41171600145c380d10c320274072832b0a8e01f44ee84d303f62a4456588b90076030c53682cc8017001c0028b871716186404e80e51482087c2a3800b0dfe00145c38a4110d6170c32c8070801701340028b870aae21ac0728041050631a4563871d0895001e5c58005170e21ac04e80e50ae20dec52082bb042620c43258647057a23da002c04d000a027401c826b01ca001c5c4809500160acc28a80a90c06074413a88bb028e08dc09081e71715002e0038301013a03940058519174e15c40098044801701340038b89079200e404a8301000a0094010801d013a09ac07280a9039607344f98d7104c60fb4005804d000e0c045c48557032a0d4c0e583c9151a2e2c0cb81d1000a0e9c04e80e51156095414d80bd0d59002e13a80dd040a051c0ac80d7045e0aba003c015000a0e9c04e81190016001c2ad82b30602004c07580171a4a01a200bc04d000e005c180800b11960acc2ad8005004a027413580e50032001c00a83010232002c00980eb11960acc2ad871b15a600141d3809d0646122c650806880332b1c09f821b03a22e9c28c840900b200b41bc8029017e0b7c1b6836a802f001400a80070566156c1d3871b03320c02003c04d000a02744c68147002a1c6c1d3824d060215e452882e908ba001c5f581990a3200242358252800f2ae400a824d1196046400283a7000d002e00283a7013a15c406288ab0156096442f8a510a32051c22e8beb087e2aec46581b50016168c1b84015800a0e9c04e8015131a051c00b80ab04b2294428c845d17d610fc40d8abb1196001a00bc9e302cd001e5c581b50a0a168c0038774802b01340028021003a027413580e50ab622ac159831103022ef423781d1030a062463f8ba7002e005428c8d25011a051c56b845d029e298434984511c06030200bc017005207ba00ac04d00520c1c6fe400f837a06ec1748812800b0014180400b81ca2e2c1ba80070c2e26744d18ed8800f027407281bf171500160268007001e00140058019001200541e6826b02f213fc0888b8b05660e8a00cc71b00310056002800b001e001c00a871b003100560038d250aae001400a88fd11f623e4007809d01ca01dc00d87db01ee090c5c5851d016a019200dc04d00ee00ac009800f000a0c2c1e68557002a23f447d88f9013a09ac1de842f00520d041a982291a12147200ac0050016)) (q (ReplayFast.packedGroup 2 0x70c1358d05000e1c5c4558ad30012000c0268d050aae09a400680030e2e039410c4009801e03942b8885f023221f434d8637051e20b40424007800201344c183008007000c0068b8b170e002c00340038006000402683011712155c0ca81530469001e01c800d009a0c042048b871712001c28a80950792) (ReplayFast.packedGroup 1 0xb8b000e0134000800313060c02001c005001a0004001871718c22b4c40d88cb00ce0a3c0084007801a00e4001804d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000a0000080a00000000000000400a0084000000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000a0000080a00000000000000400a0084000000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000a0000080a00000000000000400a0084000000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 86, 91, 101, 103, 114, 173, 175, 183, 205, 207, 230, 235] 0x8400000a0000080a00000000000000400a0084000000820000004000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
