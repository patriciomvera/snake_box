import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7)) (.fork (leaf 0x1722644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12e8ac)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc357f23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4f88f)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11161b268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x146685508)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105e04406)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd1d9c336)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1408d0)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb255d2b8)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1388c0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeadce252)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x156ea6290)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xffdf825e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e604be)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63cc5d8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x116e2626c)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xe45c1380)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14d693524)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1338b6)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd95ab248)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x142854)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x125643274)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf25dd256)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14b866)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2744d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc6d8623e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13065927a)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da394568a5)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11462126a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe25bd24e)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x149e8c288)) (leaf 0x1f63cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2844f88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x102159) (leaf 0x10960b414)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xd5da4246)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13be704de)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb6565234)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12163b272)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee5d53a8)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14a864)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x102dfe260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xce595242)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x136e664ca)) (leaf 0x1f63bc758cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3ac678cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13783e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe75c738c)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1478de)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x142e7e4fa)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbf57723a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x128649276)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12d82a)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x14c8e8)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x5b036)) (.fork (leaf 0x1722844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xfbdf025c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc4d82302)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x10a16f) (leaf 0x13d84a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be35c4f897)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x10615f) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x148e8a288)) (leaf 0x1ea3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10760740c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x123896)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13ae6e4da)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb4561234)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11f637270)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xecdd2254)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x159eac292)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1308b0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x134e624c2)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de39c678c7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11862926c)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xe65c5250)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14fe9828c)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10d613266)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbd5732e4)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xf45e1258)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x161ebc576)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc8589310)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132e5e27c)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63ac5d8ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11562326a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe35bf37c)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14c69128a)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10a60d418)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x124898)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x13e675282)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12363f272)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5294)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 6 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744a88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x103e003fe)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122894)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x137e684ce)) (leaf 0x1f63ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1298a2)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1546a128e)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023f44087d)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xdd5b3364)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x20220430841) (leaf 0x145683504)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc157b2f4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d276)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xf85e925a)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x165ec4298)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x5602c)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xfb5ef25c)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc3d802fe)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12d653278)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e895)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x111e1c268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1448d8)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x106e06262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd2d9e33a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13a66d4d8)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb355f2bc)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11e635270)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12a824)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x14224446889) (leaf 0x157ea8290)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1005f93f0)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1346614c0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3946a8c5)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11762744c)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1288a0)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1468dc)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10ce12266)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12581a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x14167b284)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbc5712e0)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x125e44274)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x12c8a8)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f8ae)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13165b27a)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c5b8a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x114e2226a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1458da)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x109e0c416)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xd65a5348)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1418d2)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11b806)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12263d272)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12b826)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xea1541a815)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1035ff3fc)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcf597242)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1376674cc)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11a62d26e)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x15369f28e)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f891) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x144e82286)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc05792f0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12964b276)) (leaf 0x1ea3b4728c5))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf75e725a)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1656c3298)) (leaf 0x2023f47a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xfc5f13e0)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x11f88e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12f65727a)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14227c4e89b)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x10aa13) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14968b288)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x108e0a264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd4da2246)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0x104177) (leaf 0x13b66f4dc)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5563234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x139842)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xeddd4254)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15aeae292)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4d81b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1025fd260)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcd593242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13666527e)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c668cb)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x118e2a26c)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10de14266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d4f8)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d80a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13b846)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xf55e3258)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x1626bd578)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 3 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d893) (leaf 0x150870))) (.fork (.fork (leaf 0xe214426849) (leaf 0xff5f725e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13683c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10ae0e41a)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd85a9248)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x104a07) (leaf 0x13f677282)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xf15db256)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb6294)) (leaf 0x1fa3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105603262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd159b244)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb155b2b4)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11c63126e)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1488e0)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2b44e88d)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110e1a268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdedb624c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x145e84506)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11e88c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13c8c8)) (leaf 0x1ca31452865))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xf95eb25a)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x14d86a)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x87)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc357f2fc)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12ce52278)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2d44e895)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x144858)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106605262)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd259d338)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13a66d280)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11de34270)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1576a7290)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xffdf83ee)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13466127c)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da394668c5)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11762726c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x128820)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x14685c)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xda19426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10c611266)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd9dac248)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x1428d4)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbbd702de)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x125643484)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12c828)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1616bb296)) (leaf 0x1fe3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc758723e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x130e5a27a)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x114621440)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe2dbe24e)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x149e8c516)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x185703604))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x109e0c264)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xd5da4346)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x141852)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb6d66234)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x121e3c272)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xeedd63aa)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x15d6b3294)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x152874))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xced96242)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13766727e)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63ac6d8cb)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1378be)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x152e9e28e)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d239434865)) (.fork (leaf 0x1822844f891) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x143856)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbfd782ee)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x128e4a276)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12d8aa)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x164ec2298)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfbdf03de)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11f80e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13d8ca)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee35c5b897)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x10915f) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19224444809) (leaf 0x148e8a512)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1328b4)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xd45a1246)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13b66f280)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb4d62234)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xed5d3254)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x15a6ad292)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x101dfc260)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x121892)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13f84e)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x118629450)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe65c5388)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x15069928c)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e891) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x14267d284)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbdd742e6)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x126e4648a)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x105147) (leaf 0xf4de2258)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1626bd296)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 29 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 2 (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x120810)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f27c)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1722dc5a8b3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x115623444)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10ae0e264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd7da8248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x102a03) (leaf 0x13ee76282)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb8d6a236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf0dda256)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x15e6b5568)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x131832)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd0d9a244)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13866927e)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x10a163) (leaf 0x11be3026e)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x148860)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc4087f)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619430)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12681c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x145e84286)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11e80c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13c848)) (leaf 0x1ea39452865))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf8dea25a)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x165ec4586)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x5702e)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfb5ef3dc)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc4581300)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12de54278)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc4f897)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x10115f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148689288)) (leaf 0x1ea3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x107607262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x123816)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13ae6e280)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11a804)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11ee36270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12a8a4)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1498e2)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(bitC h 46 0 0 (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0xb615429843) (leaf 0x130830)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x134e6227c)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c678c7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x117e2826c)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe5dc4250)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14f69728c)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ce12422)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x141e7c284)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbcd722e2)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x126645274)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xf3de0258)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfe5f525e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc7d8830e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13e8cc)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3ac568ab)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x114e22442)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe35bf24e)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x19623445883) (leaf 0x14be9028a)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10a60d264)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x124818)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x13de74282)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb7d68236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x122e3e272)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12b8a6)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15deb4566)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x103e00260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x122814)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x137e6827e)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11ae2e26e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x129822)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e440879)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x145683286)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc0d7a2f2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x129e4c276)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xf7de825a)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1656c3584)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x79072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfcdf225c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc658523e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x12fe5827a)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec4f89b)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12781e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14968b514)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xde19c17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x10960b264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xd55a3246)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13be70280)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb5d64234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xee5d5254)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x15b6af292)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1025fd3f8)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcdd94242)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x136e6627e)) (leaf 0x1da3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac668cb)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x118e2a452)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe75c7250)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14785e)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10de14426)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x142e7e284)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11d88a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xf5de4258)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x14c868)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 29 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xff5f73ec)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e6027c)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1368bc)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe45c124e)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x133836)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f6774ec)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb9d6c236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x124e42274)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xf1ddc256)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x15eeb656a)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd1d9c244)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x140850)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb1d5c2b6)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x138840)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1566a5290)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e88d)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x146685286)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc2d7e23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12be50278)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12e82c)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1686c929a)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x368a71ccc6518e937d66fa8ad89c6f37d456b4e359bea2b52719cdf515a538c66fa8ad09bb337644f74e2f9bb227b2716cdd913d538ae6ec89e89c5337644f34dc99b922782713cdc913bd38966e489dc9c4737244ed4e219b9227626e3cdc71385387e6e389c09c3b371c4df4e1b9b8e26f270ccdc71375385e6f589b29c2b37544b04e139baa257a708cdd512b9383e6ea895a9c1b378449f4ddb9bb624ba705cddb125937766ee89209ba3377448f4de5922237946e889029c13379447f4e07900207a2702c80100d9380e3fe80609c031eb41f385149bff1f1c6fec5c30e2537ee136825e9bf311cc23a881a9bef2bb42e28aee9beb2b346d88ace9be704944034c9d8422327410c4df1900a138443e84de9bdf24dc49c8dcd87d2017c4064dc7936e36bc4dc4dc993aa275c6ebc80701ae12b44044dd3938a212c4e34dcf93e227cc6e5c0fd100d37664f18db713c937a64d289a3108a25ea6f6c0a9131d37ae6f5899f131e377c6f58de31baa267c6f6895112c225cc6f58dd51bc2267c6f689a1130e26244bd896f12be37a44a74ddf92ca210c4b34ded931e251c41c89489bd737ac6f68dd512c6378c4aa8ddf128a376c49a8dd91b96373c6e98dd71b92371c6398c711189371e6e388d29b9337244704dd79bae23aa6e9cdd311f1373e6e789089b97372c48c4dd99bb2249a6f6cdd51bc637846ed8ddd12ee25e44b3896112a2254c4a48941125e24846f68dd11b9a240448188fd11e234a44774ded9222114c4864deb9baa378c6f0898b131a25ec6f3897312c2254c6f4c93f126e20cc49c4de792f6259441e89669bcb37944768dab11dd37966e688f09bab255c6da89589bc737846ef89429bc337846f18dd51ba237344898915121a240448188fd11e2349c4774de39bba248a6f0cddb1261377e6ef8ddd1bb224926efcddb1265377648d8db31239376e4948dad125537666e58dd5122d372e6e78dcb120d373e6e98dcf11ed374e6eb8dd311d1375e6eb8dd918e231bc4614dd99b8e23426ebcdc911bd37566e58dd11209372e6e78dcb11e9373e6e98dcf11cd374e6e98dd518de31b44604dd59b8e233a6e9cdc911b937466e58dcd11e5372e6e78dcb11c9373e6e78dd118da31ac45f4dd19b8e23326e7cdc911b537366e588e31b9a373c6348c671175373e6e388c89b9b372446b4dcb9b9637346358c69117937366e388ca9b9723646e4c80111a9371e3fe88c69b8b002443d800a9b87002443c800a9b83002443b800a9b7f002443a800a9b7b0024436800a9b77002442f800a9b73001441580069b6f001441480069b6b001441380069b67001441280069b63000441180029b5f000441080029b5b000440f80029b57000440e80029b53200c3ff88169b4f20043fe88149b4b1ffc40188129b471ff440088109b43002c3fd80089b3f1fd40054d9d8fe6002a6cdc7d9001536663bf800a9b2f1df40054d958ef6002a6c9c6e700153646372800a9b1f175c0034d8d8baa001a6c5c5d3000d36262e880069b0f173c0034d858b9a001a6c1c5cb000d36062e480069aff171c0034d7d8b32000a6bdc597000535e62c9800a9aef13040034d75897e001a6b9c4bd000d35c625d80069adf12e40034d6d896e001a6b5c4b5000d35a625980069acf12c40034d65895e001a6b1c48b0005358624480029abf121c0014d5d890a000a6adc4830005356620680069aaf102c0034d558812001a6a9c407000d354620280069a9f100c0034d4d8802001a6a5c3ff000d35261e980029a8f0f440014d45879e001a6a1c3cd000d35061e580069a7f0f240034d3d878e001a69dc3c5000d34e61e180069a6f0f040034d35877e001a699c3bd000d34c61ce80029a5f0e6c0014d2d8732000a695c397000534a61ca80029a4f0e4c0014d25800e0e440024d23800e0e3c0024d21800e0e340024d1f800e0e2c0024d1d800e0e240024d1b800e0e1c0024d1980060e140004d1780060e0c0004d1580060e040004d1380060dfc0004d1180060df40004d0f80060dec0004d0d80120de40054d0b80120ddc0054d0980120dd40054d0780120dcc0054d0580120dc40054d0380120dbc0054d0186d6002267fc369001133f61b3800899f70d940044cf986c6002267bc361001133d61ac800899e70d5c0044cf186aa0022677c353001133b61a8800899d70c3c0044ce9861a0022673c30b0011339614b800899c70a540044ce18526002266fc29100113376147800899b707e40024cd983ee001266bc1f5000933560f9800499a707c40024cd183de0012667c1ed000933360ea80009997074c0004cc9839e0022663c1cd001133160718004998703840024cc181be001265fc0dd000932f606d8004997703640024cb98172000265bc0b7000132d604280049967020c0024cb181020012657c07f000932b603e8004995701ec0024ca980f20012653c0770009329603a8004994701440004ca1809e001264fc04d000932760258004993701240024c99808e001264bc045000932560218004992701040024c9180520002647c027000132360028025000d322e0028023000d32260028021000d321e002801f000d3216002801d000d320e002801b000d32060008017000531fe0008015000531f60008013000531ee0008011000531e6000800f000531de000800d0005) (q (ReplayFast.packedGroup 6 0x3e2461b4fbf9bb626626f7cdef12753e067c0894a9f7b04e44034fbb8ed21d1a7dcc0a11ef53ede609877318293dee6d6822b1ef53ed6539853314e93ece5c186931709334e1088cd304253ec65598dd515613ebe5408a8314e629d4534885d14c13eb659f862116813eae28e88089f531de44054fa7843220b410a4fa59ca20c8a7d1c7571ed53e8604f819e9f3f04b44034f9d84c6219412e4f9b8d1e1a2c40d4de58c6e18ec72bce57101d385e07981a5033537b640483fb1ce9379e26284cb1b4937560e085911011378e1fd845a9bc30c644074deb81e6065a709c24b0d26203270ac4cd099e36926e3cdab073d372606584a31009376640484a90a5a14826e9c6410c7a36927cbcf971ba637646e48e1f13a6371c70a8e131bd637846f18dd51366268c4da89651bce37b44b389a5086624e26f6c93f12a637b44b389a5089225226f6c961129e257c4ba89871bda266a709ce1312de385c6f489829c2b385c6f48e15130e26746f589b49ba7373c4fe4f979422283c7cb89ff1ba628027cbce1f139e389c7178ddd9b9e27ea70fce1f1bba376c4ce8f971c2a26226eec9b11bb6265c4c789af134a211c4d14ddb9f2e26144c18de71f3338444b54f979c22384c4b84e119c223e5c7cc8ddb1bba3e546f24f999bde24f27cbcf8112993e56405890b077624327c9cabf1b762b027c8cafb1b722bf27c7cb0904062c2a7c6cbaf0dc22ec27c5cf8b18121d9c6054f8b900a302417d8c0a9f1330d47a18c329c1b31546e18c569f0f31746e28c5e9c2b384c4ba8e151f02378c4a84e139c263e1c6f78e0c9f0f3e044a74f8582fa058c02d86bf10193e0e0b788089f03251c1fe89489eff268c4d2848108f636a27becb39169a2cac5994f7b80b2014a7bcc3a508793dde6d48db51b4d3dd640787a909f61e727b9cf430f060c827b6cdb103fa3db27b8c62d10353dbe405860f0c320edc7b38da90c4a206a7b3c6231ecd3db60ee81d69ed71d1c45887429ed30f8428a4f0184ee09b478084409ecf18a46d44f658eae1d127b1c2751eb13d8620983a5073d3d7e6eb83fd0a3605ba7aec411082636927adc5dd0eaa1d127acc5ed0be6097a7abc703114a1c127aac66b10193d4e112821f1b4d3d4617d8c9c9e9f05dc4044f4d996a32c40b04f4b863a203a7a4c80f0f8e1e5a7a3c80501e60bc40894f4589ba20127a1c7ab066e203a790c45f1e423d062358da89e5b05e40bd817f1b4e086c79688189e7f1e9c3cf4f3d8ae606d44024f3b999e369a79cc2eb05de206279bc5c30d0d3cd613a827708853cce41a81649e6320140618131022d3cbe0bd80c302cd3cb6175821d04313cae2f585f11b493ca616c82db1b4d3c9e04680911b453c9615b82b51b453c8e4068671114a19ca790c45f1a96116a78fc66d10193a263438e890cf93c760bd8174997f05bc0b98cbf1e3705f46d34f1988fa11fc40d4f178e4a1c8438f87231b5211dc23c881a9e2b2fbc3938bf09e27202418a816e9e230f7421e4f0f89de13ac40d4f0d89da13cc40d4e7f8cae39fa785c4170d713c26351869d1b513c1e19d823a9e0b21340954f039d321e5a780c3e310193bfe5168a3e9dfb29cc0c08a749ddf12ac7774efb9102119277cc68711121a0277bc67510193a0e1508e829deb0f5c7404ef388da13942ca4ef1900e3a5c4278e649ddf1f24776c71511521c62775c4c31dd3125c2464ee789563a62772cc1d1b7e307a744cd4f1d113b8e0de81949d77170c3e38eba9d2b15c474a4ee18daa39a276fc79b11421e7a76ec26110d2097276dcb5d16dd36f65dd8dbd17793b4661f8ed09db30aac18c4ed790d60c7a76ac52710113b4e150831a9d7f3afc75687169d5f3abc6244ed19d5e311a767c7210e3e206a766c417087d3b2e3e187bd10353b262dd8e8a9d8f1f2425487129d8b1f943e1858d0ff13b0e40284dd1ada136a75fcebf10093ab675688049d671f1c7594ec188220f5275fcd751ae2136275ec49d1b513aee74c867c9d730cd418e4eb7866a0c7275ac80f068a3a0a759c5c30cf93ac634f881a9d5f310c6e08c449d5b35946b384d89d57144c2888da49d33194474c4ea98fc61fe2753c45b111a1172752c50f0a1a3692751c571082a10f2750c4c90e8d3a7e20e843c9d3b00640384e9b8da61a1274cc64f1b493a5e09788069d2b16040cb4e939b4a16fc3894e91887a223421d4e8f9aae36a273dce7b10113a363df87c510353a0e741880e9d171a1445c867e9d13363c6d44e8790161844456860e9d0b16b43d386fe9c9f393c4064e8386660c7a740c6570a1e10741ea4e7f8caa369273ec50b101d39ee2858e749cf320142b884c9100a0eb43ae84da9cef201c06a83011be5360633e8d810d0539d640487cb0a3939ce3d687989ce313942758e4c9cdf069c0cc4e6d9b5e1254262848c9cd7170433e4e698d0a22ac3414e678f8e18dc33e4e658252201a731c6131152185a730c61f0c3a36a272fc80b0be61dc43074e5d845a08a433e8e5b8f8e203a72cc2ab1caf0d1418c4e55868e1f5c4044e4d8d1a3932729c27504be394611982351b45393e6c386711c9b1a446d44e4b815e02c46d34e4990b61452723c5ab0e461c02722c6350c723692721c80902ee21440b94e418c2a202a6c3c80d0cda361c3384e3f8456089c6d14e3d83fe37ea71dc231045e) (ReplayFast.packedGroup 6 0x2cba7c8cb1b16693e4e7c98f90a16329e45464ef394f22a4a830d05f14c941a65278a649c63293c5354e199c3228fa6e7cdcf143d38b65028a1e9c67373c50c506f940a2862836d06d20de2d12836cf8f20da2cc27c7cf8f1c6638b47188ae29f1f3e3c58e4e33a0ce38cc8348aa4a0cf41948338a8ea0cb418c8328a7aa0c7417c8318a66a0bf417c8308a50a0bf386482f8a409c33388470c8a2e9c43373c7108a1a9b9f38a46e78a069b7715e46dd8ef2a15f1b841424f77844a189c318821f1eed3b0632883db1b5a14141fb8ec09deb36b41f58ef49dd736bc2888eeaa15b0a3414550ab869e07aa83ac34f00e53e261ae834c9c1b0d6c1284f8b86b60632708c35b00c5387e70f8e109f03387c4c98f811f1626aa714ce1f1c5238344ca5071a0e23e22772cee520e942a68389074a14f2fb45fd50a597d62fea851cbed17f142865f58bf8a13f2f3c5ef509d979e2f7284dcb9f1ba142665c08b92a12f2dfc5c9509597022e42849cb7f172142465ae8b70a11f2d7c5b7508d96762d3a845cb3d169d422659e8b50a10f386c5934df79bee2c9a6faca991be9421654d8df4a0d72a6c835508394e22a12840ca71150d41fe5238a5aa0fb292452e4f979f2e28e283dcf97146d38464c98e289c3f387c708896c9c3f25a44c04e39989a38e270ecc4b1c71389e6268c509c5f312c6285079a0f2288a6eed07914413e5e83c8f97144938ae7158a08a0f341e46ee8e2f1c4e387470f89d0a0f338ac50650779c56282a71ccc4f1c713abe6208eae9f1330c47c45075985e3e227e0cc2d1f8141ce6158fc09dcb301c7725071980a3b927cacc031f293e366008f949c132ffc7044dd1975a3742705cbab1c1536f65d48dbd1f1a2ed26decdbd178141be596906d9f1e2c6270dcae91c3537de5758e1a9c472b9c7114e2595ca38927c8cae11c593e3e7188f8f1f222b7c6fb8af09f233e4457f4f8f9f1e2c326facaad1be941ae5578df49c6f2aac71b4fb1955238da71acaa71c693e4e5518e329c6341a47188f9315423ec455a4f939f262b0a834ca8b20cf29dc832ca6320c72934830ca3d20bf28ac70cca171c43373c5014e2993523e026e7cf8b1b9e38a471089c9134e38626e7cdcf13e93e2e4c88e0d92d225f2707c8fd1c1d3e1e47d8e0e9c7338e47c38e0d18b53e1e7c38c629c7338e47c58e0d18b13e2e7c38c609dcb3b9460d8f8b18213b967728c249f2b3e5460c8f8b181d3e567728c229c13382460b8f8b181938267728c209ba337447c68bb89ba336f45e24e0b9c163e345db4e0b9b7a2f0a6f7cdef1f1a2eca6f7cdbd177d386e70d8def1bee2be26f7cf91160d386e7c78b149c47388c70d8df715ed386e7c88b049c473e3c5894e259c4a388c6fb8af49c473e445814e259f1e2c42716ce2d1c4a37dc5794e259f222c02716cf8f161d37d66fa8e2d1f622af2716cf93159538de71b8e2d1f622aea716cf93159138d671a8e2d1f622ae2716cf93158d38ce7198e2d1f622ada716cf93158938ae7158e2d1c3a27347124e2b9b9e27e27c0cf811c56388c70d89ca9f03373c4fb4e0f9c1e3e046f78e0b1ba238247ca505d8932140c7f74f2d82fa3cb27b8c52b101614bc298852d1ede16e46d483b70c263d9c7b84f3b9b62086464e8f3b03ad3d866f38f2b1b4a0ee47b0505b868e3cda65fccbf101141666d6806900a5415e6d780f7019e02ea82ac1a501920592829cdb10bd216fc2cd50519b5a0f641ea4dc39b861f743fb504f9b5a015c029504d9b5e0a7c05f80ba9e5f09d47804f3382f6030c7998f2e9e2f36ac7b04ee99b5e3ba279fcf3f101d3c7640480cd1e393c6638f87211e323c5a825cdb103ba0a740eb50499b5e03d406880ba9d5337147544f1188363c42823cdad1d813a066d68e809d8b3714762504590120b34168816e9cb339644075043887e22142225041832e215c0cc503f84e6370c177835ea07b20140898849022940ee18f880ea07336d40435037863e203a81ac319101d40ce2928808a0631484404502f8a462022816c51f101140ae2718804a05308ec40650279b62166a6dfcdbf0f0137066e087daa04b36e42ec50238c1e202a810cdc306bd407e6da840ea03b19bc406501b87fa20040354e0587fa381280ccdb103ad405e338880c9cc7398c40550158c32202a809c61710154046308880aa01f184c405500d9b5e02ea805c23d1019402611f880ca00f090c406500584822032801cdad00a540066d5802a9fff04ac4034ffd9b7207ea7fdcdb701c93fe609388069fef04644024ff5822620127f9c10f10093fc608b88049fdf36bc2464fed82e220227f5c17310113fa66dd81d09fcf05d44044fe589be20127f1c4d910093f8627088049fbf136c4024fdd9b861fda7edc79b101d3f663ce880e9faf37143fc4fd58f2e203a7ccc79f101d3f4e3cc880e9bbf0c6c4074ddb9b5a0f527dfcdc506d9387670e8fbf135a268c23889a49f7f3efc6ed898f1bbe376c4c78fbf1fa63e644c089691c1e3e046f78e0b1ba23e5470488fb105e23f26efc97b12fe377c7cc4fd392ca022c4b34fd1837e067a7e7cb831e122e127e6c11110093f2e04e80991b453f262b683e70881399e2e18e669f8f201c06681311d2d380e6e68e029f8b0a946d14fc38e8e22bc3a04f959f2a243a6edcddb132d3e267c48c389f83))) (q (q (ReplayFast.packedGroup 6 0x2a3270cce0f23e63862710ce0f23e63882714ce0f23e638a270fce0f23e6387a82fce0f23e6417c535507fa0f641fa83ed07b20f942a67db90a89dcb3edc7724f959f6e3e527c6cfb71f19427e5e3909ea13b2f1c84e4e0ba3e2382a6e8d1f117423742920cbc7179548fe5e38bcca47b106c20f8da4a477034c8064c9b9f9a326c7f8523981ea03e46d1523781aa3f9a91ac1010206368a919cefd150148c63a68753103548be2a485451b5148b66d490eb0b721c5a8c4c5bf231148ae32186451b4948a63d38fdaa057201481588911e8947be7fc88591d2d37de59f8f77168141ae539818914e938de8ba91f1178e3edc4048a611dfa41a453e8ef3152e38dc8358e231bee2c8c8468b371db62d2c8498b5b21362dac84e8b7b21422e348548b9b1d5e382c8f78bcd1da22f648398be717ea3e32913c7ed208148960fe82011b45488e407850b0f963f52910c3f30d01487e0d39040a43b269423889a2a437259420c8966a43343ac7765217a1d61c1290acda50b4a1c22909c0fb242306f40cd520f8d22352c341520d900a0e94905c57b1fbd48268f98e0f142a3862903c7eb1f31481636986b8a4070ecc1d18dc6a403201c0de91ff81aa3e7a8c8c33b232147f601c82f5023547ee51391a109da20128fcceaf20e63b448f751f7a05a226c7d54de98b1214246f451f59c2a1d027cbc095034e41028f6c5dd0e8937763aa8748a0f7383c83d8ddd14263e1c8f68f969bbb37747cb4f87a34227fa707c9c51b92271a8f9d1f31c1e0ebc7c351f3900a3e1c01d8e0ea3e32e948de8ba2a3df314c71c51ed9c5641e28f5c42507ea376a6c5c09522cd35fe6bf8d8b0d0947a607d80fd0e85437609890dca3cf1cac38d51e58f921e828f1c27104cd478621284291b49477e6c58d7f0cfd47766d284ab1cd945368a68808a3b71fac3d04d299a52349c22d51d988c234d422d51d79b9a0f9c80251d588d60eac89f8883087d474e236846f1035474623483ef08c93bde4428ef6a39f36a41db8f20a39b11a41f78460a39700b401e9000a3930c04174504787ea411a8e3c57b075a3a428e2c5c30e39470e07d91c1838606526e1c7591b8546fe0748804a37b09f4365880ca3770edc8da51b9806240028dbcd431a7e10ea8dac3fb1d4d46ce40487c9223546c61fd85289a9f0d141915173837a45ca754c7c51d5145c633e91710d0e353c6d451af8f9646b61fd867ca3571674813519180ba46428d4ca27028628a28d3ca730a7629d27c0ca1520dd37a61fa8faa9c3f387c6f48f80a34b2c7c59951a3944e13a45144e01893615ec70051a1944e04e45145161a2c2202a8cfce4d1df239a42dd83f11b5146761fb8da4a3371a441f88682a3332f545f151978b7636a28cace2f1c39464e5258a52a32303240af518f86660c8a8c6ca730a7a29d28c5d02f1ad23eaa754c7751d5146262d09026a01f202c80788a71c81461e3438d4f0cf946162478feea3071f2c1fd8ded1ad240ba8bdc52b22f5446e404852d223546067f78da4a2ff07141828fbea2fb36a472685b70d1145ee298881aa2f32dec5c6517780aa400a8bacadb224a2b728b9c0fb032945c640585b70d0e362c80a516fa2d23934341516d837e06528b5c80b1cc236a42db9014a2d3222c1f99148a2cf09c412f4d3d9fbe34f47f051659bce1d0a8b1cbd917ce2fd28b0c5c30ee24052709ce131b4d457e8548f8d1d5e41cc7178ed11c3945762de85a3204d456e2978da8a2b314bc80f5157838a20628aaca5314d1454e1ef8ddaa2a30fec3418d811d1e11828a7c5b71b51453629783f3205d452e6d88da4a29339346d485b70d0d451e1ed8ddaa28b1bfc6b88706a287065442a8198a2831194444845ea27f0eac2358442a27b1d5487b513b88d20fc42305139901e44de19a8ddea26b20342d687bb1e3d44ce1fb8ddaa2631b1c1d6912f87ce15ec21e512d9a8634fc21f512b8c5e18ac40d512988d20f8422050f7a1d643da780c27508d23c02893c08f0126368a892c5af03ca20327d4cfa92045448e3b5874d0e9144862d39052a23f0bc401c8210a23b3fb44268feaa23712a481951198eea3f5a88bc76b0e9e1d227fac80519a643447fa51158f4e3d0c7a55113874e371a888cf1921d60ea4821510f90363b3c3af8702a21b167c2d89026a21706f40cf5109898e130c6d25107853e0a746d15105a202368a881c0bd01a24032880c0bd01ce403287fc21310c6085a87ec4c31dd143ee1f18469088143e66d48e610b72405287bc7070e0a16a487ac49f1b5136263828d890dfd43ce2d19026a1e313242b350ef9daa225481750cd812a4332876d0571b4543ae39187251b5139964028135006e40f2782c8071e0a3992874c3351e863f4a873c4c90eae1d2a863c1ff0126431a872c5a520a53f161518fc4a1c71f2440450e18376072440c50df83b6406286ec0c51fe1436e406833500b240a275cceb9101d43662c48808a1af077c80c50d5819e4032869c2b30562368a7f9cff310a63f32868c131026a369a867c1e305ea0842866c1bd035603a40cf4fa389923e8a865c805036202f47e650c9901e1e9c7e950c7805e03fc80050c58846376a861c205040e368a860c5bd204d42fe5e98be49bdf2f245d38deea17b2e1c5cb50bb96ca2de285ccb6516e942de5a18b56a16b3e3c59750b39636) (ReplayFast.packedGroup 6 0x43ea9c6ca9f264e2a7283cd079142a28729c5c7711015459e1149166a7131c9440690eb07c6393a7e8c1a5013e03cc7e853879e861e9c8044cc982be33240b053859baa067a9c1c5bd077236929c0c3fb23b14dfe0f390189db313d42808809101e0d141148ed8a6fb20142b59248a6f707741085379901e38ec89b53778e02228c3824e839d06203a9bac80701da37ca9b9c423084e36929b8c137026620629b7ceab0f414db61ee8ddaa6d719f445a867ea6d31b843698264a6cf1acc101825ea073369c78d805b195a4b4496b9038a6cb1d2444b8740a6c703ec0cf536184da078c64e535f8f9e3f5a9aec589082a1182878c7ed0b121054878535b8fda38542c49359882a159a9abc64f1cd54d567d98b88a6a7069c7938196a68f20141d493469d631a5c7585351893a3f829a7c6d50dc209829a6c05d02bd4d2e2d58ef6a69339346d485bb0d0d4d1e69b902a9e2f344c78b534584e620629a1c1a7012a065a9a0c26d04c94cfe91592bca67b0f8c2348442a6770ab415792faa36b1b748da53399f9a4cde65b92faa387027c8e14f179bce3c5a99aca73030e29d2802c80d200a20d480353338bea17dc7525331832e20fc0cd51658eae4592840c7b11b81420e841908114e629d45368a6110ba297a997cf2520694cb62fb87429aa310fc6a8843c9c37069c0cf509f9e861e9c94a4e25901e3f4c44f8f98a47f03048244d439a8634e423151f1a3e248fa6e8cdd1247d42766e8909c9c6b38d47125079a0f228d291fd23f213d45d691f8bda9c47388c8ba8e1b16514cae7118b24a653388c5914e0b973a382a97dc0a125f54c9e0da858110093cf68848f3d0acd48563d39214a1f343e440552f39a3a4bca95fc5b5257d4c960d3809501f6442a86ed0dd1009481e903880ea313176c8c45229a452203a8c1d183101145762f1915ca64710542c2846d08bd4c8617682f505ee20142648f6aa63f13fc1ef90c4a207039c88151dd9a324772928c64b24a140763138f530c6240728f7d1ef100d37a66f488089d531b6c75450e58c7a439298ecf430f0a3d2a98dcdcb0aba06528fdd1fb145138b683b8e2c9d030f741fc8e80a51f13e494751f7a3ee202298cc5f70bea369298bc7c71f314c566748818a62744447ab5311901e3c946ef530f8146097a986cf2520314c2e3d3880ea613203c31b87c724514c1e5cd8e0aa60b3cac40553038146434a980c2f920414bfe0d481a110314bf66998442a5f7028c6d152f9875a0ebc10852f78c6e203a97ac095014d4bce875849f0e014bc640283a524914bbe24c8feea5db20240de80cf1e9d4bae31a85c125794ba63b88dfea5cf1ee47ee52e5a3ba3692971c2a70552368a970c3a11b8d4a3e1ef928ea5bf028480151dd9a2a344427b91dca5bb025c04d8da2a5b747c484e52d99c42386477f91a114254b169628fb310194b5e6528ca902c54b262fb85f525914b563b890e69b7b2e24920d241173236f2969ca27028a28a288ed11d10114b466588cb502c532b66568cb302c54b3e220887d08854b3626485712592159a965c5890acd4b2628485071b494b1e6ba8da8a5370ff41fd929aa58b2e0c1268b84a5871ed47ee52c1967e088c5a052bf8b3e409a95ec5a5204d37be5a08221167d42f685e8deea57717d470a4f4d99ae3d346d352b9899a1d0295bc6d7256b1afc35c52b39016170c72f52b1900a3fdc4188ff0a55f09b440652ad89f20fe48a34dfd8ee237f2955c41d07b613e494752a989421d5c37f52a7900a0eb42c08fdea54b335c6d352a382be32bc0b252a19012297c7da929f94d229f2905c805075a482a94ec0a12185458e91f91629e3705ec78d529ba07205f4404529984520cd41915297812a487a94ac80f068a40ea949c80923b2462c8a852918c8e192c6d2528f8c960fe46ed528d8f52485a7d7ca831f5e297c534528b8f8e3cfa8d3d1a7231a36a2944c0bd023548be539922f14e94a1e10a886104254a165cd8be71c164a0e91f8bd8a50315bc3b08fdca4ff07846d3527d90c2402293dc3e31b5149e6369867ca4ef142c3e587a0a4eb033c7c152738b123eaa938c571017a2012932d2651b4d49be2b683e70879499e40282f124cd49b628087ad0f4149ae38088910e0d49a628587c90f41499e01c8fcca4cb36cc6d4526399aa335c7d352618b82409a92fc7a90f413fb64048fe7106e3fb292ec0bd0362057a879c5e121e53cde3698f36a4b71f1c3d05259a012401c02c81db1b45495e3e38e990f414956595880b168e2d247d68b172165494e1a287c71fb149462129132a49f1f247ea4f4188d23d02926c45f110e118a660c15f1982058a925c1e10431492640284a10eae3f7a769c80f06623b4a923c3bb10153e3e20c8440a1370ccc6a7515f841e219c10b4e2b866a40a280ecdb71b513bde4068ef72039383e7078a15100e201450091a11c5628745184fb79f6e457a838cfb720e147c68f8909a9bdf2f1c8f88dee9c133edc7044dbda3e236f283bce0f20ed3e4e8ba8f92a3e7383c8ba91f31f1e2cd2712d1751c49419670791f320ca2a4a711d1751c45421e8ba9086a48b383c7154dcfa3e6383c6e750799c1e41e285ad1f31c1e45d485a50619c1e47cc83050639c1e47cc831506da3e6383c8ba906d16ad38ce8f98e0f1c65419e70791f320cd490e8f98e0f20ca)) (q (ReplayFast.packedGroup 6 0x38da904ca3b243648227dbd45d1f6d42dea2d90b6a71b28ec90d938d23e5419690d8a3b20c94246a2d90909db7516c76d4dcfa436373a85ad21b147642d2830d21b14764182831d21b1476418a719d21b1c65419e90d8a3b20cd490e90d8a3b2485386690d8a3b1c31388690d8e209c3f486c70f4eff94763bfa82fca3b2436417a83fca3b20fd41ee51d907b148e2972757d45d1d5d3b46a2e8ed099b3516c5ac54a794762912679ca3b14854c16a2d8b5aa947528c17e8806a947528c982948b0a261444a0e8cf2a60b522c3f69304a947528ca53948b0a16202406487ed264e1444289854d19b20ccca5054a3a9161fb4982c7a70f8e1e8266cc2e105ba0b8c9c582c102ca057c66c8dcd047246f498294a299e71fb49c587550e9638548c4880a99b3086464e8cd91e353326a1e84d71f9945760d781331fe1529ea45938b294a529c8ae880aa94f529c6e6948b294a142c40487ed01920b8416e82e32716202ca508333292e1e3c0b08cc910e633cc0be948705fe3ca49a28c9ca94f522ca5294a71016522c9c5915ca94f522c3f694a105c60b74a4c911f29161fb406482e105ca4e2ca4b87a719b2202c90294a7237a32741088031293e496aa53c7a70fda0b74171938b087a50f4108826d1e3e169437c949d24b552963f693b4a2bb1d548ae949ca9471e9c3a586f91e3d52863e38f3ea93f0ccc28588091e3605940d781b3293e394482694a12019527e191826506860cf4a4f54a19bae37faa4fcce1103152763f685110a263caca41ce150e95526ea4d94830431526e36383b10879526610c91bd223e50ec10a52058bda4812a4bc0c906660b02a4ac3e70ada51fc69d843ca8ff15b47e4947f2085524e2c48f4129233bec230548f89561c4a8dbd1b72021523640586dd0772408a75ac1331fd1522ea458eb51015522e404880f05c20b749c580c906660b04439880b29120b841619036a9131f4ca43c5c30e3551e63ea936a9d6b203c17082dd27163ad474180c906661f5416085c328f1521612f884104c9520e8de943aa9030ee436e8fa8a2b714b48ad547fa87a51f68de8210a8f702fc80654798e4e1c6aa3bc03127b5481635f87f108424812a3ac7f10842159aa39c4150dba44ec8e74d699ad235dc38b511f84ea447a836ca3b28b6486c595906ca3f3517477291f8a8e33bf452f546f900a030c9588cc302c9357e6af86fea8db3724380546b94fe292c8345469820a3e7aa33c75709921d0aa32c7a700ba2032a31ca3b243638cc77f8f871c3151867798e34a8bf14449ca4cc5a7261d0a66dccdb198a369a9e5c0c92795517661d87d51879516e5a9945b16a618ec5aa545b901a08b45aa507d9476291483e4faf94de3ebaa2cc80f0fda3f62a2bc44110fe1112a2ac533030a2022a29c189030e369aa28c0ef100d513e05f90d4a46720245308a6d2465513640783310452377aa25c80f04523b4aa0bc80f282e40d2a24d28317cd511e2f485ef1b495116a1e8210a8871c8c383544199363ccca1b543fa1623e4aa1ec3af00762012a1dc03b087950e60f18218a86f3c6c6d3805b02cd50d6391926aa86729cc0c18a74a863292c77e8a53253d50be0df809f228550b66c69010a8571a0445b867ea85336949489026a01f4c1480754278182415aa12cf1b1e9d38a690d8e28a77b295453493bca847450c4025421a6522cdaa0fc55f151150762f185e71b49506e6e6815ea8331d54383541790de3d2aa0ac4fd09fe3692714d21d1c51504e37083fb1d15504607d910aa81f1d1c4598744a81b3a9475593dd1011502e8699048a81313347f754078e2e22ac38c54059b92032437f540381ee03fc7285401893a3d5a9ffc1a51bd54ff62218441259e00ec9938fcca68b09ac9a253fb967e3d4c5a053f99c6a29f454853f7967e40745a053f59986369a9f9ccb91f054fc67c89254a7df491c8114cb1a05232c4803504d81a6413271ad38d1c693e4e9c68f929f634e347d85085a71a42126fad38d1be942d69c690b4a0db4e3483653ed8f46474a95bc417256d4fae20b86c10d714fa624f8f40a7cf09ec40653e58ee21d229f1cfc505da0ba265eccbd19763fc29f0c6b7014a097a853cbe122ea2f9c8538fb71e2a2fd29efc22904da3d629eec1bd03294f6e04e803f20014f6672a8dfca7af0c9c1969370a0430cb481053d5834a442a9e9c6c7075a10f29e8c3fb0dba399a8b1c80f0f5a18dc7ed508f963e2ce47be908916b6423c5b5909316f64b6c5c690a1260e458c7db4e73901e18fc73953cf901e1fbc3248fd4a79b10542b68566a3272a047d78fb523254f2e19d815ea7933d0c3d4815ea78f1f4c1fc936aa78b0bcc1768f56a787484c41d9172a783289c2788a28a77f2cfc3188b40a77b3bf453e52c79a7a4b1c7f053bb886e10d481553b9865e40829dbc63120214ed63d3925aa293466c8a4527ba4f620329d9c3a51b494ec66dc8da8a75f39349a483f31cd14eb60bd8164a7571fbc755925a9c9f4c9c6ea819aa4f749ec727534b901a1a349a553a98fde49a29d3c17f02f220629d2cc8118f639429d1c0fd1dc54e866eb8fe6a73f0694402505187da41429cec5030a0a36929cdc4ab1fdd4e666f38e15100a201c0d29040a72f4e2c16e8746a72b203c3298fd4a7270bec9c8c75710094e3e40381bd01f639da99ed33d10fa) (ReplayFast.packedGroup 6 0x52e672a8f43206d52de902880aa80b2254a574f35a95e52b2970cd3b0881406628581a5032d4746140826b04c1438616e82e105c60b948e4880b0b860c0c4048ddf101e37841948e5527b24dac6eb83fd21c13fa68de86bf04bd357e4058d5f1fd150061fc936c9fd333b440382e527aa2022864c1c31f41438617e90e1274e3d3a934ce4d07c63c8a651d1bd0d7e0982860c5a5218152d67ca91f89abf201c6af94b51946028c4058ced10120b840d292130ca61e9c3f6926921923fa44044ca3a96a203c1198ca305c20b9405192fb017a3cb46eb9401100d48a690991e59016527e6768808a18b0f741fb90c4a96b201ca5a81a5293e357c90988090f92479439d873d2452479439e873b296a027c9c582dd05c20b8c17291c91016527c0d2921310121f2475a94af1e8210643c98e17204e375409194ad2202220497d91d108ca406477683f525c148a691486450c864e2c16e82e105c60b948e4880b034a484c40494af1d6a027c20c8e171baa048ca56910111024bec8e890191dda4b862e292e1291d4796a5a809f27160b7417082e305ca4724405949f034a484c40487c91d6a52bc7a080a30f4e357c20c91e50c7e19143218e171baa048c09094ad22021b8444092fb04ca474480c8eed0b8a1c4ca4784ab0be20e847b08f351b8e3fc432d872f280952d6a4f8d5f0fda4ed2a59c7550bba1d2a9dac6372769527ea4f8806a9631b7c7eb52058c664812a57cd1f1a463bb2a56d1cd239d52ae68f91cea32b2cac5908f7d16664c1492a8b6b2329527e40582fd05c237841668cf7101e0b74171938b19da39542e18dfd0dba202438d8dd726d6377c19e87230e4a0ff41f8832f1b520edc7438fa90bda06f4a1d81791e9d3ad668e8d211dd9411e1ee90469abf357c40352179a3a348424f9216a95316aca214d5f9abe52a475a50278b4a16fc81354a9901652a49c585c325d65234a4f54a98be217aca4fcea5101206949094d49a69649ea6afceb50a22144c4058f2b2716170c975948d1d554cfe28885131e563aac2df933e9b07360c7204eb585c2203c75a8f43206e377c6af8e551a92201a794d3270ae251ba6a4c23305c2202c6fe8dd722024bea6afc301100d3ad6170880f1d6a08dc6af8d49206952866918d211e82119444091cc9a93202c6a48e550b8637f46b18e451e5652026afc301100d5266539945314e93ad675a8806a3e722242324f89a632351e36a86b89d6b0b8475a9137110a351c40784191f120b7417182e52716472440591f32932385c0de8ced101147ce40582dd05c20b8c11a823304a647cc6d58c8f04221d542d691891abe36928f9ce51017a44046eb94009fd308cc11a8e51017a43b2a4cc80f206a499c72a8dfd1ac63cac9758da51aaf0ed470a92e11b493bb6875871b1dda16e42548da8a32b2dec66c8b8d16ce465275ac807034a202c75a880b0606355c36382dd05c646f410c8ce9034a203c9dc82110d7e028c04a841905c206442a79499294602f408284711ca2377c194814d1fd250ea75ad21319da2022796c0bd2019355e17091371b0e3c7c80b85ad100e3e240d2809505c20b7417182e51aae202c2a7921319da2022a00c2e105ba0b8c17291c921da202c404915d8fa637f26abc419294610f46ab943d1a7645746d490eb09ae5002847c4a91dd9499e2e18e5525b34e2438d515d842240f4139813319cb203c10882531bbe40d41948cf719c944de4078229226d5266171911f08323e2416e82e529320b7417285711f9a457464792d919da2022a4cd499294611ac234847121d6499c8de8211191e423c17182dd193a203c9dc830325b23cb40dd8eb4a11f33b44045267a4ce10f426b908ea5b30c0c17e880f05c20b7417190571ca2377c194832f240a50ea847c4d51ead44d66da8da8a56f17b495b54a3a08650f4a3ed45728fa11029e8cdb125f53e267c493d12946385c0de8806a7a320249e8880aa92f4b3c22183b11f9942d685a90b6a8bb34d421d548fa91e3692720c80b1c82220480a4f89a9464ffc4078f89046608d411b82e1289a517436394a305ba025497d80bf292e0f9c89a54979c2e0694a4b4f89901e0b841998ddea2270ee488951fd8c4e36a2676c5c319d945a640585ed0c661b4c3e99023202a19f469c9169095237f298ac52f0a5a45ec3128da899db1b7467fc3fb0fa64daaa2ed4a327fe528c172945d0346066c0dc8806a8bb0694a51945d0146203c17082dd05c60b940cd8cff19da02fc7288ddf262a0c94195943a99db528c172819b19fe517405180a105c25134171911f0832203c16e8ced292e47f49a282191f120caca528e51201a048c4034f8985ba0b8440782e50582377c81b88730586394472a900d1016375c776549799da33fc4078333292e4a8c0af8165206e0b0c7c4519596ee4c1c5c4928324822f9c5ea8bf517c63b945f98eaf1f2a4654839d0731da1517640782e104b20ccc6ef543ba94a4d1410c531585fa201aa52cce929493396108821519ca4c528fec3e719d633a410c9499237a4c9c8fe8ff102360ebc89754a5a68a2064670826499db203c19282c119da40daa45c5c320213e260b48e551c060d2c7c48064a9471054a51948b0a0218dca5252679f9a499ca1d54a3a91618dca51545ba8b6517484750a7a8ba429a90dca3b24364b6271bd45b28ba)))) (q (q (ReplayFast.packedGroup 6 0x554e2ba85691d9d47e696d8b8d23f15546a00948eaa9f1fc42f68740aa9b052c7f3533f8fda4cfc9da5549846a5522aa5c4f50acd32a67c18ca91fcd552672892e32a2147f68fe9024a937526c10a554794fa5182a8cd5192779429e5be90a6aa8b393487583e30ced4e9e9d38f1aa14f2e349838dd1214e49045c4954396e62ddaaa0c6c52461409672690eb204a36a2a9fceab276954f682d9114aa771fb49da55399b723c6aa9bc2291bf541968328e34aa6b1d542d686feaa6743ac38d5531901212ac27b9030aa5f0ccc9718ddeaa57201440380e92a5606f4a96c1a5033554ae402880701d206940cb8807100a03a48e081a527161064404819b1baa549c36e880aaa531b4c8b051e59016170c8f2552787f61f4c8e6846123b243aca03871b095216ec7a055259e660cd481c55239a5e3692a90c1a50335547e1f8901ea3e73d048f98f20aa3b3bfc71850b1a0c23bf4858539da73a458a785c7eb0bca1b547854f898d7e105c7c450258b7616ac812551b96923362a8cd51514f946e691291b8a89f039ca27536da6da3692a8bc8871bb154567da8a60aa0f541c7c94d838b72360c38d514ba2964bea90dc97b140220144c7921d2435544e39185b90e355446073944ea9db4edca7650f5a1ea3d5aa87cd251a3e348c91654ed8e8e53b43a0550da2ea2f9aa85d43d08795426971944caa0f3f048584dc789ee371aa82cb3f16824efc8fe53f1962e4fc2a81c3b724994b86970843ca9d728044028807142a4684a755255a4aa3362a80d2a11dfa29f2a7fcf432075360e6c68d82a9fb36dc6d354fb952a3ec277dd4ad1e823bea9dcc273277153e670a8746a54b328495254f7946233caa7ac3dd1e4553ce9c98746a8d751ac7c954f1817a48ea8f5c3df23d553be5a38cd89bf337e487554ed84064e4c86353a784364e9aa75d06f1dfd47ae27c91eaa9d31d1444c8748a99f1774a6754e7829a3d2aa72c80525f602f4a6d54e39dfe2952768c11d1f0544761fe911ca76f13349db8e149f833bfc83454a187de5282704ce091f823b42a70cb211665537e5a38cd916cd50662d69418a9bb43ac38b54db900a069407492b0a93352646dc91a6a8d7297c404897b131e534c90e924321623ed452552a194aa297c9508a6928d553665bb8dbca9af1e9c3d054d5952238d2a69c97b131e487483051f9a60e42849418be717ea3e348fc4e73901e4e7473953b983664ee2a68c2191062085a833d0671f2543260d290c8a383027c8e054cfa99e1dc444c8ddca99f1dc47ad50e78fda439aa66d0bd17ad371e25592eea6e74dcc6d283b91b8d528e2e193d91caa528aa65c491094e5022a64c1b704fe4ee2a63c7b90f66206aa62cda5263f0fdc98f526d8fda1f1c93654c3a16642daa60c5a124c152fe27b84f91b49431e13a8210a7df16ac38451e59e565232a40c80b0b863caca40545594e6515453a4d5f9abe10546af82e50832065440381bd23c952f69239000a76f3cac81352678dba0fec23054a39ad61c6a75fcdd71e9d45a63e4948e9a1b030480653c3967e44ac5a0519b875211ac82151ab8b6a46aa807d00f1b4948a60de8808a1e3142c878500f9b563d8279aceb51e6944b61db912d2021357e6af8805201e48a4403500fa01e18dc6af880505c20b7417182e52716201c8e4880b0f8e37fc2e1871b1ad6466a743d2ff033d452636e9148a337202c36e919b1d0d48a6993857124513a1e40585c30dba4d241d4846b076e410c8088e870c623e9a807cd5f100a403c2b893272452201aa5cc98f243a419a870c5bb1df1323e0dc81a1033552de7a09042a01f403c676880aa4431a4491054018a125002807c2e1226e203c6af880505ba0b8c404900f046e18d46f286391bbe40d47a183330eae52dc8de86c70cb23fa410886ff191e438440554b7a716357c31a88050c72379c40782e1046e377c199875719ca3d0ca548cf7296e52e41f1865b1b521bfc9e18497100e507468654b9901e0b8411b8ddf1e8633dc45a94b71eaa16b46868806a01f403c40450e1892e3d82686c80f05c2377c194832f05ba0b8c17e943b1016343436e90e0a01f403c40353d38b86202a807cd5f100a0b74171900f27a646f436392f9043252e417182dd1abe201480793d3237a4be440582e105ca47242e1938b0e7e1cbc26491691d7e4a5ca5186dd24ce3902a5cc80b05ba0b8417182e52392170c89b880f100a4e2c3ab8ce51fbe372424b90d50dba52e44059347276d52e672694b9297a39a482d8f2b1a9637849f78445218e3942a5ece4d29720fb473452679e820fdc6bf500f90160b7417082e305ca47242e191371abe20149c583dd07c645a440585c3100a1d5c67294b9268e0ea469e8f45092e351480754b9901e36a4875934b29721c6a8b4c73f257a379a9e9c2dd05c20b8c17291c9226e357c402938b27a64c9421e83a90eae3c8c7268ce5900a1c9424e94071ace37c29e9c2e105ba0b8c26493a3252e484c21e93d3034206a41d78ce4a96f201ca5b82e105ba0b8c172938b239245a29e1c805268e0ea469e8dc72056125c6a08da507ba111a8b4c80b0b8645a2a5dc09f22d952de40494b729764c9c9098806a9772024a5b94bb100e0b8416e82e305ca4e2c8e48ee32786202c31986bf101e1b4c8b0913704b244b46ef90351e86499aa5dc5ed1015) (q (ReplayFast.packedGroup 6 0x521271cc3fb0d05388e1f18e22a16f38fc85b4eaf9d5e38e2aadc683114e1a02aacc56d28e93fde2809034a1f31b74a934ce7900a339c8805515a8c254548324e619016398487c83b71cc53b465c48e0a99cf02f408e8ff0a23b4bec771552d837a54b2674c569088142063e09080a76f4cac59b4ed591163b52a28c7c71caa3ada9d4c7a727514ffe07993ff107e54828fec5a524c1447e0ff911e9e6b13d48ad8514aa1f124c7f74e1d9e861e9c6ef54878f8e521a717ce2f1c395016a02950e9d6b1f2475a85892a263cd477d860b0a361c4a96cd2fb29293c7e1ee8f1ea74f0fec36e8d2926e5407e1f283f3203d49be89b88711d6d52be16682c72069555e4388dde9eef387c83755459696529aa51cb73217133de11490b784da5212853ce511cad3ade1148eb6a7731eec6a4521181d248429dfc33500ba058a99fcdd503353ede61492a1212a4b6c8508fb717ea2f9c9419307171a2dcc5bd4cd98a0e124c2529408a7e313d49e64e3581d25482864c0e9219152e63e985c30e2554065258a531c625402779cb7d1719431614d8333252934ee5259063287e51c492151198fa24462a75c6910d0949ee6908d1b24f5500620d94009c1f03c4a7854ed8f96476a7c9ce511f3942465b9945a9c4736a4726901e9aaf107c6878d56a81731f4a0550f18ae243c2a65c4fd2995444e2ef8413222548fe14f923ea10b42147114df59bea388a843d085210d389e6fa90869d5f3abc7134e2f9d5e38ba982d30521214a869828b6ca94f4c145b55079a0f2529a7d8ca971f6133ce5198cf2a75719249d5536f8fda4dbaa84d509101d4e769ce880e9b07360c405532fa65e203a860c6352181517ea2f880e99930bec66453d9868a4f6278bcd0f1e2d4bce69092f2a3d719048f55511855254429cbd393272d43f628384ab21f9381e2e28e06aa3354649504cdb996a336a9ded3bd254142c68588f92a5d712ac939552b9b9254d2922d2451016533ca95527390120fec93950cba80e356c7ab55518e4a129ca034f3f8666377a922d52b248a203c3e387ed1e7d51de1009476a48b491420a952aa0b3016482c50c789564572922d2452a56202c40288072716431c8668808a18f431c2e185f10bd65542863c805007253a49c990c7219648946d692eb0fd253b2865c80501ce432a8a9c3f922a541f62c49472a48b2cac58b8a01248a41e483e94a71c1e33cc52c908312f638a4a758a551f5e4214843952b10162854403938b1a76292c7189501152e3ec49948b372112431458b8a01248a41e483e94a71c1e33cc52c908312f638a4a758a551f5e42148438d3b149638c4a808a971f624ca45958b37211254ac40585c3142a201c7d9938b0be217acaa8880914c23bf48348ef3297238d47c98b1f27e242cc7be8cd9260a2db48489095240a2e5410185f1267e170c2f59551277e2022862d0c5100a4e2ca7493932772292c9028b95162e3ecc5fe87ed0fd24bac4048a611dfa41a4a5c8ef31f2638d459093f121663df466c930516da424484a90a716ce2da45b090b704523ae459f8b411bde4b0467b833d294655147bb50c58e8215748629556aa8b20640d78f32a5d71d4c3a692eb0b861f4c8ae94892802554475a84ab0e421ba43758f191aae3bb4aa28e4d07c60fcc80f86c50a6e206a961c6c925854efe7d98bfd214e2d9c5b48b61216e08a41368eb9277e4da4a518e4d20b5526ea03871b0faa3d7aaa8c7d32aa134eea95880b100e4e2c69d949b25d652bc27f84fd23ca5052a57d4af0b8653a4975939324de1d4c3a6856d07ce4e9c3f4931f25b21d4c3a6856d07ce47f296cc20f287a4b6422253a7a9d220243dd9557037a36b48a9922507fa033c9d3549ba71654ac40585c31a7653a4975939324de15b41f38807100a3274a3f949b042250f4a2892eb09fe13f49db9372a8a34e2ca7487530e9a52bc2e194510fd24b62a28d38b29d24e4c40488052aae1d040de915328a20ff467450a79852429a8fed2eb0f76170c720948d0c5618c46d28499299614548fe85410a8e206a9d3cf4f1f06392472a86ed0e354b6678c871b0f82474aa4ac0e927a949be3dd856d07ce09dc432826d24de3c8c78f94951c9a1bdc3758d690e36145433c94151a4e408a69dd38b2a56202c40282031a76534496c939328fe17c42f59415263e11ac2348f2b299647f296cc80504064e2ca95880b1a7649b42e1880725b21f8444c87e9274e4e2ca57880505ea17c42f5941510121eec2b683e70b864c7c795849925de3d5c37f8e490e163c647e486dd0cbe1a2482d911ca74f51fc1088f1900621c6c3ea931f1e5636bc24c8e51282e3d5a96cc80b0be254ac2f5941504064e2ca5788090b86201c40281bd29f23dac8a9945107fa4b64a6893a707fa20147b59451101206f467353a7993a33a269dc5f10bd650543dd85c304ee09b496c926f1f92451c69d8f2b29963522674cce9101220149dc92ad0296053c9d392b119ee3b42921d2431f25339e402883105f2339c40492ad0296053c7fb8135023a4e9c67b8f82a55b3fac7a78dd727b14b663dd83e704ee09b49378fc91e4634ec33d92d8a95f1eec2b683e70b861f4c8ae948909ea52bc95684ab276e3cac3a292eb0dda523c28a8d5722b552e652588052342280407490c92971555e3a09555a5d63852a3bc0eb28ed) (ReplayFast.packedGroup 6 0x36ac71e80a11f8a520294ec6372c7e192445c86531d3236bc5fe82ed03fe20341368e3d0146028413280fb253a3ea49f1939f0606202c2ee8ccf28713ea66d7880d03c62ff417681ff04da38f405180a104ca03ec94e939f1f8a1b8417485c527163ea4aa8880b1b060edc6d483f11b1d3ca62b88f292c09333e6678ce11c0e42bc85582889b1f3a2c3519004a9032ff4a4095a6ac7f19245fe81ff0c6e203413686532909356e28087a91fb13576402857125f23f7a7f7c80d03c2492c763ccd7200945a68b485c310154e7e07d933b239139d60ed9028a73320142bd9248a53b4a7405080a325f63f1486b5413892a482a8b4c80722d23a646d786510c9e2ff431b941321864a744068fb907fa2ff49cc80fb1d4a12ac73a8ee9273e067aa09d1691d32194432794131d8e3a945fe933b17fa0c04ad38fef1aba356c77482f110093fbe5fe84ab1fde379c17888049d8f18dc40686530c9238f45fe537f83b24dfa8b4d38b101617c4a4654138c9218dc40686511172194c3278bfd04da07fc71e8265290a029437083fb28261cdc8b4871b1d8e34bcb1f54138c6e2034329864917fa07fc13682650dc2521440380fb0ca222e432794131a224792a09ce9909561c54a098d8f1d4a12ac1fd939b1cea35c47a08ee926ba58f28f2c80b0ee24792b20c2f1250d58fea0984631b1e3d0273acdd5037a39d2b1ed521100958ee4068335045240a2b1cc77126c9325e7cf8c971be53fe64298ff8ac6f1f4c1f9936aac6b15b421f844107560f8487556339bae37cab18ccb1254a401ab17c4a10f523622a12d425101158b640787ef2c57192491156298f523f6a986d30d1b45589e36987c70b8619248c3562589421ea4382543985da50e2b11c80922f613d487756218fd6587e3b885ed26c958767a183351fb13cce0d28f32ac37410c222843f1b9a46f4814561981ea030486a534d834e0cd49a64cc1866a33027f2c80507523f947ef857f1e1d35d66ba8d711be1585e34c86a11035585672a87cb2069584e2d19260a3ab1b048ea4ccf999e492ab08cdcd2011583e7d98b62a4bf140492f560d8eda521ab05cc83195632fab04c6d51cd53a3e9708e8e9bd3375c6f4560783624d32b02ce651b4d580e6d395f5995e57d2b00ccb51b4d542e81482111b9a542aaffc7a90c92496aafec8090b1247daafdd327035610f2805c05b25a20912ae1c80701d2570a93ec80d24fa402aafac80d196a49f4afa4f81a0ee201c50a8a1d1f01464e529923314de464aafcc3e70d7e1102afbc80b0da617b42e19022abeb32d4657900aabe704f440355198dc21b54131503d9e564dca8c0cd112301324e09a8c932079417e7149077143a53dc52a905f2a323bfaaf8c80f06660a6c6ef55ef901216248c155ed8e1a2f8290ccd1d0e4a57ac90c4df9a1d637e41db845eabd735943805515a0c65452921ca61248557a636e83f10d11579e6d190c327b556a67e295a8ab4b0fb46ed500398ee38ec02c90029c731b5471c51a9944e28a440391a92b49493e407850b249d57966e48e78abc7203c3f586491e91578640585dd0ee251c2785c6c10c923c2a9e7c80f0f8e4f3aaefd2fb27b9370e2ba87a51b8551e62e19478a8e3202c2e186dd204541961149394aa031f241f785289dff38a483b8a1d29ee41bc77f95011496418c832947128c1577672a834510120fec8a855db8856552aaecc6c7075a10ea8fccb731f6647e2aebc4f510120d0c7fb4d478c66351aacecdd52b39552e2c4954aabab34f475e55d3901e1f1c7cc55d18b5650d281fc339207d573e7a092ceab9b1d5cade53a98c7e4ea2ae5cedb212557263b192c2ab8f0f7496755c590120cf40bf8fea9f7f072c7df5151a3b24542ae1d3711f3d5706893825eab7f468c9e08da8ab7b12743928f56a2af06e48ab55bb87ca3cd2694c3fd1a5156e624b8d3ca4431f4c91055b78b86202a870ce4d21c236a2adac5a5255156ce6eb9406ab630fec4044ebda1d61c14a548ebcab5f4b1c38254b78ae252daad6c16b02c956ae231888f08b956a6a138da2a6b315c49ac55a781f60ba2ad2c13d1b4d568e8d193c1269156863ab86fea3f32c7c7be8b39294e42245bd9305213247e2945c80f0c6e4a2a947c431251d567e6eb9272a98b3914a62558781fe561aacecdd71be5566e40481c72b113e067c095999f0e53daacbcd3d22dd565687e8da49a830ea48218d41205544468888f1907c64b3aac5c7f12b15564e24e87250e0556461fd8e4d0b761f4c3444ea3874a3a8aac7d2031b4956366b58d772059562e2f692d49bf31c7c3908df8ab1320241a280d51f0548de4048345246d4a7e94f94d4a9930bbca644f819c5a3e046794de38b12378aac2c0892b0946162539184ab0f03dc6d150eda1da2022ac2c0fb0386386aac1c5dd29071d54a4155818f76126497783e70ada375c7248fe6aaff29f47d8557d8a764ec4a29557b8a5e3da2abcc71b112a1c5a975c8090fa64baaabbc7251ade3d5a8c0c4a509264602abac5530aa21d02ab9cd1d093e3cd2ab8c5610aca1d029d3c589274d43be8778808aadf1624a56556da3a61182ab5c3ab087d55a6407850b0f925162ab3cb4b260955962ee8ddcaac71064a505561a87e3ed469d52459abe49127d6cfad162d4c6e04f81c32635557e2d68602a62b188c98a555d84ea))) (q (q (ReplayFast.packedGroup 6 0x35d686a88089edb028c40284c9085a0254b53857123364bec7d28e511eda1f546ef85c521e220241a286370ee245246ba871aad5348ac6d283dd2265488e40787ed0c6e488ab53c80f0f4e203c31b87ed2c095a9635f86d522be1ae2765c7691d9545462549150ad471624405888129595a861f38f8ead3f170c3e687770e3535ce1fb88090b121f4c284918aa8c72854403897b243a518a6b6cd6d1ae614526a1c3fd1a8548be8758700a8ab50fca2a922ead3b1b746f1569b8faa1f1ca0b55d9a26215ec1f3888d2bb148be7da922f101236cca198da6ad3316ec34a8686a03f456c726901f1b515a5e3ea9036ad2b0fcc3488688ad2713243f88742ac130fec3e99608ad2333b4406568fad0a202ab46c3fb0daa16242158460a26b468c89a91a8ad17586487152cb8a164b2a739c5f50bee39cab44c4c91b964f7440356879b96132440381bd03395a163b88f2b0e895a0e6d285bd28515a063b89512acff16dc9b5567d9f9e36cc709567b900a12843ab96671bce56bab3cce9924ed59de3ea87cb1dad59d602e8cc0ace71ea47e956718ed61dd48bd566f83fe569ab36c1a5033d59ae17e8303103159a615b8e50accf12843ab8d88accb158c2ae8fd2acc7202475287cb252559867a187a71a9e08a4406565fa4723b8ab2ec771290d596e3e3867cacb348046fb55b19baa06f4ad8845aacaf17bc2e186d30ee20ee481156558ee21d02b27c19527ba593a84dce512135594e6898d0f23eb1dc48fa5651859637cab27cdd5236a2022b26c7c72c0a22747ea564ba716408ab24d2412947528c5c55229900e375c25492291be5591e3e594d6a18317ac8605557901e555c7a554d78c6e535ab22c18f02c5476e7a191daac87375c06a8faaaabf1b1c1d687652abd58f640291091fbd4d760d2819e9d071f547414ec58eee3b126b8c3db28ad3b163718ec4a3ff201c18091fea15750f4222519183624642703c80f1d323d22670c6bf07ba573aaf3c0ed23913cfe79f880ea31b3bf48c68808a0bf0ccc82a4e239a46346c6908e22a84745cca11558189fa5602794c56d1e515756aea8804aa2b545477f4d419a822012956ce4325593e263198f88a6b7142c9ad503d9c2a40f270cce1920bd561eac395e6aa5f54bc40755739a4a55caa76c64929d9355e6898d56a90315c4a4054139a32504a8f2cd0f23c9582e645960a9927324c4024dc38d9a370a8a9c63922a53ade75b880ea4df49bc40753f18b124fc293dcd2324f553ce17894f2a98318d4a60526d8c6e49b2819d38b060d3b5e4078ed720693f4e4078fd911723f4a76fcedf101d3b564048ed52065509e1529426ab9315fcae4557d8a7a55f28c4c64323114316862880ea80318e4a00531f8c724c7aa05cc792815384e7098b82ac0b4c5c4074d8f9a26346440787c71e05321e6438c83235148066468c8923514e9e9d38da4a8474e8c0de942299d311b4674549788824c9ca4b4f738ee252ca92ecf430f52519492e55838ee2560aa11c7452a9e1d5ca114f2da25244f2ad2c3d72b4956b6ad68f2c9fe73fcc40255eb8e4a57ac38c4e559caa3dca81fc1a9207d382e7058b8917163ecc5b190b89ceb39d440652a58ae24b828afc5ed101546b63e991ac9abb1da49f652f9857a4be28cacdb71f9d4fb63d293eca1331ebc3da881a99a31344269843c9d9343ac3814ccf9a623aaa9facf9f192e4fd293ac809037a49d29cfcfe51d114b1e3ab8ebca61b1f1c3434eeb901a078c78352a7a64e15c40cc54b597e6309ca5a529d9e82586aa40d3272425504e4028de70eba504a99ccd231f51548e6b095229e8b13c47a2516984de09a49b8563fa24a40a27fdc17b02623feaa1cd4390c9e1944b1f91690c9218dc329880717fa03b4404952d100e36944068e15267240f44054e13970a4b14709533997fa03b417881ff04da50f41d283a70422076c5fe81ff1c7a063c99c9480a873193c328963f100a36946d58f61101558feb1f921d0c9e18dc3298649117219448b48809287236bc4c78e1f20ee41e483d8f8114b2420c9198a15100e4a745e88bfd03fe20341368a61172a2d8c71e80a3014209946c592fb01f606f4370897b03b6518c9de8fb1210a4a9c3f68e15031e144477585111c2a1fb44068daf25f6076c37080a101462ff40ff826d0f5212642b68fd91e4a4c342e292c717fa07fc13682f1273e569c405938b0606560c6678218a58f4b1c80283f10d463a2a775ca4b1dfa4014b0e9069196251845b9932b1dd60bc48d08f33273e2f8478a8ec9140239948339039164233441258f7d16724c345c294a72112309c5bd8edb21324b6c85091949dd72ff44028757092e3bac2b88fe11aba3f7c73c8dd705ba50f47cf915f2be64a92953cbfd100e03ec8b488090ca2193c9538de72a5a2012953c637101a19245fe86531c7a36bc97d81db03fe09b413286e122d2202440381bd01f622e4b1f9439253a4014909952d264e20143ab84971fbe34f46f892a7287a4be48af82dd05be335c86f85c5101648046eb8d67192e3c246c79424a40337f4774938f24021e1c92384e91b123ea2764c5110ae24d6497c91852c3611342358f411e123b22963c8050eae5894b1792c69b1f0ff433f5439901a2ff420c8e3c9f533d046d483f108c54a7640386370ca619243288bfd05da07fc406929d1a22) (ReplayFast.packedGroup 6 0x4a34382880f1e861ec411491d31e961da43ea871b0b86202a979c7b1093e150c9798515224a3734b1d54b18f9a16343b794b0a8871f5438d513da1d620347e9913d28861c14b338229224a3724402826d2562534409883352c613d4605080a32b3e064c0c787ed0fc21fa440790d31ea2333439892af1e3257ac40682291af616ec38d87d50f824c748e994430e0a599c6c28dc9100a3ef46df4d7b9e323d0424f8705263a1f5438d85c310154abe7a88ccd0e62028405187ed101e434c3f487e10ab6158c04f80950ada567c21692af263e3f2482186c51a5645146bd86590cbe369497790cb0e161c3c77c52af9ea2333439880a101461fb440790d30ab6158c04f8c910ada064c0c8842d101a08a41368265255e1b84665913b08c2549c22f92fb07fa0fdc40492471a6236bc65c93f31b4a3d3c3ea83110b8257d40f0871b21d636cc8f39346a55f203411480a10146434c04f8c91032210b413286e108c2549c22f83fd07ee34c48a58f831e9e0c440a890289f7b3ef495855eb8f7652a49f48f56a28b1eeca5483e70e0e451476791f31a6643ac2a0951ea3cf3f1c6d3514b9bae32e4977914a9ea3028405187ed101e434c3f487e10ab6027c04a8c910ada567c0c98191085a063c39593930eae1d544028f510e9a1cac78c91d30f621f048f385bb1e8257ac2a1849f224a14546e683e7255e58ea7a8d47f101a08a413682650dc21184a9383fd1fe23d447d391d7a8fa475c66b8dcd20520c447c18feb197a58027f8c80d0452064c0c8818f03b6078497d8cb719724fcc64d8ff11e9e0c446619602a8ff02540c9842d031e51fc8218ccb266e3322666d4e90ee2202ab19d63325dd32466488ccd032210b417380a1013e4bec891855b0fda203c8698fc4a2470b9c89182b32ce5448e101880b0dba1dc489185c325661d04a7483b70ab21d4c87c913b101243acb4f956d0e353a4e234846b23a61ec489e4fc58fd21f84101880b0dba1dc42e190f92566458489d94e910120edc6cb90eb2ada479ab39d673101d55b6a4d87c12ad9567eacf8fc5101e0a9c15492faa20f585c5c24fc58142567c0c9842d014602547e2910725c61fb474986530ca2193c31b8e15101a202cb2e8f6b0ee23b14b2a85f1289e36549c98fc304063aac19d8daf100e3f4c97d826d03c6366c6cf8e75043232c480391d31b9a335c794947c9aeb468477f4d0da8ae152c22f4e939f8a1fb49718f490aba1444289944f1015333e9ab8ccf08b5513e7959654a75b031c9d6554f8ee2553aa3dc46b0756586a871c4c926b15abe6668c911b45567eacf96af0406064c40580a103fe48943f68daf2ca659543b884c9100e2014871947b289e375c0688e92ab3f5abc12b8f3ea01b403486a959ea7970f84a2b520b8eca1284905511385da4722775c5c10e295abeb57880d289a202c77591132796142c75588091b624becb0c8806a227133c88953cb900e063c21696af101a3bac9e581931a1a4bec6d887ed101638546ba53cb9d8244cc6e693ca9aeb17743aa87710e9544ce32891329a1b34346ba4eeb9016064c77585eb0be2201c6f48daf2d1636926f4d6af101a1fb404a880b1dd617c42f58eab06761b740c7842d0326201c6f4826d014622c40f18e3f25f6435c2e28e7519623734990821928fa3cec23490dd203a1324808844f0acd3baeb57880d03c6202c3f6826d26420844a1e8eeb2cc61444285903d101236c497d9619100d598e0c7842d03265abc04a88071dd6028c3f69663101a1fb486c81e304da202c9908211287a08649b0854b0b122024a7e96191c7d53f640586dd101a09b4803961b1962335c2358469089e53f480e914f2025598eb3193cd20aa159a6f4c56d20a9598e0c984c91c2a20146d88d0d25f543667a183311fa53baeb57809f0146202c2168d151a1e345c28988071d321b741fb8eeb21b2598aa27d47b289e438c6f44eeb9a1e20341368e9922663734b0c8eeaa7970cec9e595e502bd3bae71f8eeaa0ab203413681e306761fb42a78571100a415417a80c919360b0466d90070f8e41926bac8051cf243c46e48d749a1b51ec871944f1a193e9e10c91bd1f4d51f6855947c9f4f0854a1e8fa7087d5a9e9d29394a1c7513c8714d0d9bae20242859272ad175864b458de91a1949461ed9250a0bf0bb46af82e89edb0eb47ef56afad5e49b404a8f6d2d5e032482f809f01465a9c0c9842d031e0ccc0af8dcd209a201caa4918f2d221dc44055691901618dc06487ed27b21b7482d94870d1a35ac7a094732d221554330925aa09b413484d551f88d21a44a8f56af9eda417cb5380a32d5e394479f56afaa22201a82fd05f2d4e3db440483332d5e202427a856d0146064c98f92731bae51ec97d8e511b624d6c6ef505f81463db4b5381930666417c3f6855f1e7e40dc72887d52d65417e0c796a706663db4064815f1b9a417c4048589013e028c04a8193085a5ad421696a4ad6b0fecb5596af2d6a2024b5596acad6b5ad46eb947b1ca2377c28595ef25263d04370826504ee5a42b5ac80907f61624939902d0a9e14f429d8da923e63d04b5856b3ab3e51eab58cd3320855abe3ea87cb206d5ab66918d1f1a4a1f4c87056ab8c6e18ec79f569185ea4ff27b6c8050eae3db440556a58c665a927b6c8072d4e20141998f6d2c322024878944d2d21)) (q (ReplayFast.packedGroup 6 0x38467088e02aa571c8c39290eb1c473d041f88e22994b1c8c3929473101532fe3b8880aa27f20347d98b611ea2292c04a897b1c5241dc83c8a57013e263c7c091932b3e028405190d31e2a3c945fe8be120fe420c5e88191031e320c6da906b227e1f543e687c70fa630a44048a61197e3c6ca188b73194a54ac0b38fb1162e3724842932926261fc45ca945b28c2518c834531392f638a483b907914ae3e048c98fb1162e4ca483f9083210a2d844068f1517a210b4989921b20d251848fc8b95240a202a989c5710eae5724989513f8142028c869913f1bfa202a89fcf5120d62d844068a4b012a25ec714907720f2295c04f898f1f02464c529959f0142028c8698f151e4a2ff45f0907f21062f44216818f227e2c5c8438e4702fa062465a8caf1966202452f929b0b1250042558a6921de518c53e855f0a1641a47d88f89185251849948b9523f1391e6eb8db5101a027c7a8959f032210b40c78e47013e10b405180a121a6375c6418191194a5094254941d2d02202aa0ec3fb2926202a723c16302ce3d0c1888dc9196e391c7f392fb0b12500425484ab1b6250746d45419ad0251caa0ed1f30766369289fcdb50eaa1b1c2d6913f02fa062465a8caf1966202494d8589280212aca0e90eea27f54ac6e6913f21d61c0ca0c8dc91e864a8aa95c16302ce3d0ca95541da83a157c2ae8742a6033d440c7833504524c049518cb725f6332c136900aa603028405190d328a2445c980877110154c0698080a10146434ca288229066a3c94a2287250e36170c4055445813e028404a8193085a063c7a09445012a3d44acf842d031e3f0ca2b8dcd02be372465c86692a6951160f0944504065abca749575196e1d5cb0d8cc9100951160f0826d1e82202ca3985590a96156c7b5961b272651127e1c5510aa63f0a980cda70326201c05080a321a63c94a28938b207a4b2c694c09f1a5140f62ac855b1f9a1d1a694c72528e6202a965d38b0e36170c40551178b761c8c9c5871a9973203404a842d196e028c050809f25f65abc6658cb921a63c94a28911710153b2623584691d91445e40696810ee2170c6fe871b1ad609b4a398f412c7615642a5855b1b9a3dac9c9947c9973027c65b92fb199636c405096af101a028c71f8f5103260644216818f101e1fb465c933b222e15442a785711fa620147a180c310163dac3aa8cd6a22f202c40787ed0dba3e8c40280c3222e1b7440787ed1e860534b3295d31fa64b2c32885550a223aac7218d292079445e66b87550bba559488b8f6b0eea1564b328e1527da4c0265cc80f0fda32dc97d8ccb01425abc40680a31c7e027c04a842d0f8e202cb408dfd2cba35aca398f410ab215542a58f731fa65874374961b04da3daca1e8cb899af203413690051f462014a688cd7101a402cb188da719323bc265cc2df042158f64028757074a58f27f8ce152a9d3f369c987571cc933369188fbaa79f203c28893cea8ff203c28995e2a5db11bc36884609ea33d442af92ed0aba51fca0a8ccd0bd6202a666d38b0e814fae38388930e0551fe9768f510aba157ca3f8771101551fe3a085f110154bb67a88501101e0adc15a92faa4a317943aa8742a25b44b44055061a0c23bf4a304c91899a371a7a8cf51192215b40c98191085a063c04a809f04aa096436a925125da3d449e780a101463c94a3f954f10154bb69e7968d2bf220243f892ed0ab2133426784c92576385422f8461252220149f58db124c2491c1fe92fb224a3f1c9f98cb729a20c4466652ed8142028c792954f101551fe7a893cf0fe2494412c82551922064c0c784cd099e132495d8e151f124a4440292bf1b62498440696131e824bec8928db7196e534419a8ccdac624ac27a8c0a301423d44792880f0f521f1ca2c4f51813e02840518c910ada567c0c98191085a063c7a8967321a63334a3f92ed27261d5c3aa8fcd07b63fc465c93d11c293fc6acf8f512ce6063c0c881931922027c05080a321a63334a3f880d04524bb43aa826d04ca4e4c3ab93f11fe21b841fe95ab248e4084402880722961dc4405514b8e8234c48a58df31d2e202c67e8ceb02663cac8198daf06124bec8568ccb215e342ca1d4df98dba37e4a434fcd812a064c216818f215651f47e68ccb266d3fc6406826d045202542b68193032210b40c78ff1043232748eb52eda5da533c40552edab3e3d44b39818f085a064c648809f0142028c8698ccd28fe2034114826d04ca1b8497695f50ab24c0470a55f59ea23dac405530187ee1182976c09f03260644216818f1a32345c6d892fb2d1e32e665c8cb7101a08a413682650dc2201c2ac84c908c2117c40292b107fa0fec923813325da4fcc4048df319e20c441a193012bea52948688dc183c25342a3fc09f2b3e52c404a8c910ada10b41f3931f1f92410ca2b86c90d8a51fc6e08ecf0b0a4f348a285a51c2937063dd931f1eae1c1c24c85a5298a38546958742a8ff4e4c3ab947f10093336a58846908d611b42378ccd21d61eecaf587530e9a48c47cd87c11b82150c7a0968110153336406846f08da15b4a588ccd24621ec43e0826d1fa64bcc7a0968110153336a58846b08d243ac4038ccd0f6e1c1489e93e8999b11ac23490eb101a201c666846b08d243ac40685bb227a3d0c3d487b1101e474c114876928863d2a666cf41093e) (ReplayFast.packedGroup 6 0x4c0440787ed272a3d0c7e985112c0a479474c562bacaa202a9cad301101e1fb49ca855d099a133c7035395831e3d449ca8e8502be37343aa962b2602203c3f68095032610b4662874b292e1f1ca58876927da3f4c7cc854f0a223a641d38e909d0b567c3aa9301101e37247428cb8a72b58ac980880f0fda4e5499d93fd19721e9cb32938b0e814ff6980880f0fda4ff42ae84cd099e381a9fecf512c564c0440787ed272a4ceca33818f012a10b40af8dcd100a064c662874327fa1d34664843d0a96153c7e993ed1d52202a9cad62b01424c0440787ed012a201c7a88193085a063c94587c7101a32e413692a302ca057c6e693950a9e1104970846921d6597440553959e92363c89993951c2a331475a92eb1b5e05ecb578ea31fde3ca4a854eb5901e1fb48f28e06998b0b7c662562ba602203c3f680951ea210b40c7962b25161f1ca588cb902be373475a85dd10153ad6a378eb50a9e3a4422092e11a5611a47558e9921d61704b028d5d0e353ad640787ed23ca381aa37d59f2602203c3f6928b28de2c5c0c78f51197205945b18f1517c22e54525809512f638a483b907914ae263c7c0919314a6309c83f908317a210b42888f4925d650e40bd94631c622dcc4058b2b0ee23ad4aa8967d1bee38dab15d301101e1fb404a8f5103260644216818f2676574c65c815f05960b1ca588dcd19d258ac3aa8dc30bc6179c6f98eab1c0e491c7e984cd0f463eec40d91d30da23432b15d62b0dba202ab15c42d03224c04ae982c9101e1f1c16582030fda58ac9278f491f0615541fe8cceaba7203c3f686370f4e574ab15d301101e22e47a8818f19720594403842d2c5620242c483fb21e2142c81791d9262655f2b15c80d2602203c329818f1ea232e40af8dcd02ca4a8c99d87ed032606440bd8ea319ae202a751d301101e02544038ccb03c24bec6d38daf26263a8c74c546fa602203c3f6842d0c921b54a379301101e1fb4324962b1e865812b15c6bf19721a9c980880f0fda58ac40486d51ea2063c7c2816502f649fc7a99160a4ff4c0440787ed2c5620247a8818f0d7e32e40b2817b1f0a203412a825b1e16201c93f958b101549fe402931324fd51be35c85f50bee3aacaf1527fa4fe53426ced401291d536e6468c89100a030c86894daa6033d440c9818f2602367419a946f0142028c7a88d9d28a20cd40c78193100e4c047988c8d190a3c9426494530ae2063c0c9959f1ea2201c9808f310142028c04f8f25012a0644216913f28b61c8c69490eb0b1a1614aa990faa8a732e40b294531e3620242c483fb21fa40bc284968eaaa71b14aa94d9d831e064cacf8f51100e4c0479880a10146027c7928095032210b4406913f1b3a50c4a2d90eb2a5643ec0c386c52766063c21681932b3e3d4440380950142028c980880d0322027c792913f286236dca2d8723296e0e94a958187191232dc65d92fb1c0a36c4aca53b382ca0c4478e8589239a14dc36f9552ab2b5004aca545b89923cc46468c851eae372424b945b1eae125c6db8f43062252a43838f1d296e1694a0093b2a8b7059478d880928025a3aa18cc8d1912201406190d125613cc69c987571e6136766468c890ae2201406190d129b544fe6db8d1f08d644fc2ac854b0b1235044048f1d018605ec1888164a27f47cc69994b720864e2c79885510aa64e4c3a353019ea2292c04a897b1c5241dc83c8a57013e48744c78f812326567c05080a321a63c547928bfd17c241fc841880717a210b4980880d16c23ecc89f8db91b3a20245308efd28623ec4842945b08d65ac483085590a96156c6a0919b20864ed450a91a114020eac69f8eff20ce2c5c5a0880b26562c847c8920521163df4a778b951db63eda830c09f1b723474a39880aa8b73d44525907f012a25ec714907720f2295c841809f243a263c7c091931b3a202453094311f62421477e913f1b72322c980880d1f66567c05080a321a63c547928bfd17c22f44a2d8dd71c0a0604a95951f1b5257346b28d6714023d5c50a8a290eaa41848338b1726562c7c7c8880b2cba2ce47be93f7240a422498294ef172a3edaa2dc095013e44fc6dc9301101a028c0508f2521a610b4a2d8da9101637f4a3995410dba163489d55418f8215642a5855b0b0a43ecaa08f6aad6311ac68e85550a9e5ac48f9551f87c6547a702c09f014206447a78fe71c0a0c440378e112c89516e39294070ee2202a6ced13f1b72027c05180a121a610b43e98d9d28b610b404f913f0b1236e468e96a323e5516e6d484a91bfa202a89fd301013e028405190d3085a44fc6d3945b1b3a1f4c88b8db31b5212a46fe880aa8b74c0489f8da70142028c869809f1e4a201c0c9819128b64b2c9f9819103263d4440380950146028404f9301227e369ca2d92cb21a63c9418896451c06019474e8e051e9e375c65f903d194a1c629f9cfe71bae32fc81e8ca50e3136762c494a11015554eaa98ecf21f6367496152cb901236cc40690d3030254ac965545b90124c0489f8da71b66203405080a321a6027c7928095100e3d44acf81930322063c3ea87c728b606049f9911529ce388c88a94e7295257449c98c9a9c473f34711545b8faa369c04f8807032606447f38dd7197e501c81e8ca49c474c4cae68e231d794c4ea6d813510094fce7288313196e4fcc702815f00de))))) (q (q (q (ReplayFast.packedGroup 6 0x9b4328864f1c2a1fb42358d1b012a0284acf842d0ada59ec21f83a1287a3a646d792fb244a076c108880b0ee253caa45ccc12c3a522cb1d525ba4b6497c7a18cc1207209b4ac14f03984e3c0caf194591e9259cc5ca87a514963bf48349461265650e47b9880aa87350e468f8f1517c22c5c40594730b0a585c848558383c258eaa45c1e1207145063f6842d2b3e4c0477d8095013e5ac468d8807237a4504328864f0f12522c2b6967b10161b742e18771076e560c72f947120223cac3188daf29a2076c97d548b8f8e419468f809f012a028466c88091aca4c040c9842d031e5874a4551418f8e419468f809f012a028466c88091aca4c040c9842d031e496c92f8f432917522c2a594731015522e19191bd08d636cca4583ab1a660ea421c9141100a42ac2ac95252b5a322c912880b1fea1dc4a79548b888a586c6e68cc12012335481c56b19a3e5ac4984953b045244e277dc80d1df635942168095013e11aca458d1f0a9651cc405548ba08634fc699880b0ee21b74a4552fd9a3e35942168095013e4b842a5846b25fa47ca77dc09f101a3594726959f100e4c04216818f012a3bec4068d231af23d0c70e87a70c765a5c8704d79901a4d2c31d8637206a1f54b40880a9df736a47a083f107c6547c77d8d790aaa152c2ad858d276a43ec85586c50d923b3c7f9863b1cd21b744054ff39c3a40d43ea8ff30cb2556c4054efba8e6202a7f9d46d24d61c1c9c98ff2a79715b49e556158c92193489c500da4e2403266cc42d2602359466c80a3013e58542c4880d2802202c77d907d1b5e4d2c9118e511c395856b0a880aa5871f842ba92c2ac2b3364406863b260218dc407961507f641f436e967e99b34c0489b842d26023364b3b8eeb2bfa202c04f819103264e2cb4e9247100e16241fd96431be60c0473d822d077249cc050818f0fda591cab286510c9e3a64a9194f91b5e48949e68f3125f658740ed8cd69cf716241fd86dd252551d62b894749edb3db440255fdabfa39ec2dd938b2af139ee83e880aabfb1c8c83e880a9adf1fb440755779a724052775ceeb101641f66b2809f20f93bae77593012cee202c66c930103260644216818f0146028404f969d248e0ee440387ed21e25a044028ef11f8e04d4abb86510c9e3a649ad8daf0ada368c91296a6aaef1fb47ea966123171fb493b50a787f61b546c05475899251d2816c6d523593bae9809136a7074aac70a955899b333642168d650aaa1424283809f10163bee1fd880d2d3a3bec36e83b927061a34722868499b3142c98091369acb35944048cd91dd64c046b2880907f61624816842d2b3e359440483fb0b12027c97690a72316157ca589576a05b2034b3b918b0a1649ba775c4a91dd6359440483fb0b121f4c254902d0a7635bc6d58d132316153c2af95fd1cf635cc980959f085a063ca58963d26f22034abb809f25d94de64079379066a02f40b25577901212a481685350a7248c4abb50a79aca1f4c4044cd999b22022775c8090e4a35cc3e98eeb1b493596403880b2602567c0c981911aca201c40593010326064405190a710164c040c981911cca48ecb5494f11009399621693011016028c0508807032606440c792fb1b6239943f6856d0a023b043d4967326b6494c91b81531f49399673284cd0a22543a732c7ed1b6e3994b54880529ae201c8ff90c3020e579aa6bc1fd29ae15742898f2b27161d02732c7ed100e39947d181fd06024dba853c80f214e37e41a2923b101a40ec8608daf1c1e0534402923728023d826b2c7250b861dc4a4387170e36203c6eb8d651ace1f54b4b93511dae40d47a1880d046e1c1438093772b9a4e4c89280a304a6394412b9245042251a486a54d78f8e20143f6880701aa36dcb5394d7026a325c4068ef128de324c7819396ad4f535cb53880d26fe587481c56a98fda201c7d191ff2c1a04249a851b18b1246c2732cdb12476429c3f68e650aba133c70a96a91d3244cc40690e9283539966d8923b214e1fb440381fd26de4e2c18093970e82399479585f1286e144cb54880ca6df36c491d90a7100e035464b9437101a379484f87c723ca4dbaa1bce3f26fe50da781c7ed0aba13342678f02a8df0d1494c5351900a1d5c264857126a137e640783451dad429e853880ea203033c880550f894e543aad6c0bd2b59583609c84e91009585e5c18b850d32585c767960c9d8b1b74762913b271637e2980c09f2602203ca378f5121ce1dc44054f519ea23a14980880f2792142c404880729b6064c3f6946f0aba33147329395237a063cb15928b05ce203465c94371916492c7a992a390161b748b053c99ea23a1440394db28de4e548de9301101e1fb4216818f1fa63d0c3d3880d19724c4c9e492a31b9a369c8998d8f05ce0b7c7f7822d1e91363e40787ed1b1e47d44054e85a602203c3f6842d031e3a14ae99301101e1fb42ae8f731015574e7e993c91b9a44cc40787ed1b1e560c405546f9ea2201c980946f2ba632e44068203272a46f4051880f0fda17e4a4e8daf0a224bec71f8fd319963d0c8038f4d1f46202a7a6c80529b64c4c7a6549d901e1fb4a4e85131e56202aa4ed1e51c0d3d367a694d0a8c7263ca31546fa6024cec3968735272a17e4a37880b101e1fb42f885eb293a381aa37d301101e1fb4945880d0f8e1444b0e946ea72b) (q (ReplayFast.packedGroup 6 0x48cc92d52fda5fa373aa53cb4d294d4a865a692a0a60b2d34982532ba6564222b0bd32b16714ca69949088aa2b4ca459c4fb194fe3ec2a6aca7f29a941e683c8a569c6341e452c507ba0f241ea904d2091c6141a690490689c5b482452a4e299c5238b283bce2920ed387e70f8e2cacdb03a4b36523ba47636929c1c4f52705520e3f89482a433348490c4ea79d4e203a889c29922255a0ea23968299c310946704e199c3254528c0c50d2301503e3b8940ea62f4c5c40756618c8e59826adcd5b101d35963d38d64a5031edc9404e73916639cab4bc7c72d2d56c60e195b0a73714349cd4d579a22355a927d24f101d414631c9050a0b3026482c54639a26518a823c645208d408613c9020a9631fa4a5854c18bc653028f2cd1123c9504e68a9412a3fb18d48fe515389f2454aa1cd2912059518636a92910d71560e23892f4a91717843239612a967420ca59525ba9f637d2a59d4b31be93c5e2f88f16a7b708049ed52fd9c3e41da8a0c7ed1f453c5e1dc8f16a06f20245308efd206d3c0e07a910aa77b202452f8fb5206d547e297951ea49f1fb4927563d90163cac3b88740a203170c9864e9781ce033c74b5561834a065a6eec7711bb9418e8319560a0b308ac82c500398fa400a7fac5eb24c15176699945ca2e355dc8b85243a8ca49749f38da2aac355849214e4b89563aeab03d6070362030c6d38e4b1fe93eee3a88fbaa6ab42ec9aa527181d254b466c9494a833203c71d9138a8c7346474c9260a9472d8c85d94a2aaef55dc8114ec5a342201a9bfc653101d43562178421032937ee63e8c771c7e37ea859c33505560c8aa8dd51b165642ca7c0d43f190e4f04a4c53e7a7ce39d2649c02d1b45411e28790469e0f203402c8f06a7eb1ea4aab566d838659b281ec5a31b493f36124824726e153e60ff82e8a01b1b8436b82649d4f1f2c7528fd4ad4311b42bb96a09c271d94ade4ed78faa1f1c76b4ccd8ad2333470953cd8a76060440456a7900a1d5c6f855f3846e18dc6ef4ff99ff237ca8ffc5ed27c953ce07491c09feb00cc0534cd380720bc413a81ff19a552ce8c994faa72f178cb094ff1a4724f72af4c6912bd1343e6898d0f1fe1384e2b48575103535466a890eaa8531704a145195a32a384a883d107170549e62e19278a04306b417c9020a1b7203411890daa2070acc8815089a1122cac59b506f9c5241ba861c3fb0dba119a7c9c56d07ce1eecab95477a8ee3e4a8b5c80b0bba45aa9acc5a90e464faa95ac6332569390e50e94f69bcb489413a95c0ab8f1afc20e95c69f07203c1148f4aac970a6c6a756b181e6027c80c8fd110113b367a08eccacc31b4c2de867c9aef127c6bb85430a7e48c4382523b8b66167ca14503794da2a0272bd0fd1009513e3f6944ea26b4f0489a50e38fda519aa27ce15289d419e5258efd20cd52ae68d94aaab0313346489580a593519c96490e2a9573474a554d75942a201c4028a011ae93f662858fd89acb3d0ca329028aca30b1cb285579a1d655e277dc7710bda53a2750c7571d41520e2f294829cc3202c2ee8e60a6031c8c39294acac2b18ccb0a880c99b333644049301032606444038efb1aca203c72b8345246e40dc0a6923b04664bea6b2c80b013e1fb477d8cd91aca064c0c886dd2cc215542ae85130a2251cc79585b710125ac4b2556618fda33644048efb260259847c18db90142028cacf87ed19b220244038efb01aa4c040c98191031e3794328864f1172203470a8e4326b216142c690c31906325c9c58301272e52cc3a08fa30406201413680371fe9430e86186dd271653cc8ff81ff239147fe1fe85b71ed619fc34d86952461430e40287571ec23e8cb178daf092e430c8ff92fb1be257ccb535359813e1b742168191032633644038efb1f0636e472183fd0c9e194470a88b90fda2024980818f0ace4d649e68ea7201a2014923938b2d624bec7e38e7729f2080c7e696a6acc31f1c7ea96610f41390e32786511c2a1fb440480d51c8605f478d903d26b2201486893f51de24e5c6494f83813e1fb466c8809100e3bec06a8d652602064c0c8818f28e63d042ac85850b1a3e0c36e87ed07fa56ac923938b076e5ac473b87471b5218343a9874d1d623a2a7c1ce432b123e0c7c096730faa3794329880d02f605f486a92fb03fa4dfcb53903da7ea4e2c180903c9f03202406a95891f061f547ea56b1a48e4e2c73b87409df73bec4038cd9101235949808193085a025404f96b11f0244dc3e38ec528c618dc328864f1c2a435497d81fd10161b74b408dfd28323ea47a085550a96491c13681db2c3a5674814939724e1518e77d9301226e5ac46b29463101549c66e6947ca1ab193c3288daf21aa49c48808e991b9258f2a31c7c70dba59742e18e889d8b3bec98091370f8e3e0404f842d045208b48328f990aaa1e94762880aac9b59344074f819df64c043f69136ad633bec98091371a3e027c6b296b10aaa51cc40556b1813e1fb4a5887c7085a567c9808cd910123bec04a96b116c625ec71490771f0241e452c923320f6420c5308d6517a2518c9de8fb1210a3c0c3f68efb0f8e10b49808cd91012025404f96b11b66063c8a092fd1b9a496c3f686510c9e3854a458f731015522e3c4914125fa37343e387ed085a4c0466c88091df6025404f96b11b66063c136948b1df6) (ReplayFast.packedGroup 6 0x159aa30c80d26e2518427a850109fa2024879944b26e21b0421087f11cf24a04b0994830ede1da48668e932ad543ce3f890f324a1584e2f086472c2543ce69790f2a8c34dc436084212bce1fc4a6885e52ab234bca3050f79a3a348487b5371a6e220348a3926d101d451e8a39371263e2032798ca611e6220228a3d14709ea4dc440693471922579c4058f2b2192202c3b887d322ba12a4b1a5147882a451a89dce6920b63d7a9a0c6db268135ae2e187710e3635ac6fe54e39c5a3e1ca71514790164dc440695e7101206f48a391e511020edc89d85c30ee23e9487595ad2b0155e6150905ea28f20240de880b26e2203422c845723ca3e94a3c9580a6e34dc4af39147101e1fb427a856d082a159c6978e069ed3456c7b45147a6e2451c4058771045215b42e18cd90dba38f49ef9577280a5224abc94e90dda1ba49e55371882a579c2b69371101e14043f685671a5e381a95ac55d0abe1d02b1acd8328e54dc6404880b0ee208a4136914719b238f47ac90fb24e220129ebd3d726e20cf47a5525f8fda1f1c92f864f23e9451e8a392ab2bce451ca6884f52ab234bc70a94398b8250e28a3c80b228e15b4b1a83db08424ad426488051012579c27f90cd1a6a06f4405877129a234bcad25147a40a2032ad2c5c3252256948a390eb293558d640592b51a5e579ca688da50b7e17b43b895ff101e1b4cabb94512c694ad695a83b910154ad63f8856d2bce10842b384ff2bfe203c27e880b256a553c4069291288e1b4c35c91bd03fe03eca0a8809037a491c36988090ee2562c4028fc72241349e0de8cd9033d57fe28087ef2bfd58d694895329ccb1f543858ecf9d9e1c127bbd4e31eed534627e84cd2ab14ad63699447256944862e19447252255dc80a91212a6653443ea8ed71ea636d473250b794d25592af3c5552bcd381e2668e069ee71fb47b94d4f84520cc46a74c81990231fc91290b69ed33da46d44d71a9de4a829e5c3e11e6958fe9f58f432c7d55ae3aa93590ada55ac21f93cb1ae258d46938da927d6532c81e55e7abce203c3f69672a1bf07f486f52538dde53a2af3c5892bcd4d1e7c983e70ada2014264934724a558ce2649632abcf156caf350ed8f760f9c2508e49246d58ce1018f64a7730354a578ff8abcf579c404880b24e23e8c4025107a20e3f3aa76c7a929d93efe1a082831f7d35b66e68e74a94f2c7ca534cf38ee233ca924cf6722c148361dc94c49ca73fcc72955e78ab6579aaced489280a3c6480f55e781f6579c406959d241a202aacec1ff19b254da906d5e7101a491c114920d05560b84ace95ff1bfa1f5475c520dabce2034aff82292271579e40595e7100a375466c935cabcf4304af381ff0f760f9c6ea856d248e1284264875719b257f40cf9537268e483492496a702b20574a1e8d6d20024ee479282e11b5a58cc6d253b98f760f9c2b695f327724d2c7f48f35046608d487655e7a40a202a798d4e31e61535ea71951caa1f092c8d44e659cca32a29dcd3b91019441e2739106aa67461ca9956a9a1d656b269acd352d513e9686094c49cf320142508e78a4a71eec25087570a2a14bc9f754a7ac2e529aa78c5190a2e1c4a95cc771257155ae69a956aad5334cc2225007901a078c19890069ccb375ca6e5379901a078c19890289ae70b3c16b8ff899af1b6c3679622acb341a4a1f8b17298659648364f799a22344c7bc54dd85565372a83c80914c23bf4a834f3194d2559677e93f8a483292ca6a5355a6aa4902b23c80b0b7e55da715c05d1c5557de3b895f6a94709645ca4d718ada35c29ded3bd1496464aa8acb1f2a2935f61988ddea1e7369494885c121e54d063b787cd1fad472607d91c89cf716fc32792bd8dba46b2939d273100e03ec95e8809100e06f473d81ff0b4a2034114826d04ca4d046be94a3257a202c3e39247101239dc0ff880d045209b413286e10b7e461c875938b290d49cea3185eb10153e465908f90a683202c37085bf26821dc440553418bd6408aa51c80b0ee2202c2f58e7b101616fcabb86e103fe528c406822926814af695e8d191a263a6273fcdd50b12065295ec80b0b7e07fc2f592bd101a08a4136900d235939ee4058d131a3239ec4048e7f0b7e40b273dc80b0da6589c872880d045216fc2f487712aee43aca4395ad216535e66bc880aa94718dc8135355a6aa528a9afc7e70ede4d7a9facf4327e93c8620a8f20aabb07fcaae564385e253e2a82d5051015529ea538b2b1665596ea1283fd2cb557f607981a5033d3c7e40686451e3d3bae20a933cacef0a841744f6d900a1d947b6567f901a374c7914cf39e564d92714ce2919e62854837522387f6424283ec09f038606527fccff9100d556e053841508e252427f9c80703fe202c3b881fd224e080c87d90cd10093b3e7a187a91e9543eeb448f649af31b4c8b855ad8faa0d1438d53ef9b5243ac9f754d5aa3a4fe4a6a8dcf9dfa373a72fc98f1cbd549674c96049cbf48747194ffd9f823e1c834552d81d254b2a75c3f129d53f360f08fcd1ff957ee6e695fa9ef348f42b88f78a46738c491950918dba4daa98ad31522b5422632592789b9f297c7e04f779012298477e8a692afd4a7e58b9545294e37dc599920128662c7ca71929e9c3f387c6798a151eed3b1671694e31d8a27faa59d07f2965496e83d8e312106))) (q (q (ReplayFast.packedGroup 6 0x53de31994f6a8ef51245fe9476a4931b5c20b94aca5cf1f7c97353818daa4e02ac8c6d50c665642a7bc7d329ed335e10190faa6bf163c36c935eacef59acb3b4e439c8638a27c6cbfd1f19588e2f69654ac13191cb04534181f603f43a1515190121f4c8a891f69bb3161c2c7881aab1f48747fe51e1a3c2563a973c6bd0afa4b9aad3c2fd2b4d53de2e186d32d293f8e69f8fe2a2cb4c648b252fd8466561a88cc58b22314af62e192bc9c873e1c7214e1f9c3e3e1c97e5477a51e2fd4a3b8e2ea33b1b748ce8eba9b1739148be54779f1a4aea876d0731c5d552e5ea954aab3b2cac405908d1f5a4ca2851c5bd235d45d68ba90a2a74f45d45f45283a506428aaa5d28317d1420e5be8b8ea12f2dec84b507ba0f6420a83fd07f210542a661390a89dcb309c7725073984e41ca947cc2921513e966148ee4a57730a48394ddb9b9a376a921cf430f4e490ab1fcf572c7d50a6a148da49c0f226470351b998ee46e2a92d525101d3a5e74b8806a9db13eca764e2b9c5620328c0cd192301437e11390dea41338b49044d578be2355a716ce291c5959be14c83012cdd56ee36e9478a3db1dc48f64d83aaee360c6d450c38b121054861537da6fa56ec95d8fa508421fc42b6928f2a953e968668808a5774df486692bb26fa56ec04a88091f265004648967310161dc42e190c11e5653a46d28e151f4a1d4c6ab93a70fd25674876910320461b84a3b55bba6fa56ec6c594f7219a20226c5d5bb040659cc40682291b1553de64892ab263156ee9be90cd2b754bf697e94f69f4b202c3b894e90ea63e948fe88090fa613d43a08e1522a60fe42ab8dd926824534b118cd7249156ee95d880909ea0fec2c495bb21dd3e963a6876929d156eea58880b0ee21b74a7487531ee134ae76d9094a6fb201495d880b0eae15ac25084c91a7a4df4b3987711eca43b469585eb282a56ec4059673012a4f7aaddc80d0f7656ec7d294cb28124fbc6eb83e50a2a39246a695ab1fda1b74a3c4fa5900a13243b88f6526fa34ac7d255bb8f7620143ab856b0942132469e92e52b760f7cab993eeab571b74ad551079f9e139488355ab87ca0fc428a8d552b554aee99292baabef57dc40552bb90124aec676880aa577203495d88091016356c87686dd2aba378cb4e842d1fad5576404880d10164aec6ad822921da57dcaae52bb90124aec4068ced10154aee3f8967303fe02548b355bb9a4656ea8bdc80909ea45ea947d28f257558feb1f87049db353448ca5659a34659626f1c42b1bc53f8e6a28fe2a1870edc23590c29faf09b411495372a324aca6e0c26d1b8135f640782291af9497e69e928cacdf0bb4b3750f58bda202a85bc2b720ad538e9238e76ab3341dc50e95991c66538c85b54a98f7652a487590f4a81716ac7aa53b1a3464f049d8544d9656202c9db946ca87348c43b48748a4ab2c845999254a16b3eb485a555994ea4f345394c8b991a322c9fd54d19a363474a824c859a463494a824c83990632149fd546daa8a3eb4a535673901e1404b394d5b901e1f246ad5599ab3238a29a3c9ff1c514ec69d891a8a41b3c2433f55559c9a44ea95dd2bb2aa954a6a94880a9a6734dc699902aab830c04ae05633860a3fe2ae0c2ab29f134b6a718a68a9131dc4a4450898fa60fe48444d2f9a5e34b42b354f981da590aa01c29b28060c0417694f89fe73fccae055af900a13243ab84a12cce56ba876d0ed09fa58cc40590c1241943b6b1990ed101233b440550ed8ada58cc9b890ed24e24d1a876c1bd21da49c44025633882a58cc406880909ea579c66c87d3229a446c1149371248e51b427a94d12ab24e0c6979438a8db38f4a9b8f9d04061b8440591610ee234e46d48d8d1b0a1894a36880b0b860a6ca2691710fda594c95c8e98a8db4fd4a7491c5286a51b43a98dd7100a502c07492251b5a497ca578df303863f5c9335633901a58cc9b8880d1db213fc27e880b0ee23cac95a5633a6e208a4b1981bd26e203541a295e7248e5344a3a9559100a34bc07e8ff925225944a578ed723b60c8ab19d3f519b206f411495371c7a080c40587712c6620149dc87ed2572594c92b53b98452491c9dc4d4f8536353a8b1c80f0f8e458a9b8c41526e13f5e237844b08a2588c3f4876f1fad4dc69b8880928c233b440554c199b252529b8d37128c2202ca609459241a4334a095459a8c24dc4a2c8cd9037a44c440280fb26b95166a2c81bd19b203a49ae5459a6e2202c3b885dd100a1d7426487449fff491c6eb8ffe9cf3546c5b35461a8c2202c9b8841b2bce39e43b8945926e249c473c54599012432487c5461a8c2203c28087a90f8e516288dc8090fa6446aa30c80d0452202c9b894cf28c2579c9238e790eaa03b47b984f50a022024a2593591caa51cc7fb82b5056e0b841738fcb290a3b74134826f05064f5c7824f73a6e2202c4068f7326e208a4a6795e70ada0a8419890f31bbd3dce7b991389fef13d440481c70452491c7fb95d7067a4f646eb91ef26ea45a417194849cab1dc43aa85c31a3a34846b5849f1caa3994a6e5139a6e21d549ac94cf1cf203b42ee87710b86579c923913905c21b74abb90f7219251ca89cc229227143de690922929b93dcea678f7324e6385272acd6b1caa43dab39c7ed2ce545ee8bd8ed4a3df491c6eb91eea1e71fb420a92731c2a) (ReplayFast.packedGroup 6 0x38bca2492a12575386670c906316424e32b0cd6192189349668f8d252b21390e83b8e43100d3b965fb8ee49f1b2fdc7c64f9597ee3e527d2cbf51f494a865fa8f8ca12f2f5c5f150bf97aa42fab0bcb212c2d38265fe8e08a51f2ff494750a997fa42a2838cbfd20e1559eab39096a60b4c1484b4edb9db6425a849d30521254256ab390949f5f4c1484a4e2d9c5a3ebaa8dd51b254148eea8d8b68a9df53bc5b45447a88e48eaa12d425100d3e262358f889cd7114c7354ff384ea3fcaa30d461101d567eacf952c9fbb1f7c7ee51b18fa646c2a8ec7ed23813f567ea880e9d071f1c74151b998f246e2973c75b25cd320663d8c809f7f0c147df4ec58c6e0fec36e87cb26b238d4ab0952d22fa37548c191b507723a92719ce1f142a38cc762951d100d5316937880b082a5a741dc83fb0b124bb488c880d263e13d48618cd90ada0f9c36e90c10f763e4ca628e1528e6393424c87e10b6e16ac9a585151eaa08dc98a9671237a4d9c80a4dcf949625ec83b898f243a387c7188a151c663b147d78807101641eca5994d51512430c6e754d5a10a5672a59d4fb296656726e7cdcf190e4684a4c94d4aa3b54747c39208a3031d5c8609180a8eb1e8c3df87a0acc30cd4aab55afaaae4fd419895aea47748ec6d28da907e659827eec6c30ea63f72b41c5ff0bfa10f26d1c4cf099a10846d18da52d0636c489294749b4736b41fc864b0a12368c6ed8e74acff17dc40686bf26320f74b3f5269a4d220328c0c7cb1b4a460424b9596a4ef18dc3d387ed24ed44663f49118ac8703ccb21523d9c8a48f49b64d81901e1e8c3df8f98a2674304899558f92f627fc837958e9e8b20141d48f44a84b20240de80d528495966595965910154f560768cd927a950966dc94250f8e0ff46c050b199b253927b9cf73216147ee31b87a713fe20144bd906f2a0e289c51491fb2782468c2798d4922921b1474655d7a386201a700c4fb0a5a380289cd2f121824e72879c80f0f964bc474c96289e0b07f4aef5659acb242d29acc80701d2069436e91bb26b2540a9ebc0a11bf54906525880712f641dc50a8e4314a6263c72f92409dbb43048075629901e13ecb145107a20e2012978c8050af64bc290fc757243d539632986491c7944be1d2912e9c3f387c4035313900a03a49898135017a53946d1803d23713f2ea818da89fef0ea476652f189964bc274fc57b075a1b0474f51198db6446272ac7d3211d35366a6880e9c4312a43e995318e4a1dc48e25433a8664fe2a35c805100e468450a8a01151254b4a35515987de45628add15b2a6141a64bd898f243a41a27feca15100e48747fe5241a4824684710535988324e12a25cfb322f13fee0668ffa9dbf203c3e387a70c6e3b7a7b9cc8b190a44d2b24ce2d14d14e5e3279396a41703f4074920aac1f36f4b079648a2b30f842349158a36313d429684a92361531e4068f9b298d515e1f09456a263405c40351b3838648e40ca5517901213ec3e495172365504e20c8e7e9bbb17746ee50179b9641f2a63d4c7202d516620c841522e54fc64028de72415385670a93f0a7cb17749f24e9f87b63a7a905d20b100951868698df8a10743145e85649a1765922aa1d54321053fee0618ffaa75b06940748d26a5ff1dc487c508f8e4a423a81cd5611dd94b062548807242620228b6d26f101934ee4ff8a4b100e41a48e1898e9f03292c4ff8a5f20d220244028f811a754b7696e916c9bdf37bc960903925fe4eb281cd2c1191640e29cdc4972735495e38f87211bb24c029dcc233046a48e483e4cf3899233ca8d5cda51e5646aa679c75b0fc23daa8f6c75d23d9592e3709170a97b50f4a5e4ffd92f6263c72f8ffcac330cccb0c964a9a3334646794ff1a5f63fc28edc4150ae2466a82fc1dd0546417ab2fcd6b218e3cac6c153a7837a4e9a738ce711f354e9671f826d04cd46360aa819aa1df379c877539b898a4e6a851c6dd0c9e428aab1c6511d4d3c1e40681e31e0d3f5628986511fa9563e525880914c23bf4ac7943eaac303a471a95611baa558aa50c4152941540e2359502a9431624a504e7b9cf612ac8ce54d5a0ee292c83c89ff1c52464cabf921d241132a640480d5037a0d14654506b8c921f2c71c4e21949627fc7148a53100a482471093f920d6292ca6a93f9231a4ec2b0cc3172c324e9411a92fb2cbd3b666418ed8a26710542678e151d5644ca703c4cf1c0d567eacf94949b9f292c6e74e3b901e38ec801952e9b9f54746e74ed7ab8a4bfaa3ad0db1b454ad683c907a9bc732b46d34f0784da3c1a735c4551cd63d727c4d5911e813a063f58e811f115576993919aa0db25ec4c7906c9ab725ec8378e5f285e27fa72fc97b1cbd49a69348da89f632cac40594fb284251b4aa293f92ab237da6e7d57f1b9e3ec292ad25516cd44ce1ee9132a74f040c05181949faf10647eb54b597ea52d2836d21d20d9533685c94cd274d55ce5eb93a6a20f3f3c883849d2d4d42d6595880b216a41b2a2bc46928ad37ae0d28dea9fdb02840519508ab5707fca9b50399bde320c97f90389e0f20341158f069a9b1fb47a4567b97ea2f545f194b4a9230fd4a4854b5a50652d2954d2a90b4a59eaa04d2392381487e6f38f6aa6fb4df404a921eab4344940f184a10f525682b26c80f0c921facb2650ef8eae3daa757d0731d5d)) (q (ReplayFast.packedGroup 6 0x3b048f291630b861dc440481bd01aa39b42818e969cdb203c3d487c7037a40147ed864f1d32379c6d78e6d230a577c784904b1d160b4c7af56679ebe3a2aa5fc7c71ad65a04a5f4e979e563aeca3883fd248e41146f950cfa19e202c36e8e96a19f03a413681bd219e04340cd52179012201ca9688049a7b44bc40787a91a7a1d5c90b96670f8e202c89c88092a5a201a89cd139297f170c3b884a10eae4adcad0857b04da3b0436e8d191fc636a41f88e5d1d161a8c8024e9781d206f49598f050336491c0858e969a7b2024403952d10093f8e1db8fe31a7a1ce430d4ecfab5a3b3a897d12f297e4adc114826d261e2024403880b0ee2170c36e90ef1a9e5a6c6b5871b26ce202c3b88d4f04520cc42e1969b0e3635ac0f1826d0dba15ec3c990e1200e3cc48808e8908321a741d4929ca6cf35f47f682a926ce4054abb8d8d1b5247ac1fe8e3aa1df4adc40586dd0b861dc4595912f10122e5458b880714c22a244bd907717a23c54877925b101254b4403525b93fe38a4919925b29f64ca4a108b732aca080c0fe95771eca43ec50a80fd013e3d544c78be1243a56648d295671ae2320c98291951cd555965b98b2b151225ec83b8e29246653eca10925b26523c545e8880b256e08a4136930f10122e545308cf727ae263ca30921d2c9255945f091a52ace320ca68919521264b6ca3b930722f228546b851eba6d619fc3519006a1df44bc250875710161b742e187710af652fc40388090f8e1e143c992172a5a461c8b8873924bd44be40488052a5a201aa25d07128ee2d8ca2593069a33346490f54bfa56e09b458b880b0ee252fc8979365040617aca878ec121dd44be95b822904da202c36e8b2b261e20245ca880714c22a244bd907717a23c54b1c8a15040617ac7ac8e4319ee4f5c90f84192466496c4c78ec129f64874acc946126522f845b995671682534464286071f5251446b554bf9012201ca9688049cd74b6c7354f2d8d8247547964f73a57638ba6b8ca61101235c47b98fac9c130a6c6fc4eaf9ad645c2798c80b1a9e1e4c9ef86dd1ad645c2a87c80f04523fb412f52c59db6572ca538b83170a4b14a878f30a5072f4478a92832a963aba987c201261d39e67c88e789ce320341f38f231ce23822ae7c4172b9d4ade95b880d297e1afc20b912f23d6203440394bf256e0f9c35f8417259e11bc2368e732a3615ec8948ecb2a9a18cc748943d2bb24b9c6a3937b0fce531c3b487511b42126c27387291be236fcb44825b04aa43fc895880a9a8f2034a5f86bf082e457c6a351eb901247acb0492e4aa9b1b5431983e70d7e105c967951b1f125534907537b837a4dea765c7bb258d39ce973880f0f5a18fc3f58e7326ca3b2c7cc53dd81d206f4a904faf9f663eba95bd4bf101a18cc40594bf100a201c40692b719da202295bc80d10164adc3f387df0dae17b407486bf07ce4f7490882592d424c9c7c7846f2bee54a42e194c7089619f46cc8d972d3657aaa5fc80b0b862034a5f87d3244552fea5f880d10161b749ce880f0b861dc42bd880707ce20240de94632a9a42441fe83f107ee56246b58dfd1b064ab479584951ac61eec7245463965652fc40695d9162e2a244bd8a151c8641dc91994fb284238c483d94d514c22024a3189ff20de4e7440585c31f662e545b08bd12b9a1eec3ab84a1253e1c1469592db25520fc48488b732bda39aaaa6c809037a1f54b4d8233046a48e47f8819b019e5532735d179260e51da954c7bb0af64aa496384112a35518e40585c3101a518c3e99222a8c7201ca968808a73b52fc406880721c2458e8b185031016141479586370f8e170c3b883e723ca51c49ce946321223be4735844b0cbe4b3aac6c7712b1943863e386371016170c3b88ec123ca1b74af490e123ba38049728f2b2356591a870c6371016170c3e395e90dba1dc42bd83e7101206f484883fd2b1235ac97490e122e2375ca8d83a904063c4ab23d6471b513c4e78984191fd23a42a5fd4bf101a1f4c40585c324453b168608ec4a97f201c402952d101156d68ee95cd0f7656d47ae94bf2a365642942cbd11e2a4a12876d50d214a3c54876534997a242fa907d20f26915636370964b278e3caa704c4a12d4d3a3e35f841d1d1e571a92acb2b24a93abe85492a11d5d541683990b92a09409e7959026a50b4a0caa590eda1524a84876537ba6f609548a1547797a23c54a3b537b85ea48440749511021a4474782937aaa0b42f4ab992a0a8ab322c6429454a71b0ff4ac4c809037a5622ab3d421234a35c4ab3906325b62d8c8508fb32719546e2bd919aa0c7537c98a954320c54c0e1a292992a6e4f5c9814fad9ae23eb4a8d523ba9de3eb491d5559a0e24284a1f928f14e629d4aac8e2f0a9254149425071ac2e51b498a92db21424a3c71792bb25425124983954329be3eb473c51e9868a06f494c8e3505660ac440292fb223a1d5ca9b820323d13f763db8fdcab2315ec25095909a5b387c6964f8da12e3e348388e2f1c123c545f9518388c2460c3c587950e0a5634aee5183a3064a4c7a087891b1148268388e091c5d57263ee95c89f0f3864a6f567197e63e5298acb7326094a16a6f92bb2a864a127aacdf90566577a831d2db20c551de8509476a0c7428483152c98b124b22942d28525415646b338f68a71b45e4831d28f260e) (ReplayFast.packedGroup 6 0x20148b09529248e3f1aaffd31f256e201cafb93712bfe5934a62931f256e202c40395f70bda45843b8952926e2491c98f964d256e3364b195161a56e4c7c210880d0d7e458298fd2b7263e59ca97cc26d03c64be46be5161901a458445a880d0f7652c41f3856d1f924b848948ce928163d0423794a921d635dc8409230a2c352c440683e70ada3f24970912919d23c8c23794a90d1e48c28dbcbe11cd556665309599101139ae5e88d2b1cd55176a2e91b6a63f4adc2b68cd9100e4c7c11495371f3a080c40586e10ee2170cabb902322c255c492393712bce58cc27a87d3223250b40e182830502446c3b88229100e336464893f521f6201407496510fda594cb3c511ba2364534b258f671b52477c6c6862507f23fe46888d131a5e513c3f09557295e45ec193832d1bae570cad74ff98fa608a42b6871d1bae12ac74c94af1ff256baa16c7d30dc2499c1fd91b123be3d0298fc80d263e33b44055633900e20240de80d521f62014b198fc6a63f4c7c3b8880aa63f201c95b8cd9263e202487d949510094c7e98f87711015532e8648804a63f4adc403880b101a4c7c20a820307ce336479594cb285a18ec45a8fe91f923d04a05c80d0f76502aa16d4cb0dba170c40481bd101a0f9c2b694eb285a105469a846b1a7e1112a16ce4d1b521a1489d83fd2b124dc4a1694069a7f34fc8084ca9a82e40ec11a823325c648e49ed52b7a56e1dc440552b7a56e32a4a9192ab100a477498c92f125224b942e087d310161b4c7109170aa47201c86495229f5b2cac40594e11f59548e95b8ca92556548c8ee93192c12379c9c58f64aa4732a495b86d507f62014a9188070d62105c92b93dd22a1495e4028dd51c69548e65492b72556588eb0483fb0daa1f4c20b880b2bee1dc42f685c32c4647fca91916128561d4c8e28d9124ad41c65b19070a56f32a495b8d61100a47748794d619ac2027cb368806a56f358495b8cf70406202c3b89629013e450c0e18806ac532014898d1311ec935866548d611eeb202c36e85c30ee2479440784fb0fa63dd4b1487e30fba3a646e384ab0e7247147b895770e3e1c8487595011bb21a5c8ac4d61a56e3584114826d261e32a440585c30dba3f5c8f5962f04da08a440585c30dba47ac3b883fb0fa63b04b2f8d4f2a2e33b433f8da90d3a401ab17d62f2af636b4a84557b9016170c3b887d32cbf597c40551eb87f61f4c8f5562f866208a4aab562589421d5c2bd83fb0fa63b04b12962f2af64d5c3928f4125ca379c9268d31240535866b08ca910161dc436e8e2128c22c5c2ee8e6125460f842fe91c6a8c32a244bd9077131e487470f8e3128c24ef4a7d8d6119524794ada8b631f6a202c4038a151cbe297c69693f9289a2cac9db907b29aa4adc36e8fd70af61d5c250957b251a4c546548d610af61d5c25092b710161b747eb957b24dd4c568d289ff172a2f4498a92db151232a47da921d12f6263cb2493f920ee387c7188e2d29f628543b88f150fa62f8477690632ab236d464591a929a551866548d610af61d5c25092b7045209b440586dd1fae55ec40385c30ee2477498783fb28c23b3c07e87250e465a3c7a0841108c25984a78528d995235842bd875709424adc40586dd1fae55ec40387710fa640e2abdc4fb0f5255ec9464d61900a4adc65487d310161dc436e88071fae40e495b8ca910161b747eb88070ee2479440283fb0fa63aec6e38d61238a1c8ca96915aa8c3201c771841901425184a7890f8a07349bc81c4fd7876e3f5ca814d739a9e35ca6a8c7550d82179440595290bf617fc30f8d5127d532a6654920b100e202495b94571d3e3c2cb2691d529164fc2a2bcca924163c2c404964d100e4adc40291d581d2105c8ea86c1037a09b4114819b1dc64c9c7f694571e5a1d54875889327d658fc30095faa417482c4078ca92bb23b0440591e50ee2170c2ee91ed1c8213146f385fb1d323fd2aecc809100e54b4402520ba56e32a490595d9256e08a4404920b06625a6c6a781e304da32a440381bd01d248448a19511264e1064782947b04ca515c370880b0ee235ac8b555d9900a09b411495d926f237348e385f90bfa4a8a905d2b7045220246548807037a482c771819b08324c9ca2b8e0909424082704c807101206f471a8804a0431d5440595e10ee2170c1db90eb1d9d44be70c9070a6cb17b49b24ca999524adc897964d1012202c81096211c1235ca9b2c77126c935ce40585c30da617b43b882292d363abc3589364995344bc40590210af61b4c3b885c30bda55dc404964d256e1d5c2509639082e08a43548ecf225243aa810c809100e06f471a88049f8f20240de80e91f8e408406a8ca91ae63bc47fc8f5321a20b147e65651aca237e28cfc7c70c6e546c8cf512fa25e203c403880b0dba3b048f292b71012170c3b887c7242e089c1158ff11a7a202406a9239037a3a5c7f84d3d9b5e52fa90bd12f100e485c69e92b71012433c8b14e979b5e3a5aa5fc80b1d323cac7574e9790161b748f287711d2d458e403880f22c6202c36e91e50ee220240de94bf01aa3f8c10192b31eca491c07e84c51be63a6482283fd1d653f8e407880b100e458ca5f857b0dba1d5c25087710b863b0468c8fe3256e09b40f18809037a4f5c73680fd24725a1482e904b094e0b4c8028f092ccd39b640586dd101e)))) (q (q (q (ReplayFast.packedGroup 6 0x387c8aa957f27461d5c5ca8f15256a2caca6a93b70ae21054a6787e90fc253a4a398b17040616147fe93c32a8e559c5e881e325f2586a9dbc97b20ee4adc52592b520f240dc4048efd14c2263c90e8e1f22aa55fca6a8b2b0ee2372c77c926f17c22dcc9d1826d172a201c78a8a892a5a4fe44ff93b720d250fc7d694e1260a543c5e892db2895543ea878fed19ad3be640586dd27463c5c2e18771100e2024b2987ed2a5a1e4c3f1878d0eae19f477c83fd07ee5624a5f965d2a66131424b8721076e3f946c89010aca74e8c403965310163e8e3ab8fa3202e3daab29d6531bba202ab29cb171016594c95b88091dfa25ec83b8a4b20f240dc5308efb22aa55fc95a908527463ff4aa3932b1b9608a419a826d172a201c78a8fa31a3258e436e8a8923d20fdc1018f4b2a1e50fc5f0947917a23e44838565390164e8c68c8f171a2a345c8ce52b9901e1fb43e38fd50ee24ae4a74965323ea3a64a9286f524c14e8e404880524e2201a6e5cdcb101e4e8c40695cb0d8e16b43d38f1f100a202c3b88f5b2312379a9d1cdcb101a201c4048edf2a59372eae58dcb299e202a6e5c80b2b96202440381bd1c6a20141d6880d0d8e1d543b88f5b0bba3c5c6e593a3098a557c0cd84190146028430f861d264e4cf46d490eb2d06384c24e8ead07ba0ccc97193d9242a40eaae5c80d2b965454902880aaa2b5454ae58805101a202c20b875710121afc40387710bda587c8729621281e508c3ef87e71bce36b4ae383dd1e32334412c80a32a5e3d5aa8ac8092a5a201aae5d5cb162e2034a8a8edf1012201c0e38b95151254b404f8b6112f641dc95b8a4b20f240dca7d88091dfa29844ff8e2922aa4fe4a538b73101a3ecc8bc92b5210e4ca469593071ba2203c31b8805100e3c544058b2b0ee2170c87d94cd256e203440295c9100e292c50a91fb1019533673c8b771b7a45d487690a917c238bc06a9073299a2d046458c830c0a596aa66d2a129865332a8ac80d2b963b7c58b897b20ee4adc5259079206e4ad484388091dfa29844c7921d1c3e4554abf9329101a572c40787a7172a2d844038f15151254b49fc89ff294e5454834943f1f2239e47d78fb30c6e1f1c779934b260e374483690bb1b7a45d48549504a0db4adc4048efd14c2292c4ff8805162e202c2e195e92b7e28548365659a56e202477e8a61149627fc402921d131e25ec50a9658ab972c5cae5953b268e356a77dc97b142a390a9a3c97b20ee4adc5259079206e4ad48438a6110123bf440393472652071c4068fb316c2202c59587710b86508477d8cf32a8a2d046458c831e364ab41fe806727f63c74ad694790e4e18147fd939129d13bee3b8897b20ee4adc5259079206e4ad48438a6110123bf440393472652071c5ca8b61101a4694a538efb29be2d046458c831e362dcc91b92ad17c20ff40338e6b27f63c74a3c95ad0c0a494a77dcb6112f64adc5309077149641e481b88091dfa201c9a394a7256a421c9949421101a46947d78b951e2a3bcc5b993071df533ce4068b73256e43042e187711f6620245ca8b61100e3bf45308a4b19e625ec50a8e4299e745549fc90c9013e201487d84c90ae23a843ab8cf3040617c43f48565283e3504654875709922024403959b218a0ff491e84971dd21c447ab4ca997c233947358e4d066632a4ad686f10de6444477b863b1fd132a66549417287a08dc7ef86fd0df63bda9a3ca4b2afe45548649346ab9754ec6ad8b172b953bee5bb8dd11df5572e5b0880d1f6625ec83b92b7149641e481b92b5210e202477e8a61243a263c70f91552afe4ca45b995cb16562e5478a9083101253044035083900a27fc8349547294e46948bc93071ba2420c6de8b7729be39e46458c85226a2854833553b9ab62034a9d85130a221fb440591332c79356e40492b712f641dc5259079206e4ad458b908716c220344038efd14c23c54544952d037a53ec4ff93291c5245549fc94a7142a356c7d98d2b251e201c404952d100a1d5c0de880d2b9218dc3e38f8d29764ee404f80fd1f3a4a9c370880b0ee2170c7338f6b220244c41fe87e30d1e1a2c10195891fd25974a99911128ba3c3c9dd4f8d8f8e203431b8b61162e25ec83b92b7149641e481b92b5210e2a24a7d932910123bf453088072a5a27fc714915527f2529c7d98d2b142a20145ca8f15131e563c73c8ef3260e37445b98b771b7a45d47c690bd2172202c83685c30dba57a4ad1528fa51e39e4a1f95071ffa4b4c9dc809f03323e741418281015a3b5a947c809172a3bcc9838dd116e62ddc6de9175251e38bc95d92a12a1a552c5f0961917a13e36ab992a11f1a48245f08bf32c324d22acfc80b23ca43048ce4efb9b7a420e8ba928f1c5e4aec950950d2a96420c5f055059c5e2dcca82531faa862ddc983960f25094ce668d9338a56f4adc98f87f11df6567c9558c912632576c26794290df247fc40555dba56e4c7c3f8959f0ada576aacfd2b7263e1fc4acf88051d421dbca3384c91f76202477d856d1fba59346b986af0d4e39c2acfc8091df6567c40351b1a556324498c87f12d1a46c470a8f410c8e4afa77dc807256e4c7c3f8856d101657dc3b885ed0da6170c77d8d0f2bce4ae4abb92912bfe13d49c18e2120a6443437a86f71ed157fe98f964d256e202c2f688072bee4dc4aff8fbf2b16) (ReplayFast.packedGroup 6 0x27cb368806a207440c9cb9277101e4e6cb045103a4ee440c5f090d31d024e5c9648ce122d93a0693b8e8121a749dc869939722062f84878926f2d1e2032869d39722062f84869926f101a33b440550d3a4ee1d5c9cb83fb0fa6440c5f090d324ee346440550d3901a08a4136953726064f5c132930f0832434c3709299100e0b5416682d321be48e497d923f209237248c18dd51be64634923963b08c644947645277a72e0fec3e9880524ee203cab481a51aea4d7c20b86d52bc619243f59333240e3604a1c86b89aeb202c4bd9077256e292c83c898f243a387c8c992772ad22a24a7d8d75272e51acb0b8e211bee4ad46fa932b2cfa411c5b19545212a2014403952d101a09b41fd86dd0b8639743b88b95101e1f4cb04925509561434aa191c520624c1c3918dd116e63a2c5bb8d591b7a36a4a8193e11fa61bc49415047a4ee203c9cb9309208e1434a49c80b23ca43046d2527790161b742e193971c421dc4403880507f61f4c93b8ced257a19fc406822d066a410413684152186524c7848db924fa401402d805903b64c4c6d35277901649dc762880caadf1054ab75103a72e440c915880f27365826407939707f6202c8f286dd1d7548ae881939724564b24b048cd92a6d58269159103101a5a3e9cb90fd09921d5ca00968e9e2f1d5c9cb8f17281e131494892bca457440c9158e8119c22034937880b272e58243e987710b863c5c844948e99c34e5c7c48e2110153e2620b86bf267a4e5c69288070daa36a47c48ce12702466c9268dd5264e34dc71a819b22be03f48fe96a723c13a0620b8757272e0fec3e9939b0fd61924740880d066a09b4114960920d6429c8b2850f1dea376cb1d937924fa44940f0824d2b264992915d2b7243a2a245ca922b1c4a54dc93784191fda201c50a924116e64d645b18e6b24de4e5c71a8dd525fe202a735c80b12f641dc95b8a4b20f2263c90e8e1f232653ec95a8df526564e5c3b88e210b8643e4a78967d1f0239acb0b946ca6b34e5c676880a9c4b20349cb8ced101548ae881922b04da08a41329027101548ae406922b1015409e370939727360fec78b8ebaa207440cab49103101e20149cb83fb034a409c9af84170daa578c3f58649266638946c094390d71409e40592b7100a409c88188072a5a297c4bd9077149641e44c7921d1c3e464c54494fb140235d4a359617234228549eb8b95256a37d4995826d101e4e5c1fd87d31c42170c36e93591bee59f472e969516c651b45b98e8b212a45e47849307200a374487681db1b7a4c4c5bb94991f0d55a6407939707f6162420a94b1249e55a43f6850b25da194432787a31c0e33349ad5439900e1aec074819b1baa1184236943927d95a5631b969522f9440e4059027100a4e5c3e987711d8a41042c4841524de4bfa820c80726b240e2762c26d1d8a4e5c4038229066a41043f68589082a5a7497f80e9248e336488191b927be54dc6d19654a0834e5c40386dd0ee20fec3e981a526b24104ab08e35083243acad88eb3238a0ee47734ec599da4e5aa56d3971c421b74a565277a72e49dc4058ec5100d409e406939719da202a915d3972736411c78b8da52456409a964c7f1259134669cb90471a323c5c9cb87932736411c8138da4ad4f125cb535397a72e372c40787eb1c16587c4054e0ba72e372c705947f279e4c6495c880a9c172014404952d100d53be5b994ef2a862ddc7054dcb90124e5c40586d7100e372cac592711009372e40585c3272e17b43b88dcb1012201ca96880526ca5144b1086b124de3aba9cbcdcb10124e5c82c9653101e4e8c403880b2282027c64091b2a72f202c9d18f170ee2594c40793971b964e8cb298807256e202440791412a5a3c5c68b87e320d21b742e1880f0f8e1d5c3d393090c6e567c88084c5092e358c34586630d1e1c24a98939ea0d32d8c5448efd14c2292c4ff9069287e25ec83b9079206e263c90e8e1f22aa55fc9fc96171f5a2caca7092b5210a4cac5b993050fba1d5c5ca8f15162e4c7ca618dcb256e4c7c19d9653101e4e8c8a08a8910123bf45308a4b100e54b44ff9069287e25ec83b9079206e263c90e8e1f22aa55fc9fc96171f5a2caca7092b5210a4cac5b99305037a2e546458c8329a23c6c8ca9179260e37447f392b710123bf45308a4b13fe41a4a1f897b131e487470f915527f22caca7096589fcf2ddc6de90ed17c203547f3833f069237baa61d4c32476550c5bb93072c1e3744876917517c242a491f8e2f20e64a84ab98f0721723fc485e8db117062e148ce86a10d32131424b8fe5220d345e68c8d151a2e46729cbd3971eb613148ce531f962e4adcb29880f2746450454488091dfa298452588072a5a27fc834943f12f641dc83c9037131e487470f91552afe4fe4b0b8fad1656538495a908526562dcc9828b9517a24b6c98f92b72ca6203c9d191411512202477e8a611496201ca9689ff20d250fc4bd907720f240dc4c7921d1c3e4554abf93f92c2e3eb459594e1256a42149958b73260a2e545e892db190653448ca9179260e4a146de965916ed4c7ea61923b263d5966b2c923aaca74e8c3ab8dcb2ca633dc40582030ee253a4898565390164adc4048dcb066a594c77c85c304523ae43b895ad0e421f5493795131ad63d045f08b731dfa25ec83b8a4b20f240dc530898f243a)) (q (ReplayFast.packedGroup 6 0x58247c995c1100a537c40691e52b6a537c406926d2c123e4c15580fb1a4e057494a55b5901259bcada4f93a9be20343dd83e70ada202c2e1877121823e4c9d693709f2720243e98f9329124464a028d9d1aae3cd480f86ed25863c629b8d4df101a202c86087710f764dc41f396092c9a15b40ff880525e212842648757282a145472493991a823394a1e93ef0a5e4ce48288d551012071c6d28f2f255a36bca42806925f94ce636e9338a9bf5824b268cd92b55593620b964d100e202c369960929be203431986bf03fe0f9c2e18f230d2203ecafe82ab2392444c2f68771272655dca5455fdac12201cafe80fb10164b843b893ff2a4237540de90f910114b86afe94df101a0f9c31986bf1e461a4440588050af64b848758e4d214e201cb049213037a052c92450a79caa2022924c80b0b8639543b893a0abfb537c40692051015537e20b880729be202c3699609034a57f471a93ff24263754ad8880907f60ee43e991f7095212ac9249291214d57f6a6f960919b24eb4afe8809038646c2a6fc4172c9a537c955880b2c120a84b0a8e830da6170c93c83fd235a202cb048807242606f40a58ed329da4ab28d6d1ad10114aae40592ab0d7e0f9c402857b25c21eecafc92c70c66170c3488d4b1d354aae402880b0da6170c2f6877125e255dc95595f7248e20142bd8d5129be582440380fb142a202c8b99213037a39dc0ac815b216e528ca76942aa947582407d833522e6484c0ad8159216e528c5f0814b037a2a244bd907713fe38a4718907b162e389c40585ed0b861b4c3b8957716c63c545e8906f100a2cac530923329f642345b99421258a4b6c85093a10e4a1c8c8758fcf253e3dfcb13917925ba4c1c4c794492b3246648d294d8a55720243e992ab23ba3884a2353a1a80e56b49d0542b8fa60cd436985c32c124b74a8183fb257a50ac326927d1caa3c22a51d4a304da39d488e52dda5ba026c15a9418a9bf2014ac5880aa34b2cac8d289ff100a537ca2a8c8b190a44d4a694fa98daa3ea27fbcd1f1fed4ce66909338ace31f541a28d6aa3332f4478a91989d7f3afc389537da6fa201ab4cc6cf2d3135e63248d789f4b337c40c5199a3323e94b388f72a8ab537ca2a8e78a65304ec6d3530d8c6e4c32769d60904523b4a846d08d2652322c64291351eed55e6b0481e32af14cc60d280f32661417eb04942701f6417a649cc932b0d439e79590e6a0bf577c82f9608a86753eca1950a5a14a425ab3dd50d17a23c54b3d5097a12e3b9471790731f2a3c545f94f898ae20ea46a08f1122113ec60de8e1719b25252a19d44d28663ec299ac3a926694ace96c8808ab4f58240ff82eb2b4d5826b0492b31f12080c9cb880b1c42503cb1c52b3900a4acc8648806a567202c9599609272e1f4c3b890890fd61fc478b9041100942269cb96092112588a959d6090daa3e249cb880d0d7e349431992b310160edc7109268ac1358247c4880b0ee2201c101913129d21d5c8648804a26344c4a6556099f12202c9cb8807040658249cb8f8910164adc71082030ee251c41db8fcf12f641dc5259079243a263c70f91931c66373c36e91e525460fec2e187d310ca08045ca9409101a2d8c19a822916e645c433f91df1e1255bc8d3900724b22a24abf93f91b5e513474c926f236d582640792b92c124e6c255850d100a54b407481a5267e37b2a04c80b19da4e5a7c4cf89101e4e5ca04880729b64e6c7c49608a81f22cc9cb87d30eae202c3b8940f0da6170c26584c5252245c299ac46b08893e267c4933528124e5c40394db0fa6587c6db9397256e1ac43548e39214e573c6e68d53198236a49938ff6ac3f502499a880729b6587c4054f89a66a50246db8f89100e536c21087f1101a1afc9cb8757099215c487e96931d423eec9968dd3263259fc2fa876f2b8e0f7474792cd1b26361c2c190989f133e2499a880d281236dc9cb880729b61f4c3199341038638d49cb907d013e1adc35680fd254e4eba9a0d4db101a4e5c31987d31b6e1d5c0e19397219241f404f80fd26824a9c35a86ab275f35049d74f89a66a50249cb88071f124b24a6d4f89900e203499a94091b6e3e24a6d50c387f61b74861920ca66b4cd47d18cd92a6d3e8e9cb880b19da203299ac80b0ee2201ca04939729b64cd4864907d1f4644c464081c3013e03f42f8880d254e170c36e9557278e1e4c8c05335a56e201ca048a8910161dc45ca9335240236dc9cb8f1512f641dc5259079131e487470f919329f652cc881833504da08a4a9b8265201a1064a818fed100e536c813880a9fdb49bc7c18fed17c250143ea8bd1295a36a481c85c3142a4904a7889ff2c6e297c7c08b63225d440e405939719da2032a04d40922064e5c40587710eae503c26284cb0bda1f4c94886d31c42170c8b85103a206201c8648804a813440ca04880f19ee2034b3687572812440c9cb880b100e462caab84c921fa5004b425557a182170c9cb87d3101e1dc43ab91c1013e070c07e92a7277244c436e85f12c6e4f1ca4796852aae57c424b8f432ba9462e8648806acdb201488190c9100d5026a0493972cda4e6c3ab87c9220618dc3d3918b2636027c9cb880b100e38842e1958d27723e7298dd3090a1e4c6aa04c80d2cda440c40588072282320664093d728114c6e405880726365a12b36d103100a) (ReplayFast.packedGroup 6 0x56f489d875f0ec63e6c2c28dbaa6bb028c40281a5237200c49ae811f1e8d5206405909f2b4e08d411b82332b5a2034b0485c30dba33b4a758809037a5164a40919b1fe206f43b896090e5a4eb439f8ce52aaa48b27f8d2131fe2415c0678157028e5a5c7a783fd2121427ead382371a4656b44069609100e1cd4ae0c80b0b865824ae088052cde0aac36e909f19da476c1db88092b1241f480894591a85569ead6880d2c12569c93d8d0905560d0481a88070f8e0d048bf86e11016170c73392232719342640395a724f634246838d051a06348cad6880d2c12080c8ab966b1b8a33640518419014238d40cd93e31e4a20149938e1d22be466c96383f11e02099440586e119f2399c81a4dc5ab4e49ec6818d052c12341c8ab87350e5a1cfc6e28f111a4656b440682031fd24d740ca880519ca476c775880b204a54fc6d486dd0c4a181c7b38f3f2ba24c8c84c55a79e22348cad6880d2c12080c40588070b861b743b895a705420aac15a82b723ca430497d8fe9292a1f4c73f95270822523aa4ac8091dc65254647d4b1100949ee403927b1a4656b440696090406323c79f8de11e22348cad6880d2c120aac15a82b725f6377cb0482b5056e4bec93d81a1268a3d644054ddfa216065c404969d101537863968de11bbe1f5440585c30dba1dc4b2b8cd919da51e440483fd037a484c72c81491d7d595e40585c3101a3fa4b2b9327034a0684402934504be33b468d8ff72229595e88592231011445688a8808991f56b440687a724f6348cb048203101649cc6478cd92cae3e7412f8cdd04e63a1a647d5ad101a348c93d880b0b8618dc1018c8f268a40b4b0495ad101a18dc3e3880b0b8657a43968203083250443d396092a5a417c90988052aba3af2a08d223101140b6771825f205a202293dd5ad101a49ec4048ced101549ee1948d232b5a2034b048203067a3d2c3d383230c6e0a8415a82b725f63fa493d88072c12504477193ad28b24c9c402919b258d3d2e194833d1e9554fe40686370f4e4e24a434f11ac1256b44068d230406027c7f4880720fa4324405880503864a9c788873b218217c4a9f8f3f2b9a3934795880d1e7e43f4a5888089e573cac72294f49e232014b0483a91e221cfc39695b91e55348eb0480fb100d346e68d8d22ab5b5824ad680fb100d56b6b0495ad056a0adc97d95ab0bda202aad6d609100e569c114826d10161b7494c9137066a40fca2882032b5a56c4b0496b1226d56c6ad8880b2c1244dc939933925320fc4114826d0dba170c19a94511b5e43d4add8f92a6733d7499c8d31233956c687583b721ea56ac1328cd90832323cad88fa52a42066c40293272336584499a4f938cfe4c3c7c94ebbac12202c36e8807253244dc1a295c123ca2024402939b1d75465e875871b19ca465aad6c80b0b861dc48e295ad1012479473d4cef99f2337c6778e87a2ae3a1a7fbcd1d1fed5ac6b5885ed10155ac6b58820319ee203439d93b4ad63201cb58880520fa1444289880b0ee2439a663ccc719e233ec40c4fd99fb2203a92ec80f24ba4c5a7ecc7cb1fb132860d38ca1193e4a2479380a6a0571624aad4e2b901a09c4715532982824ca27d2ccef19f23e92699c805075234cc8158d451cc553feb0488072b822014155909f8b8633b436e880929d6427c9634d23901a18cc35f8d219a42348c9344f3fac120a8479f553d901a3934a9e8d48992720240e396092a7243ac6d48c932b5a4d2c15b94feaa7320248758da92a724e8288acebd21d64452a58c757258615c43b885c3082a1b74a58912d267a44449639115ab5a4452b2bd65727555a7636e84150fa6540cb4e94a1211e3bb430490249f271a8c92c564dac12593440391c3082a3e4ab26d64d101a3e4c20c880b2c12105420986dd100e03ec0ca8ee31baa20248dd87d307f6547c8fb84ab0952362ab26d64d101e3e4c20c96091016170c20a86dd29ca46bc4049173100d59367c984192c9a56acb044f939016170cb048f931d82546ca8b93032165545e403966f2a2e42cc85b86dd19fe2022981d51b1d825934b0481ff1016170c98188090dba33faa8dcec12c123e4c0ff880b2a36201c82f880922a6547c36e957aaa37546c859964d1f2658240ff93d71d821eec40585c319ee0cd4ad5822928a2028c36e8f25262257ccaf4930d0cc61a3490c91cf233e375470b8804aa37201c85995172c123e4c40586dd1d82170c85b8cff1011545e4058f932c12201c8e186dd1d821eec2e187c70c6e4d2caf495171d821f1c40585c31f2618dcaf487bb2a5a2014a8d87571d79545e40495171f9542de07d9213274e3b8c0ac815d014242dc7289310a167203c76093090a061414a494ec1ac123b04859966f100d42ce40390b3101e3b04406964d2c123e4c0ff880b190203ec3b88f751012484ca9681bd29c64c9c402933928e21d5c250873f24bd42ce760964d2c1207fc406880b19ee4c0c9378229055642cc40486dd059a590cb1288049d83201c40596091f26203436e826d0b863b0440792e91eea375c40492132a5a06f40ad815d029620147a795a107fa39748144ec190165934b04880d03fe1b7407d93d704da170c19a95ab0452514405193110ee249cc76091e5291e52fc4048daf2426577c0ad8e749f273e4c407926d101a3e4c40785012c1242c46a64f93900e))) (q (q (ReplayFast.packedGroup 6 0x76cb2092f51942378a9b1c8050ae24d8c2648f6ca6c73aec04a822923c64df402e81a7277e09c419a9363038a06e466f8ebb26fa532404a822923c6459c02e81a7277e09c419a932510124d8c0e281b91f2e078494382eb04164bd46718f39198e33d475b93a92011337e1228cf519be3ce493192879d764df40d39675066a08a499288091f2e02549438035005e369c96b917721e24c42943d37d00ba09c40d3928725ea327c6f14f579eae1c0c8928e2a9d77201cb0481ff1d7653ac0508235101651446fd880d1cb253ac11a80a12c1207fca28825f237a37ec406880b1d763cfc6d68c7f18fa03eca4990c71012447496c8c8e9cb33964a4f5451901653ac11a80a118fa31dc75d960901f607fca28960901f6105c4058ebb29d608d479f80a118fe31f40ff909f1a663fa489b82ab1f621b743e98e7f211e53dc69291ce9f6320247d8911d29622012a28c80d066a09b481f945124de3e0c80193a524b2436c6778cab03c20bf499495f71ffe37f2a75cebb29d63cfc79295ab2c1203ec0ff909f1016170c36e877128e255dc923932f01464d7498790011d2a3fa43ab943d041a08247488d5f07ba0f8c1748edd21d60aac865532f9016170c84f86dd0ee255dca7595ab1d76582499786dd0b8633b4a3c880907e25aa2a75c23710164af440481bd2b561b742e194eb213e08ccb0480fb25461dc4a3895772b82491c8758eaf2936501c7418d7f1bae36a46f995cd05c220149ae91049e4b56ac79282590c66582407d880b257a20249028ee29e4b56ac35f960901f6105c75d909f1016170c89b82ab056a0adc79292fb26ba3a5499e919b21d649a4a2887710e3549a6b0480fb082e34cc74a919b0c661afc36a92691d763cfcae65269a4d254f4b4e8808a26f582407d880b0b8618cc35f86d5226e40d470e87711a361f54a389577248e3524875871d0e360c0491452698c661afc74a8ee3233620246929268ab573aecb0480fb03fe427c699880d04520cd413694512b5649bc9888dab01464d749878e952a321a949488ff71016170c69c8fa90e4a129c38a4fa99f5252f47665519aa3254a49874d39ad02202aa94c80b2a5257dc2e187711a7254ca75dd09f1d763a9432791fd24c22034892826d21b53a9675d80a11b5a31fc63e9609213e3a94404917325b220148848da51a220e949b9880a9b4b3aec6d68c7f18ee58240508ea5101245cc63e92d9100a03ec8859459046a07fc6d2940d092e3cf42ad85850b1a4ed44068f07066a09b480193d729ca436c92c83fd27563b84a3a91250d321e948874f3d9b5a58248b987ed1e793a9675d80a11b5a31fc63e87c72c1203ec1fd8e7f1d4a3aec0508d332c1203ec73f91b510153a967528da509563eac8b992d91cad46d61dc91b49d77202c75d880d0c6e34cc84883fb0f8e582407d85c30dba1a247108e4d2376504ca814ebba122202c75d864925793aee40586dd0b8609b411483fb2c12427c9878f250ee23aeca5c948d1c9556aeb048419082e56aa848c80b0ee2202c84896090dba170c40481bd0f8e03ec84f947124e65234abb94e3233a54cca438daf0c9218dc875880d07e20cd41368f92a12308a418a880d101620240de87c70b8642441fe8f5f2b1237fa699cd331016500c91a90eb0ee2521cad3880726d208cc11a8229046e34cc864880b2772500c91a90eb0b8620143ab84c90ee252246728c92a46b569c40393692772202c2e190c92c1208cc11a9235013e201474a8d33046e08a4ac281ff213e0f8c34892211a42202465186e120b639a41fe8d4b24ea4b54ac385652155500ead39369100e202c69982372b0a5824a0194fea19343244034d339a663e244034d33900a43244034f89ab4e58249b48233046a48d404f8e952b0a427c0ff90c927723e2465186e1099234ca7c4d5a72b0a4da49dc90c91016427c8fe8f890aca4b529b4d5a7213e56148fe960903fe027c7f493691f3a201c37080fb219241f40e18805254e3e847c485611a653e86ad3960926d2201c07d81c31f4206848648805013e3e7437081ff04be09cc40591d127a656147f48f3721fa20247a587a70c6e3acca9e938907fa1274ade95c5278a59da7a5d0fd10123cdc04f95a72b0a58249b481ff23a23e7412f8273100e03ec864907d038620149538fa10342202c2e186e11fd2427c7a58e592cd61dc496a92c3204615943f49247222256cc6f950fd9e6e569cb049369100e4324402809f03864a9c07d907d1016170c7ce86e103fe56147f4909f23fa43f43e9963728024dac8848da507fa36ac7bc83a51b9a3b0c96f916f1e4a5aac32e92c69e6f201c864875710094da6ad396092b0a202c40380fb240a41f29e9d5a72c1207fcac2809f1fd256ac136945127a618cc405880726d23cdc8c380fb219241f40e186650cc6199cabc90d5100a49ac95290eaab0b569cb04809f101a56ac405880701f6432483e958b1009569e40587712b4e202c403809f2b0a43244028f9709923d8c7b25585ab0a201aad3c233046a569c91c8806ab4f027c70d81c3100d427e403909f2b4e08dc69195ad101a582410194812cd2028c8e5935d2d3e202aa40d5a70466348cad6880d2c12520440282f1034a53e44058ce719da4acab4fce952c120a842e186dd19da53ac40481bd28b23b8c8cd90eb2d3e1dc4a9c94dd1ad2) (ReplayFast.packedGroup 6 0x35bca17534f9c665934525897b269e46bc4c796091fa2297a8d7d15529cb2854721534f9d764a2c4068e332c9a292c4bd89ff1c52455453095b79d76263cb0481ff04da027cadb934f29ca46ba719d64d149625ec90e8e32aa8f292c4048a611dfa551a913d213252d450676f90789db72d8c5b98edaaa8f4554aa350799016201c75d9079100a450494bd2972c1141e675d90792c12069c04a9227100d41e683c875527ca202a83cc807101a41e46e08ebb26fe582401c8d652b064f6c92e8e3eab073704b048ebb1aca203483c880b26fe560c95c85f10bd63aac7a452b99d76202c4068dc120f24dfc95c9583ac1235940d8805d04f600e40cd952d2b06375440492672146104c7535079ac1241e48668806a0f33aec40493c120f258246468dc10362203402e827b1aca490c63b8c7918f63224912912723723b1c64a8da7195a4064b0e5243901258240d8880d00ba09ec01c9243256220249218dc12c1241e475d8d651012202c0d8880d00ba09ec01c808f1ef60ff46538fd9101a58240478f7b07fa00e413d81b100ba37044058dd50156556c63e4fd9833a3f647a194652c0e40aa958c08f014d3226b0481b10072024c0535243ac1206c46e08ebb1aca490c7ec8095032d32360618c8d19123704b0481b12562202c75d914126fa53cc40352b1a5624344403537d901a370475d880b26fa20240619609036200e4403813125625824406805d04f6560c8518f5d012a4e127aecf5d2c1234546b2921e9ebb3d74a48900e9b8303a44034ec7901a07847638dc0aa8f551c6438fc0ab17202c2f6958b100a468495c558bab16578c73e914110124c94403558bac124684ac58804a38358248e080fb100d470675d8edf23824cc46f583a91a3e347475d8edf076e11acb27841923e6393c821564f9bd60edc75d8edf2c9e201a8e0d1c1100d37ae36e8deb1c9a3aec2e1930c9bd7582475d9331093a1c949458e5b1bd63aec76f8e5b2c12069496095309bd737ac9938771238a359c3ab873d1fc137aeb048ebb0e4a3b7c72d85c325821dc438e53319d763b7c72d9609100a069499892c12a614cc675d96091dbe593440293311c2e37546f584190dba52ac97b85c31cb657a40d280f305e24c2c8e796951b7216ac9a588091b9251029ead3d52a5931f663e8c7eab1f5934ac75465a8ca4e1c407545f9ade517a9bed37d1e655a561fd93c10b861b74a819694a6fb4df4b265079a6fa593283bd64d149625ec83b9078a54718dc407534ba696203a6b2cd65101d4f063e5880ea61b4c344075695ad2a203aa72d4e5101d4e6e9cd880eaa3b547440750a3a146203a8a0d141101d490e921880ea03340644075465a8ca203a9abd357101d489e913880ea35f46bc4074eef9dde203a74cce99101d3a2e745880ea34719444074d278f22203ab16c7dd101d48be3f1880e9d573aac4074dc99b92032491751a19d76201c8d0962d101203b40d28d26a343201c75d880f0c9254b440492bd101535963f69342990f3aec4078c870fda359494b8806a69720343d3934a9acb359464396090e7a1ccc39d91a1100a1d5c40585c3100e289c51484ed23464f043e387dd0fc61b7495195bf144e28a48d0880509da13cc75883f119a956feadf91971ede3614b3787a32869359675d880e99ab1b7475d880f0b863a2a8d0d1a1100d321e6438806a70f4e1c66a8d64990f321cb048095034e4684402956310125a1c40587571ed5558e4058ebb101e321c8d0880521461d5c7b5921f0996558ab06c649101d321e64391a1100a4f045148a272c1a04fc9698ebb101e194c32486370ca2193c40681ff207e38f413680a304ca1b8440585c31ec236bc9cd92fb1012076c0de90051e123e94745960b07e24ec2643cebb1016203c8d08805190e28a451392bd2c0a1f1c6c087a5230e56fcb4c96811e1a1b6ca1251878f8e170c36e918698ff31fc9a9567581f6349c9094ebb9d7659d4676880a9d773aec04a8807034e20248858f0301f2394c4058ebb100e4334402958b1f2d560e0d395829f2f3aec7cb8806aceb3aec9be81a7101a08a419a827100ba59d4715900925a233546d38db3006a4bd26d9cebb26fa069c4069675066a08a4138805d20124b447158cd51b4e02d42388db3269a3aec1388229012a34cc4058f5926c65a347cb8806a6c720249b18f97100d4d8e9b18ebb0fe2519c40390cd10094d3675d937d101a08a4715934d057e332c65b8271066a017480481a725a24d8c04a8d3322ce098c1018cf91f0642bc14490751bca3fcc80d904ea15f42bc6808e6f1c36438c8df880699f321c467c82b9215e42b415d4db39d764df40d3880d2cea0cd4114827100ba40249688e2b19aa369c05980b51b664efc67a80951a664a647c5880d1d764a64114833500ba11c49f38fb9100d3e2e131880b19f242bc1438f8b1c1a093c78493cd2ce2062a7dccebb26fa069c9df80951a663e5cb468809221605b47dc9238a6c74d8c40583b71a3e347436e8f2101f6201a790cebb034e02546999343270a3c829b1c80726c6203475d9325101233b4405536383fe3aec9be934d1b92201c7cb93631d764df40d3967500ba09c419a880701f6447c75d937d232234cc04a81a7100e03ec9c2932510123e5c20a822923c61b848e6934d1b9243ac3aa8f56a23f447c669803905e2)) (q (ReplayFast.packedGroup 5 0x40dc71988091dfa55fc8428a61243a396cb04897b101656746b596811e82484c40587711c864a2c4068807257a202472d96091faa562c9ea8cd9100a38f4a2f90e6a4272a2490991c32a5a4e9c69d8c8727f24c9c4c789ff287e51648b9944d216a386492a80a11db642ecaa1909d101a09b4b0481ff100e4af440482ed03c60ceca1395a928fa38fc6b6509d97a24274b3d8b63257a2984b268a4b10123bf450a921d190e25ec85a880b0ee2170c72d9355172a17b475d8d79101d59eeb3d94ef1db23b429c7c807257a20240de88072c12202c0ff938f22262f443b891e52c9a292c83b907f257a40dc71988091dfa55fc842959d01aa0c04721928b16c62854530921d1e2a25ec7cf8c9729c651c4af095f70bd61cfc3968b17172a575cb048e432516203472d8eab20ca336471e55d79512484caeb952d190e4fe4a199327131e27fc7a2958f216a495476d919521764d54aa192db1da2552ca5a90bf217a2dcc85c538f900e03ecb044e43a57a2024b0487330e76390c9c7924728e1390eb0487331c861cec6938e5b101651c42e186dd076e54ca721d64d149641dc83f92bd206e38cc4048efd2afe42144bd8a151c86201cb049675034a27fc8379547265606f407d8c8726122d8c530921d101651342e186dd1db635bc544950724aa550c91787332bc61ceca8e873d2c5a55dc8118b95131e441ca719307216a2f848f893552a1a429485e8b732171450675d9140ab173aecac54e5b9d76396a6b7cebb1add4a8e75d92a2a7833aec9e050e79d76439c40750a59d764292b3dcebb2cf5547675d951c9fab3aec7ea54b59d7652d2927cebb249d578e75d95e2a5173aec945545f9d76517a984cebb26114dfe75d937e9fb73aec7ed4eab9d763aaab06cebb2c1939f675d8e7ca6173aec9854d279d76349ab16cebb2c5948be75d922e9a774af44048a61243a5934b04897b1a764f5440352bd90163aec95e91a307f6396c36e9357236a4d3c8e0880d0b863974b0481ff1c7a4cec40391c905e220149cd900ea36b4d3c8e0880d0dba0fec2e18e5d236a3aec8e0880d269e1b741fd85c31cba09b4745900503b64af48d18e5b26ae5824980934f2382203413686dd07f6170c72e960903fe5212980d3011baa162471e8e1725f620146d7900ea36b58240528e3ca6033aec98091b51dde3a62745cebb0b861b741fd8e8b100e39549a791c1101a397472d960921863c248e18e3d014a540a9a7cebb2c1a4af44054e339d7638cc4c7964d149658244bd934f13fe38a48aa8a61190e535c8378a13238656dc76f880ca69f3aec9a78e33131e5934525942f12f65392a17d15514be) (ReplayFast.packedGroup 2 0x403938f249e4c94927938f2282069c913524fa49e41e440493c126fe39f49858fda9cfb202473e924f252e201a927c807271e20249bf924f01f64d0a9bfd37f254620329bfd37f254641e29bfd38f012a4dfcb068e3ca71f4e3c5f08e4325162d8c50a88072c9a292c83b907f257a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40080000000004000a000000004000000084060000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40080000000004000a000000004000000084060000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40080000000004000a000000004000000084060000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 77, 78, 86, 91, 122, 157, 159, 174, 215, 226, 229, 231, 235] 0x8a40080000000004000a000000004000000084060000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
