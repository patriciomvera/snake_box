import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdbdb024a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbdd742e6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5702e)) (.fork (leaf 0x17a2744a81d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf4de2258)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5388)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x121892)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe619431823) (leaf 0x101dfc260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe0dba24c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11f80e)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e2744d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xed5d3254)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x107607262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12681c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e80c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf8dea25a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021c436869) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe95cb252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x103e003fe)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfedf63ea)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1cc32835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10a60d264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63d479873)) (.fork (leaf 0x12223c46889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12d8aa)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2023846c8a1)) (.fork (leaf 0x108a0f) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x110197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc8250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xced96242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc758723e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xeedd63aa)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb824c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615d) (leaf 0xfadee25c)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeb5cf252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd259d338)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x105e04262)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x128820)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x85)) (.fork (leaf 0x17a2744d81d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c828)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd9dac248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba16c2a853)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d88a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023846f8d1)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c7250)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12781e)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc658523e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d5254)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a2344580d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd55a3246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdf5b724c)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc2d7e23c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12e82c)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1318b2)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe45c124e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f73ec)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb9d6c236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ae0e264)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf7de825a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021c43786d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129822)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff3fc)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x104a07) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfe5f525e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b8a6)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124818)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x109e0c264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63cc59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b924c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11a804)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a8a4)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe5dc4250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x130830)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xbcd722e2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x87)) (.fork (leaf 0x1ba2f45089d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12589a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xea1942a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11d80a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x5b036)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe0dba372)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f88e)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x1be27c4d897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13e2744d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd4da2246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b899)) (.fork (leaf 0xda1ac3282d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63dc79873)) (.fork (leaf 0x16224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdedb624c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e88c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239462865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb155b2b4)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x131832)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe3dc037e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xff5f725e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc778df)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x10a60d418)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf75e725a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a16f) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798e7)) (.fork (leaf 0x115197) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc838e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1035ff260)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f8ae)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12b826)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2744888d) (leaf 0x141852))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd65a5348)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10960b414)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdfdb836e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc3d802fe)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12a824)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x105e04406)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668c5)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043f861) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xcb58f240)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1005f93f0)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1338b6)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbf57723a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6d05a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d82a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023846c8d1)) (.fork (leaf 0x10116f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac668cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xce595242)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x102dfe260)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xee5d53a8)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd5da4246)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b736c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12e8ac)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb255d2b8)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeadce252)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x105603262)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe45c1380)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xffdf825e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba56d236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf25dd256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd95ab248)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e41a)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b435865) (leaf 0x134838))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdd5b3364)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2402803004003004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf85e925a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1298a2)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x122894)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x103e00260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf37c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021f43685d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfedf625e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf05d9256)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe05b9370)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63b47586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc4d82302)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba572))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb4561234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xecdd2254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123896)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xda19422825) (leaf 0x106e06262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c678c7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5250)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1308b0)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x105145) (leaf 0xbd5732e4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5602c)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b740438ade8d5313a4323455b8e121dea1c5c38b0702156c2c546a1919622e2346c1510286216a345c56309c21372344c70d10c20504343c1510f3d1a162fb808703d91a0e2e4865f8ac2158c0ab46558e7e232445c465191e610a4328871f0c9d19462e1879c8c9f10a40ab46218cca1804081815e8c23217451e885e8c071f744c246018cc2044c3324031930600c42ffc07d02b917ee0fb89828bbb22dc51888bc88bf117c4c445d18c8225fa2e6c309130d11d623a89888b9316b408485c78b72057a2e2c19b00cd170e3a4874b02ad17061e783cd02a904262d681090b5116863ef89848b3f11bc1dc8464806307b40f980310b2307fc0ae457b8b92172c4ca4577910a220443f888302be17142e389948aeb36b44438dae8ad72074411815e8987125426145699bfa12846ff455b8a6e26122abc7450ee5154e5e18bd88a9f303c1018c108a831824214453d8fce2612292c72311f210ea291cddf02fa378224bc247092d146e69283511a4d1466175845e86e7261c1b989f906dd145e67c8d0c8a2b35ac0bd8d6c8a1338042844511930e0be41b7450b87721172257c4af1c1514262578e0889eb220443f899489b71bb437984971305118e23189e108b513662d78a170b61135e2f3815e86e30dc44c344d188e6133e0ce845e899b1a2c2eb44cb88e6117a261c19d08c912fe3b98a450ee112be702817f1c0d128e28284a2894f16a451085aa89471bb42b285a8893727f41b84497835e086a23bc1a30439114e1b78986889f161c5108584889b0dcc4c34449930e20ac419898505e20dc221fc111087b054c0af443b8f3e29143ce442b845e068c11044298bea1982112c197044910763d08a410f4910163d887ab02bd0fce40483dc87d70c14183815487bb20340af43d5877225241e843d3892a116a1e8c70d1106216a1d6c7c10f8a055a1ccc45b05ff0c0417f8154872f0bcc1778154872b261c15382748727389c71b438d847e31c21b6c23f18dd0da611f8c6c86c708fc63541b5836a2e121b0c1b517050d6e0da8b8086b306d45bf4353836a2df20e4c1c916ed0cde0e48b74866307245b942df83922dc216ec1c916dd081e1038b5885ab081c5ab42d3840e2d52163c20716a50afe1038b50853f029c5a4429d84a62bda14dc25315e90a5e1298af28527094c578428581162b52106c20d158909fe1068ac2846708cc55b426184662ad20e3caa704c2071c54c427d84c22a5213ac38106e109b62e085c3132900b6016815484d7320c3928c84847f31940b38c6684132b3456780758a7a01d44c24087810e260a103cb4d02ca2d3a0e4cb6b16da17da0e0cb5b13922d720dbcb871712049e093897f0c2106d65bc817516f5062659d8b3913822c42061c0c31649029e0538b35164a063c05381ef04a62cd40c48ae715ee2c24053825301162cd40c48b37163a2c7c5888b0515ea09ac572418f95f626fc57e4189964a2b744d98ade814f09b4053825315f207bc575823f15b6083456581b7036a07040e48207031e062471a8e3314b506260c48a68831f063c53b4207840e2a020e4c1c9151d07060e08a9e836b06d455741b784122af2053c25303de022c1068233161a2c3c57e8af715ce2ba456f8ad7158a2adc13a81c7036e2a5c54c8a93150e029c5424275954e167c551426d84a607bc0458b2116462c441318b0915ee2ba4135cad5159a26bc567426396222bec4dc8afc84c309845418161150909860db8a8684a72bb40b88aee83df022c11f8ad88117094c13081ef038e06dc5548aab15462a5c54c8a93150e022c542426184662ae2129c20d158d08fe11f823304122aea11fc20d159108ce55881691565083655f8163158108260da81ef155906d60e081b5153907060e481c11519072610381c914fd081e10382091c6638c452c42098312299a103c18f14e907be0da81c7153506d60e081b5151507060e481c114f907260e481ef1c6238bc52b41ef831229920e4c18f14e5071e0da81b7151106d60e081b514f507060e081c71c5e38b452a41c78312298a0e0c18f14e106de0da8a79036e07047158e2914a107060c48a5e836f063c53641b5836a06dc7168e2b14a506de0c48a60836b29bc0c7c97b14d506264bb8a5c83070024507800a83030024506800a82ff0024505800a82fb0024504800a82f70024500800a82f300244f3800a82ef00144d2800682eb00144d1800682e300144d0800682d300144cf800682cf00044ce800282cb00044cd800282c700044cc800282c300044cb800282bf25f44bc899082bb25ec4bb898e82af25e44be898c82ab25dc4bd898a82a71ce400341518e6e001a0a7c735000d050e397800682831cb4003413f8e56001a09ec729000d04ee3938006826b180c003411d8c02001a08ac5ff000d044e2fd80068223156c003410f8aae001a085c553000d04262a780068207146c00340f78a32001a072c517000d035e28a800681ab144400340b98a16001a053c4d90005022e26b800280f3001c268800480c7001c267800480bf001c266800480b7001c265800480b3000c261800080ab000c25f8000809b113c0044045889a0022021c263000100c60848004805b0354000402581160012010c0310001005e00080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1bbc4c0c2d50a120a72292c5050a4925ee42c811d10c125e610d89d3044125ce464870f12e31dcc06b877a92cb13ac2dc858c92b3232448b49579312068c4aac473052d254e4c2870f129216824a6c4ef11ba1dca4a2c82b09de14ec37085869283183c313825312fd245e46a88da87170e242db838a921b116c485c495130524160f889cd08b921560d7885491fb262424a820691f7262424a81b291ef262423a84ce91eb138c0da40f5930607f407a84d091df091c113457b8f3a1e8409e8620814b0bec052857a822f037c08b86da91db14dc2db858a91c3057c20287190f4d236e430885f0e1623662f4815e90ab02a442a48d5910622140af489992fe05bc020873689a3260c0fa89b50bf506ce2688988836306cc0d8815490ab091c11a8119044d15ee04180690af5213e15a82b702a921166998d350a36346467d8d048f3732c466547998f321e6a411cc15185120765f48bfe902b2fa460246cf85ba2f62051c0a317691ae65cd8bb48c3b028c5d7461b97362eba16ec1b706a62f120dbc0a305ba2ec2051c2bf036e2e72035c163014601ac0d68066899b19e40c2861a866f18740b285f50bc613320e3c1c7066d09860e38b2904c21b3c5a042bf838e0afc35c8b2a8d771edc35d48139b5636e2408cda91b71203e6c28d988ffb36146cb47fb9a920db23fbcd211a711fd66918d368fe7348469b47f199f2343a3f7ccd119cd1f9e6698ce68fbb334c67447db86c632f216fcc3505bd1f4e61b82de8f8f303461147c597c22fd2045c08b17a10d860458bce866f2ca415f41c7866e071c581433795fe2c5a14ece0d05390b567068e12814302845dc427d81422eda045c0a101162eea106c27d173d02863e282d506c20cdc050820d16cd1f1613e8ba28f7f09f45d0429d9c220a72257ce03095d1aee6f886ba8ddf37b437747b79b8e1ac23d2cdc307190db66ad836c86d335641b4436399020d8a1adcc7f06b50d6663e83588f3731e419842df988e0b7a163cc45058d0a4e62182928f3330fc13f4353975a0b760db8b98857f2cfc13041b78d9e06dc1a982dd16be2cf415f41b7836e2e2a367cb270d732bfc5894209952608221c9ca9104110a761c9829d0d72387214ec29d1c490e4e1c986cf0d72386a367c29d1c451ac63588ddd0d7a374a358c5231bcd0e361c68ddb0d7a37421c6c5231bc90db61b686c11ad10db628a8d7686d30da43608d6686d314546ba436386c60da41358c8e86d31b2464e43638d8e32aa1adc35b06c609ac64643638d92326a1adc6c719510d661ac835b04d6322a1adc6c919310d663638ca686630cc41ac826b19110d663648c9686631b1c65242df871a0b7c2f68c5485bf1b2c63142c786da0b1c2f68c52858f1b2c630429386d20a4c2f68c5085271b2c62f427f86c609fc2f68c4e84ff1b2c62e427d84fa0d6c0508b63066109f60db8b8e84c309841ac82df058e2d82130c1b71719082614986b1041209fc130827d0d9d0e664c4849107311e5e09282528f0b058c034806686eb21041ba46a992fe19cc354409b82c6026c03f80668eff0584345476982c6020c033457b82c617122bbc87f110215ec2bb475f90821442181c98906060f4a3a7c22f04491ce62c48a1d0b1d1cde4bf8147138a0522230c4611311116e22d89888dff059c37f4735830212c2397c377130d1cb61ba89868e571f944c2472982ce099a36dc16501b1181e0ba8606896b058c033403382c200ca0a5c14b12fd07c60f8898288bb07cc4c141f583ea260a169c63f12fd0a5e22e89888467060c25a40a185a602845a1818f967216fc59d40a18db60a5c592818f052e2c9436d80a104662c5c57f82930d62082413f82610d9e09f454889a71525063e5888b15031e08ca050cafb01422bf2393c1970492089a0a2c14512fd02be05780ad02a91be6369853b0b1519de5de8677177d1b3e3678aa4852f0a5c59646bb8d7637ea377c6bb1bf11b6e14b8b2e8413082456846b18d622b8236ccdd511da375a368cd25101e349a30dc681031a057c0bb815c8bdb312c1268c488b27307c5fd8c028ae733543d98cd68ab7261c1b789b706ed1376202855b02bd118e1738374853f0dd44f8836e8537127c0f64285824a08b411142638c2a186c0ab424d849a260a129c2350439081e231898883df049410e41c992fe030c11c81448383035407b8770836b058426e40ef8c4a187c0ab40c381de17b44bf40a78e7e23243bd408b83821b440da81c9041a2da4103829b050a029c04581ef04a62d2459c8b4b15f6098c0618afd167615cc56740c395aa2ba40618afd1676164c56f40c395ee2b9457a8b0b163a030c5984285850a2c1414f818916310a6e14f818905362c7459980a716951b460db8b9283832e9c5d286d1172a07045cb46d1841a2d9419b836105ab06dc5c8420d85aa1b4414b8b33041a0a6c58f46d1968e0a5c5968b25168a2cec4e18b38852f083458d8b1904c608ce0e38b00841b071c1428b06838f0a5c36886d9041a08cc36781c68db3082456946d18d622b8a367caa10a0e2a8a365cc5702f23162364cc9102ee324a363cc9f0e863282360cd5d1082357a35ecdcb11a6373235dcdf708ea37d235cce170302386214ece1f0306388214dc28516160a7435881ef15cd0a1614d86b904120a1235cc6b115c907b60f689828d63) (ReplayFast.packedGroup 6 0x29d44ce498b902229744c6898a96832cfc4748a3306c12cfe47486548937126c4c34b3d9292256259dc09d045e1c9a59cc70f1192252442c4b378ada042259ac70314b12cce59089fd163d00c607a8030966314143fe4b2f849202c410d4b2d89d216e439c4b2b8286180a1e9c2f907a52ca6121822904452c9e387860296172c2c4c34b1597522c52591c0d50b151a264508688964320cc1b84b158c3a2c5258fc8330899254e29d8952963b20ac3878772963720fc41c84f49633065c4fc4b1791921cfc45f4b158aa627345374b1380c626ca587c70d15b92c360a08afe9617262417c83fb161323f44c14b078b8e1adc27c8207943e16ca072c2f9040d02e605c80e50cc925564c482f112a92c161738394960729b42c684f302892c06115824104452bfe3d18a190f4d1bbe377850895db2bb44c349a385f2268a537cae713f629ba4f2cae713f627924c5c56913151fc655287f08a2f2a9428b40a393f6028a30ec9fb0c3906264fd81888aa72b9c2a947c595ce1f1257ecae701162f845fb4afb8ad212ba284c5690a112be65528cf495ef2b9c5ef4af595ce2f72579caa519ed2bc64c38a9913260e6c39749539056254a577c5f3110a290a576c3a30a212bae28281090af52ba62fb866093eb27d466045698ad2260a2c9cc090b25163e2c58a130b1d07060e080f7148e1de2573cbd3034a2f52505c98317f6301c5054ae593120be424a8a048a172624178850a940b2624502845a95c712545654ae185ce23ea56fca5d1b492b76441886095b7208c3cc406b81060bb40354ad99106289256bc7190f452b5612480b112f12b4e23881dc95a309240928235013a089a567c5cd08a50afe4fd82be8a33125428c4acd930a20ac29d86028e8f1d143a381568367125417581b295970ee417c899c959323244304ac785f2133a502ca0508bd27fe1dc89fe857f063c15f4ac591d622e2561c7510ea6161a521c877148621e2560c0c301da216255fc22d034607ba54cc37d15312af64bf803d14892aee1498c1918592ae60d18a8e956f065c1114293901e0a4a3ccc80f0f310b1e40782c68fa7203c3e942df901e0b7a55ac6230dda1992559c2830e512ac647488bc91df08b44774aaf8a0a1bb43004aad8a9e3062236c46d0e692aae11e824d04452aa60998496954f2a4c50888ec901f30ec11e8c388143203c05089db176502860508bca93b72ef45df89db17512a966768a9b19d52a8e178898e8adb15b42b781569543261c173839f152b261c1508a94953f03bc33048ef832e23ba54ec07303ad2a6e17e8986952301645484a99870e264a54bc22f0152087254ac3810e5d0e260548388952714dc2db858c9523098c3bf4a8f843a26ec11149ff931211c44ff47c78f8e2fec6034a8d8b82116a545c1a3044d1ff647c85408ff71fec1b1435986da1ff2149c29306b1203e0508bcc86c7286c407435b86b626641b18cbe95130d6c65d4a8786b632e253cc0b314f108f611e86e712fd2a1611780a9026223ba4a0c2f9130d1ade02f86b6921b188c4a0469193121a444864a0f8e8e283a541c1ad01660bec3b44a8188ea117a35cc7bf0d7129fe275877894fb35141b44a7b8a0a198253cc0b502a9283e27f8a0e94ef09344bc4a75877e0f040aa4a73816612d24a6c70f129929c63fd87fc94df06dc367855313422ea2482c905130529b62c58a110b19071e33981c693eb33544fa8cd693ff262414b89ff08c129ae28287a094d3047c091815494cf17ac465885893cf25fc27789e694cb0bc4531c47308c928be2f988f90cc628bc3334a6185d612542cf4a5f91aa21e2359cc0f0d66304252eca1b1b25296e43d8a2910e9289642d8a2510c1296639086fe94af037c11c81d694ab1dec4b88a53829e057a528c989035e0f4a4e1c2e701520e7c4e145c78b6e171a527c5050b59142e4c4846f0a152916091814493171b644c547fb93ae1fea3dfc3930f7d1e664cc879886b326641ac435b93320d6a3edc9990fb5028e1048393014502861c980a08c3b08241c9861c8d9f0e4c10486ce836f0e4c10481b6857f0e4c10482be83130e4c10481888f8b022c3e246bb8db21aea518c6d90f49203e6bc880e8ffb35e43fe436993ae0da21b6c9d71a960db250dcd791b05283e2b1862511e9283609b813902a9282e2a78c1c8d6f018c27c85c88d5325fc35484e90ce6282a359c6b70d66057a505ca250ba1282628288f90f3928064c3838508c5133e4c48495099d0a7e14f898693f72bec2b38afc93f304c44f8c2470445279e37082d293cb08241c981b70aa619da4e8c73f11710e264c382a70712126e24d844c86c3232445e408b87260d844f28ba913c2274404549e584fa022a4f0c9a117290e4e5ad80c316b9082610484f30725275e6a788331a99274610680a0939b19dc5cb49c981da05124e2c9870152263a4e1c38506f1270601e8032931f263c4c349bf82be236c38581510ef526e62dc84eb12ca26de50d85889367057c27d85c8935f1b844d5c4ef089d269e33789a58be6198a4d1c987055e09861cf855a838f19bc0af4189838e062413049a1977a05cc5df499f81da075a4cec47108c9266e692856b1a4d043e29e810f0b412666639871318e9215e2f4888510ad265e38780a693233474699498f870a0dc24c6cda51b69262e35d87a5095e))) (q (ReplayFast.packedGroup 6 0xafc3df4c0f83121ae25e6c399181e262252aca551309270e15789c295d30abc5744ba39902261a4ffc9ff1311045e0cc8116966b1d1459a4b278f8e2f345d14a5791e619523a5c74b14ad2a460c487be94af14045484477845a11da0d3c8e906c101ce0398473034e295a52ac949164d035627580d50b090ade4bd8a5483630ad415b84010362260a1d6c3ad09b9320e4c482f908bd3206009800d072e09d263fc017001e004c4c485c1036131f615384069847237461142038406260a574c743188d0f4e4c3898907a60f341e78401015d07160e28ae897732ea433b8bb8979b282c5b2455791921c142ab4217930e260c10b8bcd18d929be537881c979b26245e683cd16812f364c48bcd079e2d02638c70b15b92b36415870f11da2b344bd815e8733005c008898907920e623f3c9a3130d1f763ee87e713ea3332633c2bf0c35318e3858883144d2dbe5b78b4494ff29fc3d884eb18c52ee65d98b6295d3241457441b1931206c41e94b699982219e2b98b6887d331c44c483e918ce085c4858989130e0be4540886717722612638c98918e20f341e78bcc98f323ac43c4c6b91e629ea628c2af18d52d5e2e08bd49627016c58948679696219c39f8b569627017c58943e9930e23ac2b880b10dda0fa463c83e9016223ac3118217042a314263ccc7510ee220c28285c898a31bb42518c5114f50fa60588c71042e08544c18c7907d21a142514c798162085410b85710dda1adc2828983021216a446a8685171e296a63ac8850be621da639c8d502be1c2c5644c71842e261c637c98907a6260a636c3d313110b4e169897e822f03ec08b4c6b8e862d5a513c861144e21724f3c8dd0bd6279a169c4ef05a5319e4c48987016a02cc4c182f916a131961cf872e81732abc05c4135822a04d43574c6394761dd2630c8410e59317e39f894c98bb2514370853b144230fa61cc987055e2e9a503c989140e117a608c82b09de23746084a8b845a2a2a018cc3900612d761d0823294df0afc5ae49e593ca29bc4bf4b8d971a26224b8c23d0da6087208ec97102392d6e0d68b5a97072e0c4c44bb9977226225e9cbd31311132e265898888b7116c4c44b358f822cd2034c19b00d10dd6419837498b306bc5804c578c1e1a8262ac58b18a708f4581402d91d22c5a010c043004200b2628c08718752d7658a8b5c9567232c26b426984d22aca627c087094d312e2e3815f0a8616c2502c98905f22812624c13f029e1e7a623c8c90bb92d765d4897f172a19dc5ae4a9d845e11cc0d18a9c988b030c2f5814a9887159c22944dd90562f6208ec85910c2047426e4a7f8f6229fa11cc23912fd2cee5068b3a987f20ac27785849877260c080829a96fb0eb45be4c39833a260a61bc70d15b130d64658c22985f0c0c4c14c238bce2214308494d90562532533c70714cd307e1c58c1d90821cba26bc8d510be2c3c26b426d8b5a04241364881905613bc25f47858262101a0d4c1a90f0909b643f888104d900c60188982959b13ac2dc85889497292c5664c1599c62e72608c70f0ef9303e4c3845b174e0f2c53c49c9845a2d8211cc239139130361e783cd1819149641d8524981b29e455f4a55821e295429e4c0980be2c1a603c40511c2301627d841c97eb29e424b4be9848e2e025f0ca8919992f760928ba497b314dc40687e897ab11cc17584c29377049455f89bb16fd2f4e0d184ca852f11d414b4b9f973e0a725e8ca7917152f3e3af8bcd94f2261a265c2eb099502e605c815e96b72d6c5394a07940e0a5a5e2c1890c352f0e6718b9897770c141838a7916e1116e17c845a97730bc42654bb7823227c25dac47300e6076a22dc49108b52ec608c8b7e975f32b45d54bad9a3e34ca5d5c79b0ae62d7a5d3c987073e14425d2c1a3152d0e261c4898697470b7c1ad47db8fa61f6a5d0c2df0fb52e7e57d82d4973b2bcc3f84b9b95e6342a5cccaf31a112e4e0508af697232f2457a4b8f8942260a5a8c19d169d2a365468988960b2c144c34ad1835e2b420d9c1b31311146628c898895c706745714aa39546261a548c05515212a160cb8a8496872d444c3495388422d0a0e0c9531309035606a81c081370424202406980d2026a5c6c471052d2e2e08c88ee971307b401281f4960f018c5834b8791922e163878858970711c453a8296970308b455b4031892a00c25bfc22d0346088a5bdc19715a91ea63d884fd0f51267e238899e95a708b44c481af08e22b4c5bd8989035e02cc05a8a7508c2079c14b8223023e0faa5bec747166a055a5bdc979043a079c08f812307d628125bcc55310292dde0d78ad496a30be45a84b758b8e197c2c64b7391922b125b8ca6904392db65a68b6d0ca128164c481af14092dbe556898296a32d444c34b6d81de2dae38f8a0896472c8c2c34b6999922d7a072c989092203925b3c15116192d860d183cb07922d82057c987015e2bb25b2cc31058d2d0e1c38b4295a703b45694b63978e2bd25b0ca7904392d7e66f8af884db09b446a4b5d8c36154a130c261130d2d6e0f281de96b322e451988bc96af23241b08a3311712d0639f8b4096ab154c5f74b538dda29ea5a8c3a301620a7a5a7c49513192d363a485c30bea2a7a574cae903e10116022804d02952d2e3878ac896932b040a24b47810605525a2cc2d05252d0e11d846c931b) (q (ReplayFast.packedGroup 6 0x13ac27183ad12b10c7e5888c81184a279c08e8983130e2ddc62e8b9713b6325c656860716ca323c5fd8b25031e32246018a051b0e1254641847505f20e7c69d8d1110562e1c46485e915d22e9c5e68c430e5e02cc05a8d9b13720c7c546857518e21acc4cd8cfb1b7a2aec3fd40d58e1e20ac08e853b02322edc24b823d0ace23b406a88d494df2c4442a8bfb184a08f45478b9114bf300c5b749e7930e260c4c281a718da0e7c6074957873e303c637495592b232ac52f472b823a25fc1e982f1061211244ab46bb981a2552169c97f0dc20b4c30746518e7e2ac20d3c73f034d0f4e4f3897e861313bc4d785570a5e098a181c8c9189104764c38309194a232432883d316821cfc08d82f90d762614387882b1306125457188f71582047415b85370606180c1fb81110aca315235dc987194a0c2432883d31682260c5ea83cf079a2f42328c987061219441578b408ca332e4184cca50612049431dc627167d0c264c38ca506122724072430995c226143878987119232944c18ad3061225ec23a8ac686132c445f28ca5045a261c55c8d2113062fa40c78c25164a2ea433e89cd19022fc42c98b65195a32d46488ae119f611dc5698d87163a2e846478517130a1c3c2b388c90c7630945888c8117ca2fc4652822d130e2ae4690859316ca32b45708cfb17d2063c5928ba90cfa27345cc8cb50a9e2c745d08c8f0a2e2614415870f16fe093423b80b50166159c3688c090fea0fcc5fd86ef15b62ebc6828bad1a7629f4328830917761cac0b28a6e8c77334417c8c6d099e303423a8dbd10b22b74566863b172e32fc5d78c9306b21aea328c98510561c3c5c18d8714e219446de8c0d052e180c29b8c7295c3261c57089829a43063c5928b1117da27845484ca5994a22044bf4ca5930a11cc28c89828893261c1e683cf080229e42244c0f879a0f3c53c8b268ff72e643fd4bd391a233aa12ac43504a92df62b286d516592c9e1578372963b2fc44f24a6f8a62283c5be46ef9622352a33ecb11181d071629281c5130d19466cd8b26838b0f4c4c48983092a2c44690867d1b0e0be40c781c512fe220428288f7034623cc636860f0e961954153840318fe0f345978a79179e326461b8c9d0ac219420e2c9891306125417c8505034623cc6418c6d1a2233046408be517e221545058c2516ca2fb45fd8c030a9e2aec5f087c519ea33dc5e98cfb199e1fdc5bd8c0d164a29bc56d8cb716d2324c1ac86ef07320f2c4e48a790c4e29a44bc8083194a09340e246ef9b7a1aee6cd857510221aec5cf86ef146236d456f8d3b14f919f64c1898903462b944c343d39a4235144c48983033a25044c48983092a23cc31186550e7e232458e84f30e1e22044c3802d18da0be44b0896707a61bb420183f715021cdc43085050aca2ad433e826c9a8b188c6a24d4b964a35260c78a6e9a8b261c4c48983033a12546a28c7f05f231b41e686ed1a4223dc153894111f20f4c4c485650a0a2abc5e78aeb0d12327a6a2c62314ad25064c48495033a11c44a0845e9a6f057c62585430ace29dc2534d3388d22bc2440c70f11ba2202690c9850366260a1cac98705ce0e5265fc9830a9e2fec5f28b1119422b6a4e6c98316de32fc4e688149a1f16dc2c74c9d934e172242acc8119391d3e42a8983178a261c42a8133815204cc4c182470e9d04ce39f897f11a204cc0988d0d91d222e24c5cb99131534264208a00964f2b7c2ba8b2699f3109c3c24cf78ae63052593c81119ed1fee4c8851714fa1fd456f87fb19da33da4f0cb2713c2028a4c5c7f3132229c44c54cf78d7636d45cf8a310ddd33d666085730fdd33b652e88128fef34743fb49e593ca1f1a35dcdeb0d751bbe6f586ee84ab127412a4815902a32264ed8c8899d723a44e840a381462d8a624c8eb0c4622ea42ac989130e312442a898299d325ec4df4c4992fe312430c88e90e7e1a82624c98716572a144c143e98f3e31245954395930e0e5415383e899cf26244c18495035e091c5a0813119ce0f341e7898714f2320c0e6822687d30e0460e83e899cf261c4c482f919a729444c14217842e30e212ac25516b9307e4c38c1f0211324e688884519263472668cd110fee1fcc68e851b19f62e62649cc9319362e6a136cb1b04d92b5e2028ad702bd333e6608be10ae62f0a4c5ca7d1bd6262a665c11b18f932fe5bc8ca6997b017c03c891699770a8465cc217174d32ae5c78a80973332d45cc4ac3958632aa5cccc9117310b4e4bf85eb05a532ae2bb8a269953189c20188b495232a445c8cba9164a2c440c7861d1721329e2a78aba994b066c3b44ca1831e322a503c475140d327e2b285c897232c940c78b90913325fc08d8419113131f620c8c7c993b276c5dc8b9695232ea45484b9997862e6464dc9f51991326612686ed043528164c48495140932165418a0c97232d544e68c8885a725fc46e82d293b732145b18b9113b6319a607cb25031e18725e2c11917d1181e6468a0a8407080c3034b27981e2d8c5c889db17892a465488bb317222ee45cb8bc4949726143878949149607023e2c7c5164d325e4f28c8d164d028e54880a2973333945cc4b9b99ca2e6a649cce3173532465448cce991f2a1c3ee4bf197262fc2646cb9317e527965c98afc902b279440a4c8b93ca2072644c9e517dd321615f86b89903) (ReplayFast.packedGroup 6 0x45c11a812515a2089c126809b130a31b45728c83080211d45c3875f0bc602ba0b6c989130e05b43138ba482db26240d1898701521cfc08b879716e504d603580211389026e2b2809a822f23ac08b897f0c1e2624468873f0fce22e208bc73f1306065c4bf860f17a625fc05c898312fe183c4c2898917a61d3c4c3897f01523424504849505ce183c53088cb0bd62a0442f886d18d631b420184da81730e2462f409b8a0a342404d8a6a815f141447c8c0716d62cda018c989130e08440188c3905f2068c05980b5151a242a018c211026a0f341e783b9017200c408b80d50422261c15380af05f2159436a86c3072a2f3c53c898516260dc41c58ab3130611d42674135930e0be458440b9817208444c381310d0a132c05cc117038a02e4108898705f2068c4c188fd099e31fc1e681cd03a629e4642821c806300c408b81c5059202e60e286d3130e0be406a82110aca0a9c5a183950d86141460f8983092a31fc0d78a5115020f3405c411787aa045c36a898705f208442b2898318fe23f44a081b3099e0f344c2847516fa03541088987054e29e424d838b1565045e09a803192fe084401883cd130e0f3c5e88982806303544c3821112fe046c15384191132332c21a8427130e25fc4a982f91306125408b819d098611a4578816d048a07ec39b8031120a00fc1348b46826b0f54108821701aa08441ea839507aa071436980d50422261c17c82a70d221bb42b283cd079e02bc2828c1f130a252405cc1c5130a14ec28286d311f203541088565054e29e45e78b331626293c1f480b902be1b1409a46918da6261c17c85650d221a8631186ed0d990f561ea82110262261c2658685879a0f3c5fa89828997260c10889870262068c59484cb05f2035428cc2a71632095426182311a65132e06a821108c30a9c2058cf887ab261c17c821107aa30e405980b50b82334a1eac0d5130e0844153898307aa11265828303087f02d45ab43d5838a08444c380d5168610fc4c1849505f206bc54085eb054e26145288ae518fe0f341ea8bcf14f214141088403186a299c26d8b310d0510fe06a8987042225fc21f8c39016602d42e08337161510fe0e282c9930625fc1088987024a31640d782f901aa07461538285045a254c606824b09860cdc23481d1008a2bc2108c989042211cc4c1819d0a3108464c48b41130e260c1088247176225fc0ce8985105623a432a873f155230442b380b501661ec43d58aa702be308c2388a75092a1182108c211038a03545508989130a084410c8b730c4e23244758c5712fe08b44c180d5038a1254387897f130e085417c82c9059623dc5a4421991d6069c4568654842b261c17c86f8826b04d451742119312261c17c84cb19ce188c47580d5087e2d0c2b28b530a0a2ad43768aaf0bee260c0d78a05092a117c23a873f16b21a8457588d312fe210414f8219042208545c486850b66171c2db8449099a3112265c9890d76260c0d7849509950fa638c83e88d77262435d89828df31be44c346bb930a317435d46f98542319235dc987035e12544bf86bb16ee281464184750a0a261437c8985105626e237cca5711922d2c59e862718c62b3408e86e30dba2c6a35dc1af01aa15842b18567130e0be414f8841073e173628288eb0a1625e41238b6c8a170934376897888932d9c346885b02762bfa21fccbb130d0cde0928c7c8607261c0598ba281ab03540d8c1971305035606a8988823b0c7c555810881ab03544c38ae5130503564c38c6f130e0be408e80d5087e01e402f83030aca0cdc1e185f303610cde519896112ce0cda21fc9871306112421f433791921b4c5b983370e8e14bc561858e88930bc447d443f93062b944c2811d01aa25242b286d3130a14ec4158b4b0df22954591843e863f14d468740d581aa047418f8303073322c41e941b1914e255206ac31f13760c7c4ff8303063e229c45788b1113e261c092811d03620c7c4c386bb063e0c0c44f811d130a1c3c51380d5130506c60d889870a0a0e64631898318fe31b428c83cd080211d453c8bcf197a32645b584290d0506c628288af113e261429d882b03621c3c4a4897314aa33a4085898318fe31b41e68a79179e3264253439992ae261a18fc31f023a0b4a18fc449130e0c7c5028982863f261c1cc883b0e7e04744648a4b05e223a43918c630a0a1ea469b831f140e32f21ccc3990893261c56a89828733344408e89871a760be41cc8d9b11d20eb44c18a05092a2a0432a88c90aea32f43138c63089223a432a862708b7159c23b444991f623246c38cad1622320442a8c8d13ca2e442c987db184a2d94647873f1b7a261467d882b12e62b344cd851714de262a1d6cbc513050e664c3839908b60f2c53c8a570c4e11da18fc8f915dd0c0e08e8303034e261c1dc850b038217345c64303930e0c0c4bf8881130a1cac0d34303863e261417883031306069c092802d023a2324631873f092a294463f8a8108920f342008cbd14fe26fc53c8bcf0b8e14d44b88b6b0b1e187c32f431f93060c0c41589970f56232439f870f023a252429d82f914a22ce44bd80c30bc6171c4798c47195231fc1e6840107ee2f3c62a8b6b0cbd0c0e18f821706050c7e18f897f13ce317408e431f930e279c08e8983063e2b943878949105614ec4648b3518c6216442b85e316ea)))) (q (q (ReplayFast.packedGroup 6 0x86a424c47b0402076a3f2c40d082e264a2ecc9850fc628f43f2456b87e60cf42b542db83b226b40ee4105820a0572065c7a910f500ee447888b132900e62fa8156806f10bc16d40358cd2285c333402b89060c9a014c889111a2652013c983006a00ec01380cb005600e458f8029006e25fc251844f02d2058446885d906e62612423c5bb0b7a1ea216dc29505b5168e2cc85a30b191fee50c85b287ab0f5425981568197032c4c1473388f20772373c875148221e2320c5e10bad16d62fa8872844b17cc0af40cb804e00a401b897f094600e401d802b044a25fc065897f11a225fc42089870a0a1bb42b285b50c1618fc4fe8b210e65032e468897f0c0a179c4c389fd1642032c3994225806e25fc01480270c8208940138035007600ac2278b2113fa261a251c6d5044b1b9c36282248197210421584a301961d3a2dac42b08be16d2362c9e30439190601b897f006a00ec0158027130e27f4362443d821610f22fcc5f30b7616f432045d9897e25fc29b85310bf21c242ec815f02ae19bc30486428bb312fc29b85d88fcf249451b89288bb314c42fc870902ae17640af47df8c1e22e23e6c60f11e627423cbc8f3117d1bce379879710ed1bf637e89848ba718242fa85d28f53253c4a589948f2f001c0a887708e9f087c4ef821a8e6f1b542b285888de704ec09e87708947128c39886f31306065c10d4733880a1cfc3ba464190ee21cc447894f132918fe4bf8641022a18fa31ec63d12fd1cc64208505094d1cae2b085268d8b1b1459046fd865627b419646f78ce219d44ca43f19b5a0fc46d7463d8976044c31e46f58d321a5c0ab46bb8fa21aea366c96312e91b1636a85650b0d1b0e30788be8d771f3c0ab46918cc228ac331466b8f5a1ebc4ca42258dce0892302c97f0c7e28ac31e45fd8e1e24e442c43dd87ba2612254c17f095117564bf86d50c3217522fcc73d0bbf1c0c3b945d592fe13bc468863e8ba7059434985df0bad173e3498579927e248a2aec34f069605722acc6090ab10f7626487e307b915662fa85d683ef19ac514866483e7260c0fb89cf03e513264c287df09921f8a11fc23f18d1151e4be854680ef25dc03b455592a21546391887286df1f344c383a306dd153617d81548a4317cc334451f8cde179432245138e16220c39d450f92fe191450886428a1b23a443d400b92de002a26ac9010015134e47f800a899f212400544cb908e002a003c733000d1326398800680071bf400144c78dee002a262c6f5001513063028006897b17f400344bb8bf2001a25cc5d5000512de2e980028967173c00144a58aba001a23ac559000d117e2aa800688a31544003442b8a9a001a1f4c52100050f5628f800287a3144c00343af8a1e001a1cac50d000d001600384d500090b2600384d30009000600184c900010a6600184c700010a5e00184c5000109a600184c10001002600484bd0015099600484bb0015097e00484b90015097600484b70015096e259800884b31294004425788a20022122c3af001108e614c8004842f0994000421184be0002101c25d000106ce12d800083530964000410d84ae0022083c10d00090416083800481a7041400240d181a60002067c0d1000103360678000812f03340004095812e0012049c095000902460498004811f0244002408d811e0012044c08d00090196044800480c30194000405d80c2000201ec05d000900be0178000805700ac000402980520002013c0270001008e0028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d00560008015000500c64c48987007a232401880bb8152068c486873f158900f601880a9007a0be405d80d58ebe0dd43a182a714fd02ee0e6803d01aa13ec031805f0062026e2e485790aca2e945ee81270d5100f60d9897f007a00c405480d5013601ce03981a9154500f60d189850e1e0be405d803d052e080c3a182af0a0a20ac47c8ad7021e30ba101c98505f200c40d1803d052e02ec0d9897f0e1e03545ee856501522c84072820302bd06a617881cd109e06a42828d09189d080e4c280310136068c14b81d392fe08bc09280af03a503964c2853701ca042c30141d391922c3a01ec0bb05f206cc4bf8031013608bc0d18125015e0354054803d05f2068c23a890b08bd00f61e78983007a0294427403d9306261438781cd1642029401e85c081cb16dc08781d309b100f64c2897f17ba270401e850701ca057c64f810f03a7210456740e5961e0f4446981c881770be40d989850e1e068c07288850be631bc1e683cf017611d422f8b8f18f102ee4428031013608bc0d1897f024a02bc0548a8b12f6216c46980c303922af405d815516b6260a072c3c301c902be4bf80af0176267a0d9c031015206cc0e6c24d0dda10aa0d9c1b3130a00c40e2c389110106ce018809b034608bc05480d505e22a741c28bb5018631842828135006205b64e188f90a0a02a4178838518c21c6421d413582da01e44858c9f14ca260c09a8ba482db23540e3815f0be6080a06ac06916860352034c0690162068c48681178e7e2dca034c06901622bb2034c2f9056a260c0348b3a815f25fc20982388137261c4c482f902da026c4c388eb18a2098204dc9830e9e05b431188f3155e05b431188f30caa262424a81af130e02a439f816d11e6) (q (ReplayFast.packedGroup 6 0x36d46db83f11b3636825fec2a9054a06aa380c7010dfd11f622f842b0b55106e20d847d0e692fde6828d191a5d2fd615482a503410aee15d82bd02892fae458892286bf34941af8d2696471ec45914be78be621e4260866885ab363c6d0429d85aa0a725f1c72506892f6e085842b0fc52f5e38788c912f52f3e38186fe835b0ac41558154835706ac0d681548343067c0d08154947f1e8451f87a2979b13ec3d047cd91a21f325e0cbbd0cf22efa5c6c8c90bd217f25c4c84118092e0e4208a6a96db24143f145db82ae176c2eb4b6782be0fcc38b880496b7018c02d83af0c412d261278a238262086a3d3c40502be1c5c3d349818e161dda3d2c9fd14461742257c7b70f4a12bc5208980968f09444c949f3930e1cb44f983708c131824306815696772fb46014b23964628fc59bc4fd11e61e8a591c4fd11e61e8258fc40502be1c2c0534b0b8a5e27fa50fc5b3143e16b2584c5b70a8616ba576c41302352ba6212840695cb17dc4394ae181ee035c2c44add8b6e14d42c54ad3810a0cea568c8c31179271e4bf8147138e0532567c98504f20d2c1974ac7826e04e42a645978a62165c28f4ac382420552042c087010a16a231bc8e50cea1992309c6170c26055a252c6310c6e21620bcc1f70cea19c43d44111822212940bc42918e52099c148879c957b139c0da4ab5876e0ed40aa40fd81fa1b6a558c98303fe01f40f84aa990be001c42c4a378e0a1bfa517c22f0152065c11348f782aa23dc06c45278a7e149a515c9b1065928a630c88cb117d27b61dd89ec944f0a3c3944a07930a11cc036832682df09cc394416b82d605bc2ae43cb87960f240aa49d581620e8c1bc496d878225ae237846492cf25fc020816f029122de30c88b692b724e449149578e3a1bfa291cdb10a4525566c58da29087362c6ce468b9afa354c345472b9a5634fa365c3311a351b266808d1a8d8f340468a46c199b633c211fc23f19891af66588cc485bb0b745ff45ed8a9628dc6cf454b8bda152c5178d7e8bdb1b046c6454b8a961a2c5158d548a9715245148d408a930d4c5138d2c86a70cc45038d1686630cc43658d02866309fc3648cf284ff09ac3638cdc84d708fc2f68cc6847f09ac13f8331047e31ea135c26b196509fe1a9827f13aa31021a9c2e512da30aa172c2e512b6305a172c2dd12aa300216ec2dd0d7a2faa16ec2dd06a62f6a170c2e50f721ef41708956895b1f4429781630d2a151439544ab9086152a1d5c96b0a9101ee1d5807a809f0eac0274195895a06520c9c4ab03251ac6358896694931ac452447b78f6e2922551cdab1b752a366d48dba9503348c69c4a6f98163082528cbe317ed259e6f98966949337c44b349c59bde2712520cded13891ac66e486b0871b37141c645239b82148a51ecdbf0a4528de6c486c1945e35ea28acd570a2a1b046b245158a2a35ca517ca2b145e35443608d60945f14546b74a2b9a7a28a66948a279a26281e67f86cb99de1b2666c86c7998617b6657826b847e17b43638c7704d6321a363c6c9192917b63638ca2847f275411f86cb187a17b462646cb8d96316a4eacc2712db304c4adcbfd12ab2f9c35ecbd706a72f041a945238a46376435e8dce8a47148c6f1468b8d161b046b1468b8a2a35c22e2c5e30d26175a07dc2630b86055c280868a80ff058c03f85c481b3059409680fb01b114b611680ed03b9149e0b1852d0a4d25063378954830306044ae896c88c7261c1c0846284cf059c133488982ca0edc07080d88df7058c4a046cd82c615844a040e783fa039c44488748c830594320455982ca04ac07e80d88307060c366451f82c61caa286c28f05221432289c51f12fd02ae0bb8512810305942ac40678156058c04082ed0342019a258c21d13aa088220ac38703021054258409982e202620bcc1790df5191e323897e864f0c9c4c2484b82fe256a39dc1770e75157e0b8855e8fc31f844c24547810e151a3f1c7e3130914760b4851c82f705ec4254325864a2612194c32913090cae1958984865f0cbc4c2432d865a26120a6c14d12fd051e0a3897e829305244bf45d782ca175a321c64312fd1916322897e940b06044b64975830625d24ffc1630a4d27f64bf860f11a2190a159c2ad056605521c7c38f08991cde277873680ef01d403b49ed877a0552290c66f0a41279e0fb86010ce6057a40fc81b103e26524e7c8eb139722ec52388b492cf259c6fd49c592ce37e24e0c0b3034226b24ddc1db1396077a4d6c16305e6019a4c5c3eb08c922de46588b6931326141738381065d25f60588226926324dc49889949017170c45a439d9016201c4ca429b9306021414d437b930e0dec1bbc39d06ed046e21b811b080d25de47584288c5718a4315815692df0d341a4899292cf37dc49e8df4809313cc4bb804880cf01b40334961930a0ba4137832e92af057c0b8815c84cf0a2c156826692ab17cc33347bb82ce0a944aa47b58f6a1eea4aac27104cd22de45d8a49116d254e29a86ae8f771eec0af49418f9614c429345978b2e162a3a6c74d06e1243629b81630f9614fc3954905821604442d5490185ca0b840ae48ff92422934493454d85ee153247ec97f024a10640a348fb8976045433148f78332066c0aa4899927224a2446c40b082a264a444c9b103b921d60fe80e703bd215e0d581370492) (ReplayFast.packedGroup 6 0x1b40eb4d4380020a5c2828a9e99af11c424882f90346119266ac48303ad32be27e8cae8f7b33543de8cd69a3715d46d94d0389fa19cc332412d825a2612610c5450b5104b609683dc901326144048c2099f3235438d887a83f708040fd8992998f189c3078a8f045a25fa5e4c6930d2a055a5e3c24d04411df627788d10ef92e162f58b84945b22144c288d50a6e0f72393c22d0162049439349dd83320f1c65441d593ba0752049c85b1476217a046c15d0b2201c4012c08d0126009404c49a1917a28b445a461b972e1ae44bf8bc7179226845d4861a98a302a411a821e8d8b09342828664843f1b1410f4c3d930e0e9c0d683729857103457446d19a5e34c43688d110d8d30a647986c28c8b25fc33785e70c89308638686d88eff170c3bf4bcf8b8e16ca4d4cc831351225649c88d518ee32f42f38894878b0f141e38a78936307744d881de979702c4615432d930a0cb44d8832e9287250c4254b839276216222fc58908be161a569c011002e1534145839f067515660718558875f261c17b8c9681ef03dc1d785b086db1254569436386da0d8a13ec27d1795286e50d8d9486d3351c1b44a3980be33e24ebc00113ad23c64758c3c85670acc0aa89ed198d1b4e2b286d286230e7c4c3418385560bbc61040f39056346a06dc8f10305033e06d80f2812f033c04b41b38e7a28e20d4c1b303520c441a249578e8a2f3a480c39f17051f8e3e789568f730ed4147816e855b0ab4681435d89fe0d7229ec7b912021ef4614441b87760ba4139826681fb0f1c07e414f8fc626120a1c143130a053c29e8c5087230e4420d4d41876a0bdc14787ba9a7b0b9c62d4d3989ea15dc36e858a9a671c3c46487729a5b02c43964d2b92fe13bc46886049a5324e45544d23816a0dc268dc53b1a2f1c3c4a487e89a2b1f0c4a88c7e9a2702d40d54d03878a0a32680c8eb0c01015e02b803299ff08c4114899299f323542f4885a99e7178c2eb4cf189fe23d264fc4ff193d33be0a0815e99bb337460b4ce78a62147a66ec71d189d32be3398666928f251c5024a15835e28520edc96b12da0efc0aa406589ea1432012c065004a076a28acd2f012b32bc6a185148127024404a81da811b023404981da99b731cc51849a98e0e1bfa395c72b0d1505364bf814d1352052a45dc61f11d622ea2a8c8e90aa1023e0eb808f03b93366059884e83071bc40c1459183fa1642669c5e710b1332e49d8c769093065c4244cc785160ba40b74cc592a222623bfc5030c1b183427081b486bb18343bf418b86ba12a20c3c1870316264a572cae50db527a64f4832a825b14dc0af40fd825a03f2661c5310e0e055a4f7c34113de0cfa082c14b007a04125f1c72117c532f649c8a2499770d544c94cb9830e062c4b74cb391a222fa4dfc8c9137d155647c855498bf317c0ab4097812e03644c140f381e6048436d4cb186560cbc036826f02a9294e38788c90ef625cc5294c018dd6300255ec40915d128ae4158833130a0636173872e830b2ef45df8185031a05724b0c2e904de28ac4b04107828a041c0a34a458ace162a4c7c97f01da00fc522461788e228522b7c987072e263a193c56f0c2e140455e4325930a0c944fb8326985305d40af4a51904e20c44ca49d78e2631bc37f46d9930a14f43f044af8db212ba2f6c9d71af208244cc83930bd91a2e6bc89d70d15148e36c8522947b1b6451e454b872635e44eb82091332152c6d1451593ae145213ec39304f908361c9820c866308244cc839306623452135c39313320824135423f84120e4c4cc823e85bb0e4c10482dc86a708244cc839306a509fe1048393133209fc67842e584120e4c1728c288117022c52846cb8726266410486ca8f6f1b643db46b18db21ac2524c6d914910e3636c838c995f35e46c04cab90622812654c0ff0db532960aa854d051e0cea369c6d30d4100f60a2803d0295328e095812f02a9327e2b18625036932164c2815719061c0c2d044e589c213944bf84131909325e1cf8452992b057c46a871910ed321e4bf8235190b04940a24a398e3e2f3a3f1c7e114721f8a641c7c90f96055a63fc93912490b8666a82e119ad31f615282a902a92d6e4798b5b166d31ee11784b097ef261467e851b17ed31e646a86e698ef235442f4c738aea36d244ac70d02bd1c466d688951b5d0276124809d04410c8e388832300ea1682637c73d0e82055a636c39f05ce0cea44bc12500a310bc203402780a2009c0194895912e22540af4c698f4618042024141828221e2632c5e918bf1c1442c4c5b852a0e7c1a247a58c1e1e9206bc5b901ae163250ec5bb0b7a265229eca1d0a791bf603a853b0df931460a781430fc1313e479850501de15ea5c4c39f108210145c488e0989b10c42034c498ef21dec27988d3028931165eb88c912e6301a620c39f11e62e0a61ec8d10d8530be391887c985704c4613c24f0e9d308e4bf88dd0bd61812452c8d30ee917c636e86e30cd5176e0ab85f110e622942ed4c2184e60a3260bc8f30a0a1e72609c77502861dca323c97f0c1e191a608c15701de17bc2ed428d851a1ca2605c03f006505060a0887296db11f45b64981880a26040af4c07880a057c385877a942b124c232464792fe19bc2f28513142a191a511c2471445301622884750b553006338866497ff05540b2815687e3))) (q (q (ReplayFast.packedGroup 6 0x14ec054890b07fa23a43948725148223fc4a5894f0e7e2bfc5518c1710821cbc419856a812f29e40b280e10db6320c2fb8501012e2a7c2ca456b8be21d8c227435580062a6c1fd826714f20594148ca0f1905000e0d880ed1216013c49f856b0a9202d41fd83ff11d20d5445884d30a0a000c2a685ce8007000c2a488e907fe0fec027835509a61414458894f129602a41488a790b9f1b6c2fb86610b2b0934142456b82362492148c505115e14ec1fd83fd11d21ca4148872510822bfc39788330be21ebc2eb8a4489a7260c123828486ab242c027893f1246046e0d98a408007260c08d80e10a92000c142411b816a0fec53c854d04cd000e2e788b112ba22bc485804f07f60ffc1fe83f500a2046c1aa839f0a7624fc05a80a90ace23a4126820b09a6153417381650db633c42fb81e903d6198427c8595124a2f9c4398bc90e4a000c2b544d3841609341cf8051023602a42b3826715ce29e436d85f703d207ac334833b0e4a21cc43b84d3108d15ae2b586d88b2b14ec49f89111056321458185950d99173e485804f0a7624fc49185cf0d2a2a94173882b18d12a962a483ff15ca088c11b804f127e242c49484a112460fec1fe8c2b08662c041cf853b1056283c5528afb148131a65078c8495f725bc5f1895695cb013c49f890b1252248c34a85cf07f60ffc1fe83f500a2046c1aa853b016a23a41268ae50a9a0b9c36d85f715f614ec49f862511112bee33084ff11112b9612684a1073e0ffc1fe83fb07ea046c05a88e904ce18e453c87250db617dc572895701dd2b9633084ff12ae055a444c82b190918e602e833b03d21b6a1aac93f07f60ffc4748951124a29040b3872115ca29e2027c1b10a920a14126822d01da013c1aa84e5848e260a027c3fb07fe152414280ed016a013c2a686db05ce24e4116898303c626ec415807508871c3c2d043dd816a02cc1fd8d4e86ab1f243e580ef0a0a25dc64185c309ca327a027c73f06aa013c45889830a920a14126822d01da02a42b383fb07ea0ff41ff88e9048e141433085f70db629e439482910e4a2104397883318d214dc31c404f86aa1cfc1ff83fb0a9202cc05a8889050a096c12683f501da24e411680b10152159c48583fd11d2248c4c1824707ba00f40a2814b09e6013441581b31526110c225804f00920b2c39788410e620fa462746398b6e2c0a1eec60f0d8618e4332435587fe0fec2a483f51272242c1fe88e9073e2bec458872f1066260c08d8285049a03b41338a790db617dc33084f9016602d4444822d160207ac0f183550a5a26ec4a8848300ea2f9c1ee4afb850a0fec49c83fd07fe24a4662898309422c041aac25b045a03b4615826714f21b6c0f181e90a5a26ec4f7848308f211fc03a8355132522261f688891a9d2b9e4158b029217261c0d182f907f6242a3fdc7fb02bd2a9634986951909242e485899c94832f2450749fb8f861c844ab423f847e1b022cdc59b0b8e1674680435586aa053a4ccc50111e908263958209101f146c67d402980521cea14ecafb0a120a72281c50311e90bfe17f82668d17366c6d08d1a8ad32904284454992d2360c3e487cb095f18ac016405d8e5201740aa43938ad212ba104caa513f62b9c407868b133208241c985491a7d17b657389fb154a203c2f6454b954a2b9c4fd880f0a951b0655286c086632a944fd8ae7101e0cc211fc9fb15ce08fa16ec9fb15ce0b721a9caa515ce27ec407835285cb27ec57382e48d9f27ec57386ce8d972a9457389fb101e1b2a6c1c9871b06362634b86990e8e25a447488c9117e06cc3154d8392d20fec6c18d85927a11c44914d8392b60be426189828f2f188c46489690e7e1e5a6c0c9690d2e1a642e1862b117d286641584f30b0d1fee38c88e114321e8a2d7c7fb0b5d35fe2028a3e9afb20ec280879c9af71c8c43d49bd86e226f43974d7981c21b6a6bbc83b182d09fe07886da84d72b9c55289fb04d61b044fa827e9aeb030c42d4d738bc62e0a332c50511e6199266ac3cb08c90ea61d4823289a3260c08084d097bf03b466a408b95ce2f7c0454d71893a08ca329c64d0ca60502003c007027e20ac3f44d6f91a21f7a561c623139d04a60948ac29adb00f44dac0e7136913c625b8156808f13c4023897e9ad708dc1c84d698d8e1caa4dac59102ba01c40ef4343868626d41a24153827a054452d413f827e054c52d468794b61a1a074c0e90291036607180d8955b02c451141b793f62c940c781b68bf716442fd413b97de300c55640078276001c52d4d67950e33326b2c09f0e59358e16480630e32235452d4d6182aa330e041833a8bb3261436c8cc30bb11afe12686bf0e9d357e37a8d5d88d6260a1bfc37f089928d62c6858b14da011c11e814493ef14740af433d867627dc19e4921946a24826adcbf701292ade1248ab69ab319e43314d57930a14ec6a84d5586a21fa26a9c0ff111109ae407826a847f203c11f427f901e09fa6a8c985127e168251aca35125124b64968a1c954723cc07788be8bdf27b420884068baf25744b18a1c895f366c50d8da5154612bc639446b848e086a08ac5ef0bae045433643ef88d61cd2030c10107dd017602e8061067502261a280890675353e2a68155109e289a1bcc38105ce0de26a6c8d30826304c6a5c4ef12fd351e41584ef0b0d3516076822d0342) (ReplayFast.packedGroup 6 0x96c026810d15311dfe5de8bbf030a05c4340477d92fe08b44c7403f807e05122ffc34506820a1c2ff471596222c940c782dc8e0324f449f852c8da3065c23c82010a591a8614587288d132f9c67740f1845a068c07846878162309a322c725067518ce27587748c5f08b455c46018e1e24e408745cf8cde179c32145a392d228a22b6cd071a321b444078d2e89cb15b40ab85010369136e4b4861907f90ffe38788c907fd0bfe17f8154812f025c282883b1841134e340819087ff17a443143fb8d7a1b021eec70d10c50dfe1cd837e84cf170c6be405d8b862902001c1b1000601742b385651446260a001c05d00060ffc474897f0ace15942b181b10436093428285410cbe320c0d9405d905601744c340fb8a12148c4e2405d8362000c4bf84d30c1e0f7402e86d50dca284411e83fb07fe23a4111821d152e093405980b5154e141433286370d2218bc31981c70bee34a41f68d4f14f215340b3826712ee1c6407d85310df629b42d188470d0d134e001897f00ba1b5411e897487bb0f74001897f0c1e23a445783fc87bb000c4bf805d0daa06941ff823d0446087454b8aa709ca183c12683fb11d2141433286910c5e18cc0e385f7117e241c4888aa91ac60f741f6c0e30db501760d88987000625fc30783ff09a625a4457889f152e017455383ed080a057c384877c89a7000c4bf860f11d20ff2263c6f50d4112e63a388f089431c5438043fd8e7e32ca1fac4fb15c21e7a1f6c97f09de234431f430792fe183c465864485b32a9c0af42838a42057c27c89e6849f01543bf41f181622d220e1c5c70e7101764bf867309d21742001c98700ba0ffc4c18003020708b410f40038aca040c4b48003127201741fe88e91216256c54d87cb0f920dbc02784530c5621040e1805d13060ffc47741c3955e1bb428281090b92313c344410385f223a44b481030f961f240778b168207260c1fd8495033a2994081873f127201741fe83ff038623a44b48b17127225a4269892a8387188c3938b2111d21d7c26d850508a62db416c857a82f3305c09e85c88207247c6c440f1849e25f2048c5f701861b6a02ec4b900ba024405a83fb07fe23a407889691162260c2a681970b9e0a142fb824d14f503c654d82f912b5024625c805d016a260c1fd822d16322a6c4b4895b060e260a032c0b5034101760d880031272040c44f8b0f12ba258c3cb8285049a12e44d4805d012202c405a80b30152159c1fd83fd07fe23a40788be70b8e141433285ad0cc2210441c85f70e5e173c4198a790e52019433d84c711da057a081c4b91272017401680919162189430f8c83125501764d48797016208b405a80031272159c1fd83f507fa0ffc47489511306065c2508285049a02444ae88b1113e2c3c28286010cc217242e385f710d6210441c85b30b9e184402e8179010e29e40618283007a040a048c8e901222c5a081c59103e102463cb8983032e0a1412683ff094225444d4822d016a02cc001893909720fec1fa83fd11d222cc451860f0c4a187c5878c8317d6130c53280910a0a2904077890d0d9a021c0e185f70cc61a040a580c318ee184408188690f45070e4c18197045a173c55881f114f207f40e18729007a0a0c0ae40f187da173c6a7409184ce0e7c0aa882b0e1e037c2e780f11aae00f404849a98f2e08b44bac98316310a7635889c50539134e21b8003127223a445988a312ea22144348aff10561c3c26949758e1e21823b1c83d12e9134e0878404897312e454d8aa509a6242c05880b5000624e40d2856707f60fd41ff88e9050a08b412685051482153406f86db0bee19843488a9f0cc6228c0a583e9161e19e45e7468d95ca1b6a25ccaa509a6242c0588763034a159c4748285045a093425c868d097206944858285049a134c05a80b307f60ffc474826702aa037c36d85f714f51a36282866512ee340433085f70d1a1f2448a8d6313511a364c18003127206941fa83ff11d229044d482c91ac61c343468ad90942052c57dcab1099926a628285c70b660fa44cc8156897306944858285049a2a9426980b1000624e42b388e9114612e43128b0f1906141452080ef07d216cc2dc85b70c73171c47d8c76812326a431c81e903c60a1c1a081df01220572552c4d3121602c400189390ace22845878aa495cf017c03c85e918ed2b960f181dc954b22cc0d288e90a0a0a14126860112ee171c2e183e90b65134e48584d294831c1c38f86fe89a7069426949dd901204b24d4c4a1092a2262485c8e9121601644648d8092171a5c34c85c30dea1c7c4d4476387f602cc05a8d4f034a0fec1ff80df1952260a346c0c312721c343468d7516191a0633c868102bd176e2ed84b71a8517c606f89dc860f0c1418383eb01be23da2edc83b0a0a16a41f480978b86025a2e7c0df0db516562e3858a8ad728d426485c68007000c4c34549915e248a001c1b1000615241ff850d845a08721aac54d08a5025e282883b02123372027ca9b192d000e0768355000615ac04b8919121e22c445787c90f962a6c027853b0152159c1fd83f507fa0ffc474882b1332320c0b28a790e521c942868aff0bb6054420285c715ba314a2b5c0030f921f2c05a80b30ace0fec6a7816501de320c2e18998812f06c400187c90f9615241fd83ff11d2025c1aa83fb00061f243e58a9b009e)) (q (ReplayFast.packedGroup 6 0x33a288c7c912ad0ba617487b8827704ec4c1445d8ada2fda01cc0390f31001e5a0800685030a04394407f80da01fa172c2e50f310c864c1849508b90266038809885bb20bc4a3413b97f604ea13ac3f311aa1b440af426785e209d2003c97f000e0eb2103c98317d105063bc8a470ee104b6391826680f71dbc3ab88b8808b17d42e2403b8b8e081c2e4403985ba153c411402985e22a52003c045000e25fc4c3898318a2047c091854d0e7e1b0413080a50359001e022897f130e001c5bd8982800f23a44c389fb12a225fc3988a0f073e260c014882b141e260c4c38731073e27ec4a882f9035e08b40038987141e260c0d782f913f625442b380b501662d3c49c88c915de2c3c2e3803b123a00e436684d902ae17d439d403b8e1e23244158361139e22ec3a280ef0cbe151429884d90fd61fa2003c9790a221cb410e824d0556189c5f38a6913962a0c03d890900ea0c8427c8007025900a611681970fe200e401485670ac2197c10e80ef02ca048c2a684530e862dca014ca0f105627ec4a8803b0be617d40ab853119ce25941f98029120e1c3c3f440399006151401c40298be6273c32c86570b661d8c2d485bb0b8e16f43ff870902a600a201dc95110e605043ff80db007613623f8c95d126a24a201cc03910e500ee2dd85c70b7a17cc01d8a42853b28c451e829c8e63254436087230a0a20ec2a8879f0be617d40a985c70e611f1e2e186c08e7720043ff88728e631d242e1865f0e03151426c46d18e361c3439d46c18e4635da340c5f519e519e641c88211329186e30d8af48cd7338457c464f8542098231dc72507250b4624f8295073e0b4415583928c5714145a68871141118a64ae88cd0dc632aa2ffcc7d181515ee27c85b28ad70e6c4c945538e121eac3bc4315862a1e62296c8830e3221ea23fcb1b0b91110646c861087cf001403182c919290cee1d18d648457286c6d242278456089a18ac17f1045096e4458a1c84a71c9419e40478152094a022c8e90caa01144748a330a11011659f8983032e25fc1168047093e189c4c38ab70446093412d82410c4a069c456821f016602d4415856707ce0b5c2208a790a9a059c1478a2701de0dac2988ca506860c5404385050df616cc4838bc90b6e3114076833b0da214b4022814f08fe32ea284c73f06c113360d0822688970b9c4b78344888f03bc4e54445930e0e8c058854d053d110605a854d016629e463e8a26887b047c6a943938a9a3582180c46908c90b5e06f8ca885a30a542a6828d1ac1064e1808cc2808f23a4168804712d2064a023c047130e23a416b897f18a2260a1b6c93f0d2a248a168cb4105a10b7e4c382f904c10b4602388e905a20b5e313865485a32e944c340479682011a0c9c95b0d321a5c0c9880a85271c9443941938c5201743154191832e14b20bfc5531039046e17380a18aba17fa023c97f045a011c08c8983032e27c2045c9c50a11011e023863a80f7058c0598bc7011d01de04189c0809b32dc66440479306065c2a78ba9172e0834050808b15ee2c4415f861b15ea2fcc3e38c2505be25fc1168d3b1a2223a46de8ab704462c94126818f162a2fbc2c98c31058e0d6c1b68de90a0a10f4076807b19821cfc10f85670236261c4bf822d1306087c05985670e7e065c111825b11d201ec220844703262adc126836d087a03b42828241083e05340a2804d008e327c41581b305960af403b808f05ce0e44298872f15e228645818901032205fc36886e30b76258c335419187361cc44c983e90af21b4208dccad1056283c2b981b3150e1fbc0478ccd0a62338c4b28bfb15e604ec3f88c2d052632d46648cdf15f2342c68e8a81108a29f41b18393012a15b436086bd0f32208c40e871517ca2f0408d85271149023e077864e80ef25fc076841f028a011c0a6804d007a2a4c03b80750a7626ec43a81ff099a064203dc97f045a260c4c38ab7032e088c126843d01da141412d88e905ae0b4439f821f0ace02d4059882b141e06cc04782e70a9a05940ab853112ca01dc33c807b1149023e4158987073e25fc0768505049a065c11683150e5e023c2bd8679088a26e44308964888b2294380886880f716dc407407792fe23a420f814d009a1114225807b00ee28d42db84c90ad61a044d248a5905610140af87091891218603a89ba8cf317cc33186790982271c0a5887709e61e1c452443d8a0a23a449c873f1482087c2b3882b0caa2f5c464870f01de2c3c43085310b8e25943f4843d0b6518e666f8af91a090cee241831d03c10c560f281e70675023e24183150642079c0f04077927a24fc0eb808f00ed16b65698a78862b120c18a8321068207940f0457b92fe107c1658144888724e4221436d92fe08b44c18987156e065c111824d11d20be424a821f0ace02d4059898d12721cfc2828a4106da21041cf87310d6e04242d68c4f0af60fa431c85bd0b76227446388c111dd0db64bf822d130e2adc47481970446093410f856705f202cc24a80b5131a2904282893906da20ac46488ed0c7123be3d4892a8c7329042ee88b9161e247448980ef0a4e18e2476c5b90b66021c19d872516b62bfc077853101ad21a62db8bdb0b6518e61128c7886db141424a88e905ae0cec1b680870f2a16cc2db85b90c72235446388c1108e296a31ccb0f0c71203e29f85b2821b) (ReplayFast.packedGroup 6 0x2f24585852f0b32163a158c2ab056206ac15581ad14d2354a400c8d502be1c6c52d47f19276245a20ac23108291fae6b8896e8123217c04888788fc316dc536468d8416084c34647d9926624b23dec5e70a1d00ae4c2827b005510ae2db842b0b611e7611e86d504410ff647983fc8da725a43694621894e150c310479993da2bb2353c23d16311a8e35386a30b1d1dde3d8851c83ab03b424181d517bd1dc638b843a8e6f0b2403188eb19f11c7609883c518990ec666c80b3016a29e44f6816e83030ec415781808deb23cc6bf4699880a1cfc3198b1e8d2f284c3bb412d91d204b2327c8e913410cae038834f065517ee2f5893b155117862fd89828103178404040e7832e08b407345b591d616d231fc70514b118663928723067d148e4218522827704ec5a240959a62025222fc45f038d17562f58b82867b1c9438e833c8b2326144f4832883db17dc0f645798e860dca09dc2bf0f7e2ecc5b1813a8ae30b9c19d42e597f60b9226ac83b0a8620121fdccad07f512d629b8c3e891b1c7c51b406d80da12d20c2c18512fe19da16fc263117d0b6e1a088410f3905ae53c81ab08d503a64bf855d02d603a2130c72310761e72101c7af11ca1e8a0ecc9310919027611781970139070e20c88968303104c44b40578406193c02b89690af20604327805712d215e44c38571009d0606130894480af261c327805712d22cac36a856509de1ce434b882b030218fc1938c8280af1864595864f12d2015c47f86d50aca13bc39c82df077a0eec6a38799124624d442388d71b0a04c403a8983032e2f445418a790baa070c4f680c302ee009c2c881d880af0b6c4b48b2b0aca1b54277882b0e72060432782db00ae25a42b28b2b13060b7c06c86d51a8e13bc39c84d50c7d060648186990d2e1b5430c88d103021d1c45f88df108d18fe34c86970c3223443f88747125222fc49788df11ce287226ac6a100ea1a5c64181611506055216dc64f12d210dc16f856516561b5447f898300ae1a8406c8d4709de20ac46887390c7e211c3cc89230fb2186406c878517a210442e884d50ee109661ec825905b5193e16f8643930e123e5718982874b0e94247823285bf261c32182de882b120420a46438daa15944408a9b0c9e2cb41cf88cb0c86225216fc2df127225a437a89228d430bdc35046e9891207d236bc0830f79135e28b87f285bf0b7c36b8881130e24e446586d5165a0e7c17c864309ad1b5e2b88ba68c87159436a838b0e5d18fe36b88008487090c5a344bb8976190a088c9490221070e2b286d50c7e1b540e1405780ae080e1578986822323745c24057930e1cdc08883bd073e080c267813114f2114c24d854d0582015a267c7131056129627788d1097d04464b4839f099e1c4c49c8a2516561b542b28b2d0fd62b64442887f11aa171c29b8aa707161ce44178825094a044454d872e822322643d486e902222a843f047eb9016206239bc737130d15e63478578804b1644012815c8e6f10dc3f58737104516a638f85a88e6f1c4c65e88851106208438984cf197a25a4130889910ca1cdc34c86970b8628a2410c6d50aca171c40cc4ef0e711fae39b86990d2e1c4c3f547378c32260c4b484cf0e2610dc4108819124624d44978785150a234c4f5841311fe1b5441584ef129e174439b877109aa287206cc19901b1206641084371032208e4f5878490332a6c1cf872f11a220b427788189043133c4b48713197a24e44ad89270f9621ac43286410e8e28a240ec8dd0bc217f20ecc2db03b201d46a348019052200240cc713097d1bd619381b30de9203e3e18cc4901713bc415893911ba2894669877102a2171a400c95f126a28123f5c82b0ee51236425899480df1704203402580de00921d4c48d07511f4e4a486b28f7b260c249810103d91ae635c8b630ced133e267898681d707f407544cf85f2260c4d182af0aca1b545968ae31196133a3b9c4ef11a21d1c3b944cf873e22543978833154d03ae07582da84c32a6c13042c798320b1a1b0ca87099d0cc648d836084130cc4104476f8ede22f23dcc97f0826052e4bf822d02951a8615586a087f733042b983fa829703b40a547b592fe104c0768c868f3329e40274779960e057a146c2ab05191d8e4158d568e832f6446a473b8e4620ec50440078006001a35ec7250fda0d1222ec5c70b1d0da622e83688be3049462842ff8b820bfa090c1210be11ace0ab85e310b119ae3838a588b9725446bd4193892a064a16bc5310b41001e47488c9000e1cfc5ac400792fe260c0038987105606bc249870f119223a4116873f0b962d8410e82d71272299453c85a102ce14c407788b88b97189c45c44cf999a2f0a0bdc7b502f50c165af866b0f7a1af43598ada81e30464078417b8b9605ea146c3050519132e40c84cb1036133c4fb4731802a00346a247299456261a368c7410ac626622acc3b7033e15621adc7d306b509f613e8af6858f30cc16344c792d2131a362c1a51abd1b065e48c1084cf099c4c3464f8c9e261a19dc33b130d0b5e0cc82d68887110c4c2437f86fe261a26dc8e909b5173e2e7897e8c0318044c2424f84d2093a34dc3b319ad19662088d4c8b9301e451c45c5848e1b122d4c29913ad15b64b08984878f069434d42dd8dc60b721dac9bd130d060e1da8182864f1d0419340cf878e))))) (q (q (q (ReplayFast.packedGroup 6 0x91c39a874e804b065c1cf82af08a62b1c4758373130a0bf42268833174e00942988537004e0e7c157837312722612013c41312fe234c25184ef0c0a3264013860f115e19641414027924612cc25c4025873e0abc2298ac7082625fc25184ef089a20cc22782af06fe0e7c2298ac711d60dcc4c282fb05fa11341d7841312fe103c2048a97145e08bc376860b0482092c47881fb091611e4012893f004e01d429c81e105060f64384818b0db1009e4198442804b11e42458409081e07ec11780eb0e66096407184a902aa0d5c0138024916f125417c8340804f04e40134889835e29823f8c3b9080d019611180650e9d1efe3b28afe87bb057c46a83dc82ff2b6c0c2817e850f2de455d87bf0a9e1fc200ec39f003a0a1c405488792621ea4493487f903e071a2d0c493033a1682430c6e110c1210e633817e8fe32fe40bf4733932607ec39947df911226123eecce517391f0654487dc8f7f306c5a2420d841a2bf23dac26900020a5c475808e8c5723ac315464980f219220fec1fd13091b3e3678984873b29a41ce4571882215c22c1c583130d06660cc88ba8c2f10443ef40ad8766185a03fc0ad00fd031e1268087018e16ca096c2690259123639e848c8cd71f043354649838e179432445e185de283211ac2350bc11dee4c18bfb0a9e29ba3aac969116d081e0778125040e17d409288eb0a0a19844c1824d17011b5e22c86d7079512be5718d8685bf0b7c3e487cb123612ba16fc2df075a0a4416f87cb0f921d540778983035e0a143b1c24d0ec51d5648d87cb0f921a2607789ce85bf0b7c4bf8615123e25fc16f86410bea0b7e3e585c30f9225fc48d82de86031214180407f85e601fa2aac5f50aa919a63a48a58872b10a42fa8669072a1a2239acaed0ef5188e47c8d030a42057a30dc8c9170515c646984131a9612fa094c1291085148e1c285708117148c0454277930a0b9c13b45998b32055a2e4c93b0fe2057c51d85c8813307fc1a780988b4311cc1e18464887310e411945818e2609cc6b9450f9ae61d1a27ec97f045a23f226fc8dd13011206202841d11f213f4470423b890208ec1c1873489231d543b087a086df0f0c1b741b589be06d21fcc2b505d10e760d58d5302a90dbe0d181c885bf234447482de867726dc2c642bf8b761b7445e41c985d612420c4c97f1196143a05fc87f0739001e4c285a1000d027e04f8b970daa062405f809e83132ee43df8886817f2e5c36a8b950759027e2c0861b130e241436a897f03122c941d18a9b057e2c4404f89690c46280419d8985017e2934092836f0f6a0fe40e48b868c470afc5888a9b12d2062459283a3013e114c3a186228a3b13e428e49058c36221e4c18189164a0afc04e8b108b431c4c2d0458387460bdc22945818c36062459282bf1622261c2c18581013e0e8c50084428bc3049410f45d18e8a18fa2c8c4c1097a199a22fc45f0ba1108e1168b708633328c235430f901a1352186c83313e5085e211842d132507f62ae859102b9077e14582170685034e2718b748037260c00d81fd01a617820ebc30f061a075a069c0d303ba0c640ef40cb89ea032a1fcc74311a60fe42ee46338f12029a17ac98505ea281a23ac4050c66301a1a2c1af176d0cfe4c98887095102161a2833f108202144c1445188a211d426c411382261304373490392d22b0a478c2410496264a449c197045e0882448cbfb00710c163cd83048c0722444498994860b180c18248ef92722f5a405c2e7101523b629f81568fb31f644bd485d855e230238dc939169512462488a62827f030c42e40ab8e3604fc0a980aa82a3054434b4029908200a2473c5eb0c9122d63768c08823723ac5774043873e046a017c043005e0552311c62311d622d22efc82b0bbd1bfe0ab871f0dfe1d6c57f48e58a6a163a46fc62312d200b246cc46f05d6125423248d784f62622466c2730d4123061cf8728917f26141738ace84ff1044001840681bb037413f48bd8a76291245dc0e3195122965ea89828daf1b5c4c1485b91aa216a301c9f516bd00fe4bf841913da03b401f447d920a11f4301488b8a0a24122b8c571130d21a60418c3a90cb0bc44b544e7815202dc4a243278f920c9c3e5873f04c6232c686436f81620dba193c6e1130e3174432832709ce308c2f8898290cb320c2e9486192fe13bc611485f89f219cc0fb43a5849610cc1d247df883e234c3ef897e909723cc681428985120d2c19f4845909e15ba2eac7c912b5133646e85d4886b08b42664427884e10d44c9484382aa27b46bc48298f622f3227bc5eb11962aa20fac24d03e906d627b81b4904723a42e54805930a0b9c195409980fa0262075c19701d51dee02b897e8ec7141447c84288b2f1f2c2cb46978d2e1dea369c7250e460d0a295c52b0a7e27fa367c6030d7320b4397427d8a9e260a106c27d177a2e4c1068b97172a27645df468d93c61a3230bc19d0c2d04ee367813a87ff25241ff46a783362012347c68f0da50f5e36a86a6825b0154096432b8656261212cc3d704b118a63b18984805300a44c340d9877a03620d9c7c903650f2649b8628851b0f24146461b8d72186a2b5c56b0895164603885908033007400c8184803f008c00f818484ef261413b834b0659208646f8ad0903306ac511480b8aba0d0a19ec33d146d201604189ac8b33) (q (ReplayFast.packedGroup 6 0x1e7c38081530b8d07be11681ee87bf10ac3f043dd8cde12ec3334267930e0a9c13341338f2e260c0998bc4862b20ec18a41338266261a1edc38d075d04ce3cb813283b325740ec43a3996a334464983a287b317ac46583dc877b183c5b943b79b7a28c21b2cdb507190d7e6d98d8705a905fe67e89850a2a02546928d2706be1b1c1b2817f07f50ece5468394875f0ccc5cf43619b1e0d821d1ca7114fa204456f8395868e36d45cf8a31066503ee2f680fa86ff286c40943799436369a1b0ca5d1b4d0d5e68f8d34868f37a43db43419bd22922199cde90ad1094e51f8252858727bc161432f801a17fa119c42d04650c8e46b8984859b0b344c341e183c2261a0cdc60f07f901b60368984803b008c00e4033833600ca11dc417047506661db819884b3235412c815e8183107c06042fb995a0bea18ac8290f4d062e3d888d503161012182c987056a160a139c98504e605bc199832e84671264119420d841a1dea17eccad198215cc1b042fb996a2da2176c949161e235422042db891a055a16bc39f05420de2166c3a31a590b2e03e834f13dd0b0e30c82da84a710743d1884104a50ace65b8866847f15cc11f4293995a2ebc3cd8b9a8517121c232428395b60c12105c3b3041509663858862848b16f42dd8886848321744c3421382ca06b206ecbfb01ba260a107c72311d221ec25e855084170bc42378a14840f2d7c5cd41eb8e1e1f4a06ecb5501b907a61df88cc832b0a9c1c089d4831717a404941618eae1dba0a5c05f00f200142e440b78e7a02da0a0ccb90681038e4c18bfb0a9e0c5206ecc03194d030613d82cc817b0bac2cf40018002260c0d98bd51309000647c871f08b2115422b83cf130614144c38001017a06cc21d8985108231843af884f01061da41898340817b261c0b38a7880030a6400087c6816f1c143f1406d9056110a02bc97f082600f2025cc1519361f72012c025130d00ce04182ed00d900963cb803312fe049401281028093138c3ef4025806625fc0928197165e2c042f88181017a00941cf82af016a02dc05989ed11d62af4024841b05ce2224159812902ca037407085f700ae03042fb820b03d207ac01e80a10aba012a060c223047a08dc4b780c109160dec4c940c1818205a44608a0f15ba038c4a884ad10e62f8c0ab40e388961c9446a8876818302844a88a4310e61fe43ff88031242036c26c895d0aed015e07084830d1a0a12025c95105260d1a024c03312fe17c409280b3016a009415789ed080e26140018713157a1e6447580b7032e2c040c088c1141e012438989851aae1f2c3e4805680932b8c0a58285045a03b41268145007a13cc1628049152605040258195127201dc07181610f92320c48a80c082c32614191814310ea134a071ca0f01c625fc000820681c7055c64187470bbe227c49140c181de0e5203bc9850f960b5a02bcc83040e1e5a019c0330182015c03b89850b6e20ac25a8aa7016e128a019c057004a00cc0608077130a0abc20380030e26009c307805111d61e5c1cf80e300ee261441580250066009c02b8797018201dc157805111d605840128033018201dc4c282af080e000c389828b05ee1eec2524161816602d40aa8165035602dc307898509de0fb42fb8161049a285c0328667047a19d40e386531a8e1ce44a585310bae12e20b0c60f18d5038e59984a30e9e093414180e309de234422786f30a6217d43b940e385861132060c03300ee261409b8ac7018229e414586a10f76133a060cac7073e0abc22940bd893a092c2198b5c80af1e5c15780a9073e114c563822f043d00ce26d8077130a0eec1de8a79017a2a0c50689ed01c6015c0c582af009e20cc475824d0426083c4c28a0d043e030411e816109de113c2988033130a0b2c2a98b3118dd00ce01985070a82055c3a284a08427183c290420f843e030411e89850b8e083c307885e841f12d40af418b87760ef453c80bd150628343a74057848e015c3a740e387760ef453c82af093502f615783bb077a29e424d82af07760ef453c839f08a602f4419807507760ef453c8ac7094626aa03bc07708360e7c15783bd14f20dca03bc2af004a106c1078077141a120c0cb89c305ce0e7c02888eb06e6237c53c83ed01c61a342fb872f152a20cc468818a841f234455085d313861b8415788c109de078405b833b0b0e14bc3078747182619242e341e1873e2c9a013c2af086e1e12012c2af0822104c50188d312fe009405a80b7015202cc460802708360acc50681ab03c226bc4dc853512fe1b8427788eb1a56030c2f286db1952057c2fb86f283c3009405a8027083606ac0598a0d0566104c4bf841101520abc46088df11a6280c241819907da038c3468240804f104401288df082602a44bf82af1182103c20488d31406065c0138213041e091415788c114060782122ca7903320fb4120c5f711d6062a109c197055e009446080b311be280c1118a0d03c31a8438985708317065c111823d09de183c379874f170202dc22f4027930a139c0548197118202dc553824d048e084c10588eb004e084c1258197016a0e7c0f181e503ce07ec1f6854d14f20a2c1a382450e5d009e4dd8075004e1a8453c816507da038c34685f7127a1a4427f8c83099203ae3078282804f0f7c1ed81dc804b280c1cf82af08a60dcc5638985004a) (ReplayFast.packedGroup 6 0x127c0f2839b1202293c14487ab0b8e01046b58bd683ab2f9442a8bed164a2ea430e8c25139a32dc2a78b69032e33046408bf114162d945f087c519ea33dc1168d3b11e636f465683fb0ae6195438788c91a0e189c0c88ac1170234446498cd103ae26c428d849f1a3229f40ff81e50a2a0d8c1448057030a08220bfcd8f06f205fc1a38b9f19b60cca0d0cd410739065607387cc830f11cc24982f119a9054e0738153130e039c01e88f318ae22043a183810935054e4bf822d11e61954313821f130505062aa8951041e054c2b087c681cf00f40718983028225fc0928197045a2a3c2828285049a07bc2b3893911f2261c17382a70702307435b810901ce23545a54141807a038c47c8987160a0b9c15383810ace307428280e7127230dc28288f910561c3c46e843b154e32f442c8acd10da23543168cae822b13d465e40e7816a02cc153827b13da09fc09b83b10e4a10ea071c03d110225fc4c18197050a14144c38525018b0b9c126822d0e1e24e40cb81b3105623e44648a0f0e7e023c56087cb0a6226c43f481e703ca0d4416140c18e7e311201ec03d0f2d025e173819480ff0d7c14e40579b220de42ba837f072900ce09b8a0d14f200ca020c9b1029a26d41008186807b33f45888c8117ca2fc442a8a0b184a2d945f6807f00ae0314592818f175218741168985130e0e043e28cf50a2e038c479803d00ae01fc06288f30a0a261c41d8983032e01043a182a51aee29ac38b81a10c4e047c3108a7914ed010602b807f018a260c0cb822d130a261c1c081150ace02cc173872f066a15b453c8a69012e019201ec27705ce01043a18bf5054a315c4c180e7019202cc1b58a7914d2037c5c089b1029a26d401e824b03ce07942108140808326144c382e7070209dc062849b183a159c4c180e7008209345c080998c4e295a020c983130a23cc2828109149e16fc04c815d00821cfc464850914d6258c29e84050eba1ebc06087d881931a9c211403d930a00f406481448343260c116821f1702159c53c809782ca025a0c8c6270c3e2e0404bc24d012d04564c3838117460dc4177842281c704944c382a7130a10540628505045a0e0469d8c2519fa33045f281151a22146c582827705ce1fcc2b380b3016a1cbc60e83a10736260c5fd854f032e039c5c08b0116ae300c55d824d010a333c08486b7149e366c4c887110b7e29f404c8363030a057440880e300820acc6828d190a2a08ac6da8341173e0ccc1c68db31b42363c6c380c101da0b8c399413d8a0a08b42e58aef1306220c10f8b810b8e159c1268a1e822b23cc282822d1076260c10f8b810ace093404b85db0c3e04543b8803a818b03144c240c98aba0ae419640c5930e02c40648bf5054a25e421189c105e6031414f40c9930e02c41c0844d17460dc41778423034229a40cf832f01921d3a03fc97f0f9a1cfc02b8985130601fc58240fb998208fa03fc9870ace0e04153807f0a0a25fc47988cb0c1e0b9c60e8c170f4204f4282897f09de12443d885cf07be057a03fc197130e2cbc03f85e10769015e67e8b1119022f945f88c250f8a282c5b28cf50a2e261417e80571b0e03ec6de87cd11e6232439f897f172e22e41168d3b0c4e187c4c1854f043e2e0455b8567049a2c9404b818f1a22205428d87f713222aec1ac8a7d05f6341468c85151b1e0de45fd8c8b15b60fec363872b12aa36dc0bf829d1a3505fe2ba8cec81f7015c6c38b1119022f945f88855141630945b28cc1195a359c67e87c519ea145c4c28bed130e34ec4c1854f032e05fc28280fb024a2c045c081ef049a092c05980b517f6300c55d82fb196a34140c88d1119a2324c28d8d1914e229f428a8d8f06f215d46768db5010a366c6d08db3071a1ac45cf8b570665021617385670476049409083c5093e336453c828f010a0d341a487e5042e101a0c8c5670a0a20ec2538b090a8a1cfc66e40fb97522c440bf8b25031e18744c1854f1a76015c6c3857319fa32045f28bf110aa282c6128b6505fa32b43e28cf50a2e26146608bed12fe2e5433b82e5050e0fec65b8baf1a0a1b241ab8a7d17f60d4c04a8d8f06f2146c3fa872b14e225546db85750a4a33b46d98d11071a03ec3588b9e82ff260c0cb8987130a0c1202bccfd162232045f28bf1141630945b282fd0f8a33d428b89850aea015c6de87cd11e6232439f897f172e22e411689871a76189c30f89830a9e087c55b8b810ace2c941268097031e2fec68888151916146c3fb8b6f15b6264417d83fb14fa341436486c706c61454395837f02df36441bc83f114620a74358868b173e1a6c1994129930e0b9c16640578e7e261c0bf8125045a03b44c281d500ae260c092841309061cc411680ed032e06445c0821f03c626d405a827913da04a41f282ef056a08e40b741d58c1e13bc0bf88f3024a08b44c2898303aa2e0410f8075049a17142b38d030cde18d426f8d0e82ff261c24789871a762f94588885517da30945d48b9518ce25fc33b82870aea26144c1854f032e05fc182c07f01622cbc1828a0c82ff33f417d8d05195a32d45d48b1118ce19dc6408bf1141630945b28cc11ace15cc3e28cf50a2e2614592818f0a4a0b945fd8d1119a2324c1fd86cb0a360da40bf820906c636441bf837907e2152c1a08db307b5054e28288f30aaa2544391883b0f8e))) (q (ReplayFast.packedGroup 6 0x2cf440d8d38800f261c3cb80670392260c0338495000e052c56581a6800f1cfc03380071306069c5bb82f9092a0a342cf8001024a141447c802d1192187c0778c630cbe14bc2e3858f047a088c12680c70b66094c29f84048563141447c848115ae1014158883909d629fc2dc82b904a6159c418867b0cfe021c58d87a90b5e193437342b191f2120456b837514fd0a360c48066851720ec28286f516460b2469b407992fe01e402f8c7911ba18f2113c7ab080a171c47241f189d60aea0c4c9850a7601b205ecb1117da34840f88854800f1e5c003897f061231740334007930e0a3405e830900ce24fc16f8983105614ec62e818908260ee409282af0fe22ba45808323000e089c185828a831312b40c4428d817a0c2403382df095a1c3c464850f065102f60338309130602f20c9c295051a064c1ce82b1016a2e9a05ec2df092a20ac29d844305d602f4188c8c90e7e1772175c2df062220ac29d844305d6345c1a8849513de021c35e814b0e1e20ac29d88c90a22186c6b98c630cbe2dd42e384e30d46339c0f543299056252438788c912e613746744323824a104c00187f086130ca44c34227824a0e9415782f106f6089c19189930fca0d9c184422786f60dc41c188f1044e264a194c983034e019c347898503920494580839f06470abc178837b181e04941d282af05e20a2c3f28ae913260e0c184c23707dd0a2e233828a853b159c2b28a2284b725fc18483d283ff25fc13183d2839321844bf41878a362eb2071c51b0fe9019e033879681831c8443940758aea366c56f8db50fea1454538837f030d01b64c281fe80cf038c03381250131019e071822d00da038c4c3806713920722033c0e3045a019c036c98510560b7c49c806d0c0201d44cf80c080cf261c46480e3114a303403380f18c4e33aa033c0e3045a019c5db898280cf261c0718477016a22940598a751b0e2dfc6068dbd162232045f28b1d195a30945d08bf100ce34842c98b65191e063c592851b05e215d46cd8d3b175223ac33e89cd196a324402589830a9e2fec3778adb175e0a4c3fa813d0a0a29c46888c93018a29f46ad807e80cf03c431780b100ce00f408f8c3c830f0a746c7868a81c7038c26d897e81c7061c4bf80e3130a207412d4095972a2f9404a8c8b17962c92071c0e312fe1cfc4748c56864320dc3ff84f514b5038e4c3832101c6260c51182ef01662d5a190c987130630e4172cbd5016602d42e0418792fe190c4c381870eaa0b920c3c97f007a190c4c188eb030d096e4c2894d0e1e20ac49c80770e8d07e62e3888f04b506fe5418083037e07e2172c2f905c90c1613883bb04fd0b962388983032e091c26183bf078229e418c84b11506020c17242f38b52055a07ac983048e065c07a42ef848e064212dc25b0b8d0b960df832085132614241828912de0c8a171c1fb0dd233fa15dc5b9057313ec3bb42b39306127c558418d8702063214fcbe5172a20545b7428984620e42143c96502bd09e64c282e709060cac45f815c80e326142418071069e0b9c194423f905620cc40242398d0e261a119c5b90ce6147210bc987055e02c41d383728413150c26c41f39b6a022a0ebc7471add062659a8688812b2ea404a4187832e261c17c8495133a0efc1e08a79174e1d0c6b7416f816602d40d041538212313a0a0cb3313b902564bf8b950cee210a020c2b31a0900f63cb8041028200f449c8095115a187c3128c8310561c3c03b8a4102ad025604a8a5681f729f46888d6902dd02560a088b1012a04944c18153170102564bf8505012a16e433984e90eed02564bf860f007a01044c3897f03ae2204153809501f6179c337818882df36441bc8cd106c605bc2ba837e82df31cc0b740fb907624e43e188090a0a277462585671665025669d804119f6330401e897f11022f94588885517da2ea45ca8c67184a19dc14381d7031e2c9417282b31a0a2fec4c1854f01f61b2468886c7012a32045f88a0b16ca333c1ab8a7d0f8a33d428b87f706c605044c381f30a0a24e447c857512820dfc4cd872b1b220de46da88af0e96061c12687b514f6320c4388a4115fe197c0ab81430b8e057c29f85ae830f15d449c81871b0e2acc4aa85371b660e343588b9f066607fe16f806c83e7141447c81f30c1e25020f9c5751b3629f449c8cfb13361fd428a836304560dfc6da808b0f8620241f9872312a213540af408b9b363444363872b1b221a2c1c686b1173e0ccc257808a83c722c442541d7807a261c4bf88810162260c12481d590ae0644222419591f2269a0b7c16f053a361c0ca4199874208ca0cacd8f12aa346a0c8c139016a1d3a0c3c9830322350453c8186832304dc0cc41879306065c110821b141a2a0c04181bf03e5050647c8509028200f40208983032e0a140a9824d0a0a1ed431288b31146320c5208aa30a6201b20a9c24d0a0a23e401e8939008210a4415870f03661b4403b8156828325fc0cd40e78be63562020c0e711e600f44c38041032a25fc1168153016205042828983032e19540628627044501fe408822b076636d45a8807e8083261c073803d12722c4461281530ace02cc05a80b1164a063c0ca897f172e260c5fd8cbf032e061c0ea89870702065c4bf822d127223cc32a870f11921cfc313819115822e0415d81d713620934125872f183a) (q (ReplayFast.packedGroup 6 0x14d418f818514da08f404f8b9713f232346448ba913ca164c09d8ba116ca2fec65a8c8f007232440258bab0fe6324c5388a7d10222b7c6da8341173e0ccc1c6868b1b1e356c3568b388087001c4c3898301a2028c0e48987073e00b417389830042127c14a8c6d0106010c091811f14d206b406682d080870724464893b18e2052c2e380430ace1432021c02d130e260c49d8295093e31b40438d3d06a2051c14a8987093e31b4041808703920e7c17383c901a205a427c8049008616cc41380f90de2019a0a3c9590a6a0c7c355855e820f23c43f540cd83521cba064c93b1192283c63286c08043052c01040ab8156171c12089b902be150c56e84d90dba1b8c41e832080430084049c4ad141e03243e786bb01de2f243404021930e260c068802108020fdc201802d119224ec1738093130e00b41738983005e008420083f70806232449d8241003a07841cf856701660124397838318c6245c2e381710a6a2b7462a833b135e08f406684f30446051c53c8107049605740ef40938e7e283c479850502fe159c63185c7012620cc3948c1d18822e2426c8b6b0eb214fc35940939192318c2e383c912761a6429a8add18aa08f436e80c30446024c126847e82ff07bc017415d99720572017c93b12fe07fc37084f70a5e158422e4021930e00844c180d1095a07fc0be8021095a283c0bf802f020505fe0108987095a00b4464893b02fe1d1c2f18d7315521d4c2e3833b0ace0e7c2bc417f804212b4507810282fb1cfc145410381922dcc30f86ba81a32b54597812707a500be46487510a1d00866de8007005a34ec4c38d87184a32b45888c811a22146c18881c913062b54592818f02fa07244c3898315aa001c05189830622258c39f81c9130e00b414a849f18da020c04382e718b60d4446483c91276040c413830d1182159c017802101a2019c0a885350b6e157c355858e820707244c3802d06a20e7c173893b009226fc29a85b70abe1aac56e8a451886008408140a38e7e028a0beccc10ae6295c3e686270c3e2e5c4ed8c89191a164c4f287db16ca1fbc079cd67182a1fcc53880f3105633f417e899114fa2fec6018b6f05f6356c0bf40f38392261c56a8505141e258c46483c912761a642db80f30ace040a079cadd047a1b74111824d0b6614fc0ab870504da2b22051c02d130e00744648c6303921dfc2ba8d9b031e2c946de8d8716220ef45cb81b7184a32b464080a3191a27945d08c890b262d946478d3b17f6037465a8c9100960e8c5d78039178a2ea2033cb01052a127c636808705ce316c1a8834d073e2b540b485b909f2010c2d980c70dd607d421c8223040a08dc2b5817d132a13d43d489428093261c4dc80490426310a024c4eb1372155c32f402d927626140e0853b10562ce43e585e30e8e01246994007805a001c4b4402d80ce260c01680f3130e2b8c0a540f3805a019c0c48007130e258c01689831226246c48480670296064c08c862713a6047c5dd8287041623ac0794287941e048c31389850c521c4c38186c102c629a453a84950d4223cc17589d08327019c0038983005a261c0a58913051a0bc4105819305e211ac05a80b3092a076a0c9c8eb0be621e4260849511b225b41df850514f23264331418992fe1b8432340f38be603cc5f3402d800e00b40338399005a019c0c489871306064c17241e98a56055a0c9cabf005903262e880ef01e100b6033802d000e12b448d8a0f01921744078c04502ad032648d88ad0c7e03ba016c06705a6001c4c382f9130612544b18913123a246c4848067005a03244c382f9092a0e7c0f489850c5214ec41587090e061c4c2e3819301e2189c091811f11d60a4c2c68b75188616d4155863a81e318a44c287031056116c143852b152623ac16540c98e7e032408c862702461b4447989d105d6076c0b180b30dfe25e43b140c985f2125447980f111b225b41df8a79019103c64c2862908b620ac38182870a560b2c549402d813200b439f80670312260c003898715aa0be424a891d1236283c52b85050c3e03c411e89710446159c12683090b6e14ac08480c702ae210419e43098a0a23cc39f88c90d3210142be8c4115fe031c32242eb91861cfc1e489850c5214ec41582930eb6053c2278c4115fe29ac36e86790d790b2e07782938ea61dac45c41e9930e0e7c17c849512da07a453c89f3174e06b45418083062622da078c007130e0be448d806701e214d42db858f08b503c64798a0f0e7e23244c38699080a20cc34b8c4114d61cb438285670b3101d60778a56805b23240788c25195a2c446408983000e261c56a8b25031e019c0c4801d092a0be41658185014632344f28ba10a36361c6888d3b12c60f246de891d123624241d68ba9172219f42c98b65191e2fec06e8cb51922012c18486e112e22e5c2b3803905262ebc4c88a7d05d601d468c8d0519fa20ac0164309919206241848b9709de17ec2f5860f11ce171c0e386750ce214d44a985850d6a2942184cd3b1b0e344428d8987003a125417c82cb030a23240c78b25184a2c4401c8293175e264453e82eb00ea31c468c85c71a0a33f429d882b148a11da016c9b900590bae4e48bd483ff25fc266870503fd0a1e4c286290a7620ac384828682a3236c0af870b02a10b2612883a881e7285c2c88878805b14ec4a48b4b01e6) (ReplayFast.packedGroup 6 0x7ec3898849091211ec4d88317067e04fa010c82b0f8624e468a870f0e821c3c49c87c312a223240108a0f0e36218c1ea81810fd21fb452d402f930e260c56a8099045a00b4111824d0a0a20ec0178545094d00b66128b11190200745f28bf1130e00b405e859316ca08b40928a8f164a063c4c18bc5175219f44e68cad196a324458e8ba1191e012c668822304962c042a7824d03de02cc05a82af1a22001c2ba8d3b00ae366c5fd86ef15b62ebc6498a7d06c62044042801d130e00b40f7822d024a088c1268a8f130623242b3824112721c3c560807f18e22f5c2e38633149d02164c28d5b04760b9c1bd822b1b6a0d045cf8333071a1a2c6c78d8701da104c4f68ae90e6501fe05980b5055e0494116841313da101c00183e303ba1a340f281e70b59015e50780b504820e7c14a849f0a0a04841c987b5010a059c4c2805702ad00b6464802d130e02c41168a8f198e048c08f8ac50e8601d202bc9390e1e320c298808900ed00b66128cad1622320400e8be5163a2e845f88d210b262d94647818f164a36f468880070aea34ec4c389830a9e2f145d4867d139a32d4648804b19a22fec0168c9314fa0d8c03f8099052a32b45888b25031e00745f28d21130e260c5e28c25175219f44e68cb519022fc42c98b651922153c5fd802d19262c745d08c8f009636f41cf8d111a761cfc3e6808b172e261467e8d5b00ae146c13580fa80ff366c03f8d5b01321c3c49c882b178a23ac507822d0446093428281b3018a01dc047408b8e1e232449c8ac11056261c116821d016602d42b3849f141e0ef45b98d330c3e13cc641814501162ad421e83e105a1022e415898718e22b3415b857f0113355469e407f84560eca03ac987073e0d52033cbfb16222c946448a5e80af006400f880a808723ac2e981d6805b2c445d78adb1a91007600e809280431f3c2e8401d805a20cc41589850252063c592898705ce146c67e8a131a2200842ba8d3b184a001c6568b111902232439f81c911e614144c180670ace02d4059807517522154548867d191a164c4f287db16ca323c28b87f3003a0bf44c88a7d06c6010c09280571b3620445c08483049a08fc567807f030a2fec06e82fb1ab608ac6da808b07f600e45cb86e10336078c18f898080af0fe41ce4043930a04a45928d110aea34ec4c38c251b7a1f345cb8091130e02cc05a898502522c94173851b19fa344469d8c25093e0e74174821106d60d0c044834b030a04ec17d8d5b00ae1cac02186c68123366c1d9822b1ab60bec024813a808722441fd401d839220cc41589850252063c592898705ce146c67e8d110aea34ec6128cad16220e7c0218241118200741678d9b1b7a1f341a18b97069e061409d8cb51732264453e8363076608ac6ad8baf112101d64c1807480cf07240f781c914ae189c28640498032007c13c402d930600b4479804900ce159c46481c9024a0084209850501da2e04126807f0d3214d42db8c5480ff065407387b8808b187c0224067805a07bc0e4402d930e260c06888f314ae1424464862712c6019c2b380b5016600b40e486270792141401088f30b6e2b7408e823d0dba20e4111824d0b5e14fc07781670e0a0e7405387af0f06032a016c699130e260c52b80d11b7a072401088f30a12189c3e68b9700ce00b403acbc5039100b65d4873f005a02cc05a8c25195a2c4464089db191a27945d0818f164a32242c98b65191e258c1e4800504fa2f0409d8cb51922012c5fd871500720a0c03a8997057e0ffc3d6860280eb32b465a8c911926334469d8a7d06c6261c173851b1a2215d467e8d5b00fe03ec6cd804307f5019e0e4850c80932f1412d404383060e72016cc4712c6283c46483c9130a070429d82bf0f921f2c52a86c101de294c45c88e3103d00864c1898701a200b4525802102962544292804303c2159c0554021930e260c068802d0042072425680c902f900860e48987130600b42568a4b004224ec03a81251192283c04880670091024603a802d03c2292a024c0b5072e29e40b38049055901d60168043895a283c02140498b02055a021c1030e8a1d1c0778044805f02dc03a402d930e260c068802112760f2446480430e7e012404f814b18c623a401785c7024a283c28280a30ace00b40a58c630b8e24ec4fc823d063e089c2c781510d2e14bc27582b90e0a192c078402d805a0c7c11e86dd0446093452785b3163614fc5648705011d00b60a588c918c6171c474873f005a0b9c1e4893b09020ac40a8869917122e3c27582b90e5219ec66c8b1b0121028e024814b02fd027e0a58049039207bc02489870042260c0e4812501a2010c2828a0f093e00b4464893b0ace02d4059809f0b6e0c7c11e8223049a031c52785b3108214fc0338ca4813f072439f88c9080a054434c8b37188205a439287291016033c66c406782ca32a40618c5e809336f439f8a570f9a311c313861f172e052c69d8d871a22001c016851b008615cc6608cad162232044ed8c8d13ca261c4c180d1031e2c9464485930fb61fbc6128b6501e5010e003802d0a36261c17388c91a22260c068818f164a008469d893b1b0e30946568b1119020e7c00e8043055e09043978c4306f6096c4dc8383024a2c040248125055e0e7c24f842f00a234f4206834d020d01266cd814b0aea31c44ac85c702e2)))) (q (q (ReplayFast.packedGroup 6 0x25fc08c82e70702091c094814300921414033812b1306001c4c388e90e7e35bc4bf804905ce0e040a1801902320d1424b823d01660c7c03d86551276192c0f8895880cf0f2403389630106185c042807d17fa0af404f8bb712f2038411e836b12ce052418f80e902e61bf436981f10b1e080c2fc8ad681071cfc474812b000e0e0400c89830296195449d865d0c96039c0f88c1d12b22ff407c831e80cf0f2439f88e9000e19440b0882100ce1d943b6852f0d2a29ac2c6883f048901f61e48007130e04ac55085050e7e23a41738381017a307462084910f561d943b387af11720cec32d81f9108e21e200cc0190c1e2f4a03dc1af14ea236200cc12b130625fc024801880cf23ac003873f088e194438f87be8093261c0038aa10ace0e0424d846317fa21042b085630b99006600c812b0073001c5508524803f16dc1044019975208345888c8110aa181c6128b65000e261c0958aa1016e146c688807b19fa135c17383811a762e5c4bf88eb13060b340a1818f0a0a019c667803714fa0d8c00c80d70092010468c85150242366c0b78d410342118c3a681ab02c621042858b6b01f9006669d812b000e261c5508c251622320442a860716ca01ec67e838105ce0b345cb818f00ce333c01b8a7d1752083405b851b1a22135c1b18d870aea33b42828b2511d62fec4c180450106170c00c80450106170c47583310106011450782da8033048c0648515173e34641998041019a00e456f8019003e366c2ae849f04ee0b0c03e81848093063c5928b9717522fec4c18b11009200e206bc007130e2a841c082e7059a14140a181af092a21944b681db077e29e40b184630e7e142c4208b6b02a5020e69d812b000e261c5508c251622320442a860716ca01ec67e838105ce0b345cb818f00ce333c01b8a7d1752083405b851b1a22135c1b18d870aea33b4592814317f6260c0b1808301ae246c0d340d78d2a14bc49d851f0a56021c39f8983092a001c0958aa10a0a23ac0c582528107048c0648515173e34641998041019a00e456f8019003e366c2ae819704ee15b40c2815501fe0aca03dc00702562a8447585050106035c3ea87c901de283c360807a81af020c02281508107020c49f80070256261c1738aa10a761a543e589250a3e20ac0038087171e1414475873f0586094c1a8875d0fd1020e0a380070256261c1c082e702862a84282898311d6020c16f804502a2260c173882b0a760b7c48e851f010e243448981af092a076c484850511d6035c14c82970a7623ac456889b027a2b9c1768b0f07a22dd206bc2c304a60d4418d80d70fd21194176870d079622740af81130279054602e8a0f02ad051e4758508810712540d7898705ce001c181808314e61d0c18e82c28287261c1548d22827f20cc09d41239b0e15d4091412184562a342ba812080833304020413d8a0a17140f68666820714ec08180fb0b4a16742c541038ac21a542cb40f3930a20bc4168825127e174c3a58c831306047c282860f11d6158434a80f30df624942958087171e252c0af86f70286040c38c85c50f3e0bdc3d185a70e8619b45998d1303d901ee00389b90e7e01ec5498ad6827713242ca412f92ba231c16e412b930a01140e08290824733b41b08121819203341d7411f92c6253c494411d8b7215ea083c941142e1482081c1430e321e7c57f8743183903ee07d815681fb18ac54f40fb8b862daa07cc23d176d03ce3708b2c81e315cc10340e791e614140bc8a6a81c725fc0e387bd02bd0376594888c81a3001c1508aa7073e1ae200ec9df003a260a067cdb5068103366da83b6819732dc64840c99b7a0d1a063cc150fe503163ee87f480a725a402940bd831a261a05bc35b19e902ae3e28cf481130f0c04440a7900e20d4412817a8147170c61440a184ee07f204fc2a5055205aa030c559032e350453c806080ff1b8403f4099854210640f783c5112d02166a08983048e0212049c6710cea21fa048c7cb06d9021604281a08117278442a40898546070a042c1ab10d101fe33984e911cd0186258849f0202091c0df831880af09440cc4053847204ac222812f047101460dd81b90649012e44288e9185d00de688851b132100be5888b251941001e0d880070f2d00b64a889390f861f9a00ec23105c5001e00e80070a0a1cfc4748260800f00744c3802d000e25fc4408985042e20ec15788dd09de0b9c120839f097e310c385850507be071c15d8c4b0bce27f200ec01d1306153c6128be51622001c5ca89db17da2fec6018abb19022fc45058b65195a32d46488b1d1742323c025897f1102261467e8b9901c6261c0168d3b1a22146c4c88a7d06c600bc4bf8881130a260c4c382e7055e085c1cf8c43048225fc440898511ba13bc39f87750f1a1e1c3d987890f160f7c23a8c7502ea25fc24f80370142014c30783dc805f00f417d8aad0262288c17789f91ab62c94594818f19162b6c1fd86c70e5636441bc802f046202cc4c18255048e127c1e2843109a208040de80fd11ee3364147871d00c2095c2b5402f9b3615d440881f2805b001c010c97f0f99001e00e8007007a0eb2003c01d045a00bc0928987151e260c003802d03de088c1268567181200844c28b01119223ac09e89870476092c05980b5055e04941168181078a0484028839702aa10341bd82ad11e2) (q (ReplayFast.packedGroup 6 0x29f41b1803f1306091c0038019054e1c74080840b003900fe6cd8811007e361c00085751a22001c56f80cf173e0ccc1b28307119636cc17082d50a2a346431c8cfd127230dc566403f80c227b403c82888057009c47c8019000e261c3cb82a705ce0e0405e83030286141401f82770092104413d848313da01c4015827300a2072c0e78a0d02aa01941f680b7049a17dc34881048093001c00c8027130e025c5828567054e02f44208067024a01244bf40678032001c0138987160a159c15380bd1082025c0248027000e00644c380970f2e25fc49d8505160a159c15380bd1082260c5c0824d02122c4c4ac40498bd61b8449d80770e9614d422880490d2a1aba01fcc5d000e00640138987012e1e5c153897f024a01841168505160a159c05e884111f2260c5c08b19049a042458982ed1142228c5754027804e26140628983032e000401f85d30dc200644c38027130a1a3c307874b190601ec44f895d00ce2f1406c8a230a26028a033c985000224fc01f85d30e96320c08f860f0dc200644c38007054e14ec47c810700ce04dc0518b33029e040c0504067807e23e43078107130a000449f85d30e96320c08f8019130e001c153853b004e019c64c8b330142053a062c03d003204c40038987054e031405bc983016e1d2c00c813111f2065c14e83d701b229e423585a30e92131a062c019060a001a05bc019000e0a9c098841112fe1df43dc815b02b217bc00a80b30869028e2e9898519061b8449f853b0ace29e409d816701e6055a050c6650992024a01fc985004e261c4bf822d01da237c0038019082204940a282a71306065c0f780b3007e0b1413f4027930a009c020803d008b232c49c8c370032260c0cb83d7053a2b32020c74b1272299c1938bc90141009e4bf80a30d1e2614022853b12fe08b400c8125000e10644c3893911f2260c5c08727178a087c1268567004e22bc44f88b1161e2bac2cd8040804f00044c28091004d028e01e898300ff1e5c5e2407b8e96183c28288f9127e14ec37080190122248c49480a301f6069446288cf10721ea44238c01053a163a033c74b0dc2001c00c82a7127e14ec2b380b5016604ec4f680f305e609fa030c00700320a9c1818b05016a000a020c82b036617f432f80c318a9009e0d98b8d00f5000e00c800704f627b413f400180c225a44c380070032000410a837d18720be40d180b3016a17041808003086e04c401382c901b9000e0008061130e006461c8007042a2a844c28003054e0be448d891d121220b41cf8c43114e22bc4b1895d11620d7408380810bb2123c5538c371566171c0e3804109d22cb427c8a6d099613143eb8114800702cc00c80b50b82001c4bf8002800301844b4800080a723745664001803200044c381310d0a01fc000c053007a018448e891b003200044c380670143174c32f874b03d201da029c05300c225a4045c97f0759014e030803d12d2014a030c79700c2006409889870d0a01fe4c18019130e04c40d18b2900f20be4003851880f3001c00c846080cf00642474061930e00640338c390ace001c10a8833154201844c28939154e23ac46586c300321e044c18ae3005e2aca033c007130e006415389830892018401e8985003224ec000806680ef17ac465860f00fe332a033c6e10ba6197c596832711f2232c307874b0146041c5e4852b07b101860038987003225fc0338aa1042a30e44c280b3016a1704001c33700060b040304067807a014e029898280c300644bf8007066e049420c8b7f034608b427e8145021a037c23484851315014e4bf8019130e049462c81af05f2001c0e8404191d62a9c0754019818e006406b800700a61cfc327401980ee001c5508018805f13a41194019803201e406b8755184a260c2a78bfb17ca031c4c38bc5172a00bc56d8b11164a063c0458b3b157633040268c8117e2282c16380cb00fa2c741ad87c1048e065c030872311d2254403b8007070234ec2ba851b05ce0104062818714fa0d8c033898700ee0b9c4c180c7048e065c06b8007070230ec19c872f0e86315a033cd9b041e208c40880c9173e0ccc0668adf1b0e09ec42888530e7e019c18a87d109ba135440b832c80c301dc28d8d110032260c2a78b1119022f945f88a0b17f62c940c7808b16760b1c03c80d7000e261c69d80c7163a1d546128bc5032e091c5508abb172a330405b8be1010600bc56d807d006e29f41b180411a32145403040418eaa23a40208cfd0caa039c09385610a62088c11e8d4680f3001c03b898707020bc40d389690286260c0638247178a242448d891308e6067406b88cb154203d426186d711d214b427786550e7e1234093861504c6088c32f8163047a2d4403c8acd0b8e02842c4858f02d21d8429487fa81af031c4c1897f01ad01de070898510561c3c49c807712fe039e47486550366098a070c0c71306035e5a08bc481a714c42b08a6c80c3031c4c18007024604840308d9a818f006410c803d000e2dcc30f862515422614415870f190624e403b805d01dd027e02d811d07d2151c1e384ab0d3d021633581568033006434740838ae6031a03eccc1009a03c203dc8c918c614ec59c882b03d6178c0694067800e04b447487230e7e2f4c57f861504c61d7435d86688093011407d40198032001c4c3812b154223a44c1873f1ade) (ReplayFast.packedGroup 6 0x10400780510012099412f825d008a010c4c280190346001c3a18243084e013c3cb80b50ace02cc5d882230bde25fc11e8939165a2acc1c583a10e5d013e007805104ba097c00c8265048622a40228043130a068c000874316422a2c10d897f16fa013a020c03d074a260a007c0450086261400c80270e86010400c8007081601143a1842515d2003c1e68a7900a5010601e807907720f341e78a791642260c24b8b8b008225fa028c061004e00f402880450346001c3a1879700ca088c033838706fa23c44c14067804e001c03086f9007901961148cff15320dda030c797000e014400c81a3008a2ca454c87430e5e0e6c578888d19fe11b2028c983004e11a402280190346121c23283cd079e29e4028805d807a014e61c801880a3125c3cb404f930a1f0c49c8a2d0b9501160228027003204c461c803c809b1e043c98791128200bc13a4045800225440218985004e0064092897f026200f4026804509d21e04119404d804e0064098803d042a001a022c019024a25fc2b3882d154e04dc09c83eb1272049c4c1897f008a012600288cb01c501160af8025015a30da021c007003222941e683cf14f2099a007c137001e004c03740418daa23a400087230aca20ec1fa8aa7156624e2013c0271496000201fc0010aca22d2012c801000100864c18021130e02a43cb80250c4e3142012c8f30f2e08d432a4021930e00844c18041130a23ac1cf897f0c1e02a449f803f0042261c4bf8041130a0094088403f8086273c6b787cb0a6625744b18743029e0e3c2648d5101260a4c01f4041873e02a4500403f92fe23443d240218e7e260c0cb897f0c1e2f4c4bf80b90266261c054898513063424504871912fe183c0108985026625fc4c389830152342450488f30c1e21bc6358b53049a224a010c021007e010464c86228083261c29180a91a1204cc06d8a0911e629ac282860f180200fc64c8c050d2218dc445886d0f5a07640cd403f826e04e4054806b108900de30788eb020d00d63cb828480571cdc3bc4027800e2a84015401d845a049454740018002007400c8025130500063cb89830002261c1248019000e02c40ea40018f2e00740038aa10002260c1238985004e25fc0224027832e0a1400c40018f2e001c00e8aa10002261449c8505000e006400e82a3130e0e7c01b8049007e009c2b385611442310c0278b33158e31fc35f87fd0cbe0f1c52087070d3a1e3c08783ab0a8e16aa013c985127200fc61b8049006e001c00e8019130e141447c82a3009a01041268191004e189c09b8ac7128201d453c86f90b8e059c4198aa701a6071c0af803509d217d411981570f020d72013c9851272260c0cb8223047a009a026c0011272141447c8007010201444924041930e14143fe8195013e01740af8a9b01a100fe0248037000e00744c18987073e261449c81970a0a23e400c82a312fe04945c081ef013209342b3852d009a1ed404f803f0a6e16dc08480410b5e1e3c3ca8a9b0f961f2448c810b1546296c42686ce809b000447c824d1272141400c88ff124a1f2c3e480ef115e140c0474049803a261c1cf8019130a24e428288f9000e0a8c5c78049186e01343138139026e2b1c4a0807514f21be462185c715a620cc0438aa709b2057c3c4802e809b01244c28983032e141447c804d0ace32643fe86910cbe21ac030404d809226140268911171e261c49c8c370032141447c801d049e30d446585c70d861e3c3a48c9d0b62093435f808707d206440598ad317fd013602489851306065c28288f9010201342b3865f19321c1c0298690809b01240408985127230dc28288f9003a001c02880010092261449c8c37171e260c0cb804c80c31c1c65e405d8a0a23e43fe8195193a027c2e3878f02be16bc1ae8a4111d9014e4358cbc80a32a6c3e587c919061be4304835d09c220cc4a0878104660b62026c081127223e400c860f049e152452081570a4e1b340e38087027901265c78037000e00744c18019130e261449c81970a0a23e44bf8125045a2e040f78099049a159c3da804d0a0a09343da89850f961f246418048809b013404f804111aa00fc638870d07ce228c6ba85f70b8a2bec0a6404d8002093400c89390a0a23e45f5866110d61c6a020c985127214dc2db85af0216053a01fc01902be235447d8d011146184201bc9851306141447c801d006e00fc4c280410032260c0cb897f170207bc2b38001130a013448781c0809b013448a81c0809b141412687b511f202442ea808f009303bc2e18502807f010400e88f90a0a00dc4c28019130e00040cb800712fe2e040f780990ace00fc34986950d4a23e4296824d0032141400382a30b86012454d87c91906307c54f80ef036a0892024c6930d2a170c28280191132017445888f5179100fe2b3824d003a26140008939000e23fc4928a9b0f921be441982bf11f214b449c850500321ed4097889f12c609b45738a5b0f2a1a0a01bc9850a76261c1cf80191272001c1518627024a2b1c4bf86f918860c9c3708941027d009e61b8052803b00ac01e8987000e009c00c8797012e0b9c1c08143054e02f4582856701162f945888c8117e22c940c78c25141602ac5b2839b07420c0c69d81310aea146c6608d1113062fec07a854f032e2f1458c83d7012a2ca414f8adb17c2020c03e804d006e))) (q (q (ReplayFast.packedGroup 5 0x1c8c00e8007130e02cc05a830f02be30dc001800c800f1f0c01189390032001c4c38b05054e0502011c88512a21c8c2f988e910f9007600c8007054e261a007c951001e17cc025400f800a00640168d15034a009c4bf801d050a09340f7856710762c4c3e1872312a20c3c1168125000e106449c89b302ee1c340068983001e35b2002c005130d008602f805b014d007e13480590cbe140402a8609009a183200dca0d152d005646e84ed097d003e06180ed10b500364c2893910110026013803c800b002446480050175002600280a900120be406a81cd0012003c27d806300be001404d4009801225fc00680050152003c0108072801b261400680150e860abc28288f915ae14dc0364015930a0be40028939001a00244bf870f001e2f742b280a9164203940af8985000a00840d1893903a50036004897f000a008411781a3024a02bc4c288ee8013001405481cd0012261400281c48013001401081a3045e02a400782f1153a0e145da80c318c2141409a816d000b007c4bf860f003200144c2836f001e001c00c8001001200144c28027007a00a400a800d003e25fc4a88025009100360078007003200144c2800d003e25fc0138009007a00a400081a312a20e0423982f1054e05a42dc803f005e03dc6048701010e09344c189c1032216842e0801b0c1222ac32b80c080371aa411e8223026e2834658826f05020234011801a803f003c0038019000200240028985004e00f401480150346254401a808911d609345778025007e30242b38abe802b007c006c56704cd00160138009007a068c0008019000e003c4a880410ace010c00680410166159c000879705be24e40d18019000e003c0028c09165a005412686f10dd608f437287130446283413782710db202fc5124015808202d400c80b30ace00043cb8027001200f40d1800f18122cb4126823d044604dc17f4005808600044a88009002a00dc0028024801b25fc01a8089049a00340154037806e057a021c027001e002401e80410ace0b7c49c80010a6e203400f8029029d0106013800900b90056465869b1129003601b811b011225fa004c0090002001c020800d0f9e19ac52c89850e260e0417a400d808202cc0b180150026003400c8009130620645e8897f0c26010c13484e109c9010e0208163002a003400c80b3130620640098bd112fe184c09881570d8a17d432040298052001a020c0190346260c14e800112a21c8c571804300fe25fc1eb8041130a24e416f830f165a2aca021c00100121cea020c019000e0b5c21f400f80d22d0c003400985f20064013800f00a2002402b80408013003c0288019004e) (ReplayFast.packedGroup 3 0xc09888f90012003c09387c31a2a2544391883b061e007c026810716ce235433583e909e230ba003c0050032000c09888f90012003c09381251a2a069402d8d03195e1aa412684b70f3a159c003800512a2006400181310e46003c09381250d521b9440788f91a06002c01086df09ea296c68a81a5049a32bc2fb829a800f20ec2dc801f009a1c040424003800a34540d2802d0006001c4c34003801e000c274806300be001468a81a5005a13ec2dc800d0ace00ec5558738801b000c27d8005005a34540d2800f1076018c02f87c30d7e35743fe80090d0600bc3c08a40800f2cbc4c140038046003c3e189511272)) (q (ReplayFast.packedGroup 2 0x126c2ad88410002261441683890a0a24e446e870f002a12fc23e88dd0a0a23e408381f70c620962004c9830002261c0cb80a918f5001e0008013002e067c00d40038002261c0088017056a15ba000c003000200e2001c00100062612002c983032e240c08b80190c1e189c4bf8047130d000e00380050032) (ReplayFast.packedGroup 1 0x63cb8005130e260c0008007032e02a454b80030065001e4c389830002065c054822f014a002400285f1000e027454b8221024e25fc4278ac7049a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 24, ReplayFast.get4 done.1 0] = [0x408a40400a00000408000a000000004000000008000000820000000000000, 0x808a40400a00000408000a000000004000000008000000820000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x408a40400a00000408000a000000004000000008000000820000000000000, 0x808a40400a00000408000a000000004000000008000000820000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 24
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40400a00000408000a000000004000000008000000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x408a40400a00000408000a000000004000000008000000820000000000000 (by simp)
  refine peel_all [53, 59, 87, 122, 157, 159, 175, 182, 205, 207, 218, 226, 229, 231, 235, 242] 0x408a40400a00000408000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400a00000408000a000000004000000008000000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808a40400a00000408000a000000004000000008000000820000000000000 (by simp)
  refine peel_all [53, 59, 87, 122, 157, 159, 175, 182, 205, 207, 218, 226, 229, 231, 235, 243] 0x808a40400a00000408000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
