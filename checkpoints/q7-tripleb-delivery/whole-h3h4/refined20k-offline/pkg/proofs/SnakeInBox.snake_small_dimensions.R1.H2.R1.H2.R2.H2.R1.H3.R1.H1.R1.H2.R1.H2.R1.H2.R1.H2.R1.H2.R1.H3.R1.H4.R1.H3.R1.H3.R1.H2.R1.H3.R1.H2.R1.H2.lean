import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x151872)) (leaf 0x1e22c456831)) (.fork (leaf 0xea1642a845) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b3)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642b819) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1816fb2a8)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x114197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a6ed2a4)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b847) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623445883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5702e)) (.fork (leaf 0x1161ab) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x101163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1568fc)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce19431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1776e72a2)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bb)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce39471863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x184f022aa)) (leaf 0x17a2d459835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394628a5)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111d9)) (.fork (leaf 0x2022043e879) (leaf 0x130830))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17def42a6)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1d232463889)) (.fork (leaf 0xd219c32849) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7506a)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x112a23)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023045f8b9)) (.fork (leaf 0xea19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744d895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21642b855) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x129822))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x176ee62a2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x19224444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b7)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15587a)) (leaf 0x1762cc49833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14e29451883) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc32835) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2c45688d) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d239452865)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1101a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19631461883)) (.fork (leaf 0x1ca19422825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f879) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x153876)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29847) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e899) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x6704e)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c71863)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x188f0a2ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181cb)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1101b9)) (.fork (leaf 0xc21742a84d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x10616f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x152874)) (leaf 0x1762d459893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x15e2ac4582b) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b61742d853) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x11318f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1171a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61cc35863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x185703604)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11218d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xde1ac3182b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x1a626c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x2022043c871) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457891) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x154878)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43683d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x116a2b)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2b45588b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1518f2)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1642a845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b5)) (leaf 0x1722dc53837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc588af) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 2 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x181efc2a8)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239462865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1d432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17aeee2a4)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19231c62889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee19c2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1887092ac)) (leaf 0x17a2d452835)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e2444788b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e234467851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e75cc)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469853)) (.fork (leaf 0x1e61cc29833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1541a815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1857032aa)) (leaf 0x16a2cc52895)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b45282d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da39462865)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043e841) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e6f52a6)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae15c29817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d439865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x79072)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x120810))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c678af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba1542681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc568ab) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2844f81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee65ca)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6585b)) (.fork (leaf 0x15226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a824))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b9)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc21642a819) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1722d459835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15629451883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1101d9)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1538f6)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433865) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x72064)) (.fork (leaf 0x15a2ac5288d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x118a2f)) (.fork (leaf 0xda19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de344678cb)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a89d)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc21742681d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1528f4)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1642b853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639471863)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1181ed)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15687c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11518d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d42a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457831) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1548f8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227448821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x110197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45582d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x18ff1862e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc5582f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2744c895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2b45582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111e19c8d9a867f0cfc6c24437867e360a219c33f1b01108619f8d7e88370cfc6be4419801635d220bc3691a4110561b48d1e88270da468e441186d2346a207c33d19fd0d861b08cee881b0d84676436386c633821b5c36319bd0cce668836b0666330a202c36b197d100e5c6890e88032e3432443fd971a191a1fccb890c510d765c5835c868b2e1c1a2418597160612048cb870121016e5c5805a86870d0c47d8b9687bf2cd4342883487972d2c4858a968787029424a8120877f260c4c5848b08ad0ef6233845887772e443ec8c3d0fad0e8e1f482c8873f2e442b7839b8eaa1f5a1ccc7dd0e821ee21c7c2ef0cfa2614338437d9d563ab41adc90d06b62e521b7ce8d00023a3a103c207172100a60908029024d00fe1c0803f07110d965c787b9186e1eda1a7ccf70d0e33e219fcd7905ee35ea19ccd971b32060e3b0818317210cae6c38be91b110ca66d98db5035f06bc0de8b8f0efe2e42193cda50612369a06ec6c701ba2e4a0a2cd651ac62f8469d41018202353a005c00b1abe353c192800b06ce0da46af81451a223484699800b06d20cf46af81451ac2351c6a48d3b1a5e347c1b78d0e864b34945ef8d26828b353c6838bd11a11002e1be814506d2348c1b38d1506ca34141b08cf506520c9c1958339067e0c94005904d20963212005c00b19250c961928ca0867f0cfc6554339867232e2195c32b19910c9e1938cd886530d3c673414586d20d9c19e836106c634dc69c8d251a4e34846888d131a0e34046778ce1071e0ccc1948cc1198632f46588145195d0e3e668810d19950df61b48367067a352c6a68d3b06da34cc6908d1306df33fc67b8bc919f10db669d8d2517b2349a1b5c36b195a0bac657436b865232c21b4cd1705f234621b3c33d06ca340a19ec36706d20cf4199832919a633546668cc1198632f46588143195d0da61b18ce286cf0d84678436586ca0d8c1a78ce486cb0d84679436399b6000c66e436199d20bbc675434f864e0cf466b432786560c9c663432b86720cac65b4339867e0ce4654433f867e0d3c825904919050d3e0058c90867f0c9464f433d864e0ccc662432786560c9c65a432b86720cac653433986720cf4824904719010cf60058c8e86730c9464e4333864e0ca4659432786560c9c652432b86560ccc823904518fd0cce0058c8c86570c9464d4329864e328c194832b2086410463d432b80163222194c325192d0c9e1938329208a410c63e43298016322a193cc99064b2e2c64a400b970e321a004c009186a002a191c0091866002a18fc0091862002a18ec009185e002a186c009184e002a003c009181a002a002c005176e001a184c005176a001a17cc0051766001a001c0051762001a000c001175e000a17bc001175a000a177c0011756000a175c0011752000a16dcb8d17122e8a167cb8b170e2e82165cb89171a2e7a164cb8717162e72163c00b17060022162c00b17020022161c00b16fe0022160c00b16fa002215fc00b16f6002215bcb7700150ac65b7800a855b2b9400542ab947e002a148c925000d0a3e4918006851b247c003428b923a001a13fc919000d09ce48b800684e3245400342619226001a12ec8ef0005096e476800284b323ac001424391d2000a11ec8e70005089647280028443238c001421191be002a107c8dd0015083646c800a84171dd400342098ee6001a100c771000d07be3b7800683d71db400341e78ed6001a0f2c769000d075e3b3800683ab1ccc00141cf8e62000a0e5c72f000507263958002833f1c9c001419d8e4a000a0cdc6b1000d06663578006832f1ab400341958d56001a0c9c6a9000d06463538006831f1a94003418d8d46001a0c5c66d00050626333800282eb1984003416d8cbe001a0b5c65d000d059e32d800682cb196400341618cae001a0afc655000d0576329800682b3194400341578c9e001a0aac61d0005054e30d800282a3185c001414f8c2a000a0a6c6130005052e3088002828b183c00141438c1a000a09cc0070c16001209bc0070c12001209ac0070c0e0012099c0070c0a0012098c0070c060012097c0070c02001208fc0030bfe000208bc0030bfa0002089c0030bf60002088c0030bf20002087c0030bee0002085c0090be6002a084c0090be2002a083c0090bd6002a07ec0090bce002a07cc5e1001103d62bd800881e715e400440f1894e0022077c4a5001103b6251800881d7128400440e9893e0022072c36f0009038e1b5800481770da400240b986ce001205bc365000902d61b1800481670d8400240b186520002057c327000102b6192800081570c8c00040a9863e002204bc31d0011023e0cb8004811b0654002408983260012042c191000901f60c7800480f70634002407982b2000203bc155000101d60a6800080e702ec002407181720012037c0b7000901b605a800480d702c40024069815a0012033c0ab00090196054800480c701f4000406180f2000202fc0750001011e0398004808b01c4002403f80da001201cc069000900de03380048053018c002402780c20012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xee477f474d9c6e219471c474b9e9a27447a7474980520b3a399c7f3045e0b6c00282ce8e6339cc1888e708e5f390c7228e371c7238ac6048e228e5b276c5d346d99196225a30fc8a9113115be2b78add172910d61c48bbb070910c6271859888332e64261840f8aca14ba1d4c0db05b90db64e689c9174d0da64bd897f09cd0d065cb83410b4613a21b3c2a105350cfe5c981ad05c20b6218dc56d034a14ea188c3110636233c5c8431186222e4a19ecb910ebe18a219cc1ad0bf10cae1d48b9486532e5c259854509d105ce175861e82e305c40b98b8e864f26144c082ca820310d42188ba480170cac396832706720d846ca833f081e0ca4005833d06ce0da46ba8d631aee34941b681011a4e359436c8cf8820333fc68981011a4a358c07f8d06820334846878d1f1a6a351c0808d5a86530ca46978419028a350a207c419028a103c6a38d5d001635da396c1b31b7d0cae6e98dd10e5a37041958dc28e5b0d846c8845108d610de0d98dbc86c310dc39684131aba0d842078d488e5b35cc2098d571a9e35c46b28be31ac5104e1b08d451a860db41b1c3331a550d8619983291a610cce209872d0e5e0d841b1872b06651cbe1a78cfc8e5b1c84686472b9996015c66647299cfe001c74047279d72001475d47259f0612647c045578aae1c945cb8fe315963f922abcb8f1fc6155c7f247259fc615247f24723a01e16ac8064417a05e0c8c8184415a06e002481c440f865234d420b872106ce3442194c41506520d3c20743298e42343a0d9cdb3036636cc1948b930f0a36d20d9cb8f1b6a06cc5cc47219a0e029c684471b9ac6359438f871905b51c5677b8f0b1e1a3bf477f8ef118363b9a382c941127e2a82381c08700fd1bd631186e48de70b6c17c82ce8dc30d4c19646df8c4a1eea36ec7550fa91b6e00086da8d8f259c36346db866e0cb2368c67f10691b3623886810dd11b1e4b682da8d6f1adc311861e8d6b262433d86708d671bcc374417597221f4c357817505b51ac65cb8a7518c229da357cb910c5207943e946ad879e0f1416746ab8aae00fa329c5d30ca61aa632886a7813a0b3a329c1790ca51a967a689e11e9d0e8e1f283a28d472e642b185388d1f108c05b84288ce71ed45c7466f80a20e920d7c1af0f0a2e4a336c70d05b519ae06d848f08b508de11a8237059119a645982f5171d199e29f854b174919965d2830105420a62330cb990a9e06a4298465f88de11c4375465d97960a1a32dc2a302d20a22168cb930492070c18382d0819b05fc1494059846e01fa02bc05900ae2e42064c0c9019a0b2232cc4cb09920b2232bc9af18c226c2169c2d305ba302c451465594e22e5a329c2a305351946149829900f6193e15282ce899b13dc2c68423099a0d6c56d8a968c931c6c38e8ba68c8f2aac5538aa515520b6c38a8717174d19167e38aad1f9118d64ee89e305b515262a48b988c531f3c5c8461d8a622e6230dca23145e2e9a02cc0590c8a2e521a8c351087e10922b8c5c90ae1128e25185308c3319ec37246178ffa1fe45d345179332145a30acb930f02208444c4613a02a175480b460f972622bc30746078ac6181a308c8af1131183e5c9877b0d72232c2a643a7874e2e52306cdef1c09182e71b82a91c7118265188a0c8c0f0d641d7460597261dec4504603973212fc2b185f08a3f12cc28f4601973212fc2ffc5650be117f648482ca8bf719cc28c45f985a62e4a2fbca9b18ca2a7a2fac7810be71cf439a439f8ada0e7a2f8c52f173117be7fb831d1ff110e67a684391e9d17b65e681248bd7116c60f84568bd33c8479a45e79f1a0c347c745b7a03216da2f2c3e708ad178625f858c8bbb240416d45d997261b145b5889c8b7b2e542b683a6863f0c7c81145b7863e40822dacaa7154a2e9a2d9c6bb0dcd140e3bc875b0a0515de5a48b43174d12be25785768b63165c600858c85ab2e4c16a8bff0a3516be45786b90dcd16b654c8c791539169e35a86708b3f1d0c16d459b8b52164611c85928af7202c39a45798b52164a2bbc5c70a3d15c611c8598863f407418f901e8acf1d7c54b455f90462084165454d9136317c4504543903e2074165453d9842116229ac6bf0dc9062e0c582ca8a532e4c126851a8a4f1f3c62887d08a4b066416d4523971e1ecc62887b08a3f08e428f452185220b6a28fc5a50b29147627d83ca8a370b445c945199332207c35f86708a2f265c1654515972a0eac60b83a687570eac5ca417382e61d245cb4513972206042b282068a1f15942b387ce8a070bdc409873b0e6913f65c8875b0f9d13ee5288a530595094e5c9825303860b4227bc4bf09cf171c2c644e5944228ac5d344df9396137a271c3f107e60b22270c28b135e137e4e782da89bb027c14944db97221f6462687d289b312cc2668b97167e134226bc5c901460a4a26acc071069134e2e4858c89a323e45548a72899f25e44be82ca89531634253c3ef07da0b22252c29d17de0a62251c4b9149e2e5a250c95f17290a2e4d5828b135d127e1ee83d905910f861f183e1059112762b7853889370ec41db82ce891b40fc827436f86de3a62242c36f1d2d11f61b78e9488ef0dbc749447386de3a42193c3271b6111ae1938dae88d30c9c6d6445f864e36aa22ec3271b510ce619c8da288a30ce46d0444d8672367a225c3391b39) (ReplayFast.packedGroup 6 0x2e3a015c2eb00a200aa379c3cf12d625d41e286f28af71fac113873285ef1e1c52382f70eb61cfc2bd45fb85de1a2c2fd45f585ee293441085f48c63235c318462f947a18ba326cae30c991c8e5ac89e88d3f2db44f3464b96da24422f7cb6d10e9176e5b687648baf2db434f448d96da192a0c3c5d7030d0d1e2ed83468293176c0a440938bb6024a199c33311590dae1998d5306d617bc6b5441b8666106c2468d548aaf155c39147258e4a1c8a44fc725113d244e7e28fd2921f3f0c7e9490d9f463ed247dcfa31f6523c67b8847c91df3d2c7b048ed9e923d82475cf4b1ebd23a67a48f5e91cf3c8479b48e59e463cd2471cef91e1d238677d8f0e91bf3bec78848dd88d23b8a1b7ce5d06dd236e72f836e91b338d472348d59c66391a467ce351c9122de7068e1e8017002c6fe48b3801637ea456cd5308350cce45683331a5922b66948d40882b409c20a446ba04a1052228d027205510de812902a818f031c6f24405818e378a005c0c70016379a1b0c4051b95031e456843708d6114406383611b2522b62028dce914310146e64415a052105218fd01b063d1c8e8058722913f4024391476da00e1db244ed0050ed9155e7f085568e4b3f7c2ab47219fb61c82242cfd9090911f67bf847c88ef3df423b45e79ef6179c3928f868bcf179c7c9489b9e76226679388979e2e224e78088919dd61cc61be8ed488d33aa4234445f9d4e117a226cea508991c9e750844a86fb11cc39887271d3e0df475747278e4e3af2398cec71d910dbe737836e884339b421044119cd61042394ce67081911ce44684730e5239943988e748e531ca4741488d9c9e21f671d887b9c4a21e670888659c061cae6f6845d9bb2111e0d98dc4883735a41b541b38bde06cc22e84471b16359c20d41b3836636da2f7cd51091b34a469e434f997a0d3a20bccbb069d10562468415082e40d220ac4152079123624685ef082e40ca2f7c4152075155e2f78ff50aae3faa2f7c5ef1ffd1c863908ff30aae3fa2390c5ef1ff912162428ff10aae3f9a242c5ef1ff511f623e87251f1511f62f38f9688ef11dc3928f8888ef179c7ca446988d211dc1be8eb688ef1c9c76244699d8e3b4222fc45f08d20df475a44698e4e3b0a22fcec71d9d1136226845f06fa3aca22fc7271d8111367638ecc8897112c226837d1d6111363938ebe88973b1c765436f86de112c3988e7c88971ca47454421890a10843988e7a88431ca4744441188fa10443988e7888231ca4743440d88ee10343988e76881b1ca47424405880a11a40638d8f089910160d98dba86d70dac22f844b084236321b5c1b31b710d3e2088721069e10341b584050e5512e625c8a49172d214e7f6856f1fdd212e526873f10261cd2424cf7708e23dd2173c2e305c20b9c37a8b8e8953171425445af8b9212a202cc2ef013e016201ac031006600d42d7415b85ee06dc0bd815a8e5b3d347a786a50e5921160008929120e23c233bc68113b226ba338c2ef0cee19c236ecb910fba1b72420c3eb0916115a03fc2ef010601fa370c0010dc120e623786cc8dbf2e3c3f086de8d6b0bbc35a465d854605a432e865a8d6f0bac35b45f385ee17ca41bc2ef014601fa324c2ef00b1191e5528aa70c92191a186c30d13b22902381c6bd0c31169e17785a68a330bbc28c439987322e3a283c5070a1a0a4a297c52f17310f5e06982ef01420f5c11f87028dab1b54406838e906710b45e7842683bf1b9c61f86ec83bb2e3c0ee8be503bd002646a800915c228ec5bc45ed8bda04a2281ca530a0515362a68b92817b0be405e47d38fa62e423ecc7d9172120c600388e08fab1f545c847d78fae2e423ddc7bb171d20be00088f0863b0c74575482d94e62e5a415c005124d177e4ac8b9486470c8c2ef4829913a2e4a404c899172506160c181848ec7060c5c68762865b0004196469d814e2e3434e46638006198a400c30d14811ff64b18b948ff7256c5ca47f992ba2e52274c4e9172d1fd617b815a89570c34255477786121dda3f8c2ef00fd1fbe175802a89e313c45cb44ed89da2e5a275c4eb172d13be2778b968afb0c742be41e383c62e3a3f6c1dd171d07660ec8b8e8fa3077c5c741e183c22e3a29bc537173114c62988b988a6714cc5cc473585ee1cd2190c00706411f3e29c8b988f8b29d45cb47bd94ee2e5a3dbc7b7171d1ec63d88b8e8f731ee45c747b38f662e3a3daca79172d1ebe1918b72875b0eb45ca47ad874a2e523d5c00916f11e9e44f8b928ed729bc5cb42d785ae2e4a16cc2d91725178e1778670886722845c9441391362e4a1b1c89717250c9600485e2818f10cc0638d6d028a358c6b28d6f0e26353c6a98d3f06c6349406e8d26818f1dac2098d4f064a1dac06383631a8234a42088721069e10341b5872b080a32ec5de8cbc864b34ec69f832506c5031e69280c71a4d1e9611987a1860e0b723cfcb931132315444e41db83b62e3a3cec0d901aa0b223c6c8ab0d0a1ba22d7c5af171d1e165b5845681231a1c048477f8626013c09047759bd21f946f54773896e0b223b8c0090bc50e6e5c887dd07351abe5c884db0d5e1f8416d476f93b2277c5d3472b8e56333a209c4131aad1c8e39190128edb1c8c808476b882635621a7c34f19f51c863908d0a8ed306a40d883a28ecf029418982928ec31f445c8474f9dfa))) (q (q (ReplayFast.packedGroup 6 0x23ea23bc84908ed11f64248f7308f92e2e5938f9e97132c9c7d046c18d7a1b0416545cf8b9e1584248831706492e1e0bf87f483730b241d18357084506d60da81b905911b6636c8b92970b06bc5c781ad17312e0e0e181c505912dde3058e4290e32e3c36f86250fc22dda437c87110de0b6a5c0c2db12ba240454e4b7f892a049c09280a100a20b225bec81710322e44463875f04860b2c4ec815106792b7656e85f096f7261c4c482ca82fb15940be820696f32e3c3dd8b77989219ca5bacefd0de63bfa412c82514952dce5cc856d037e17c258dca15163511065ca864315b6177a21dc43b08822e922c8c5c90b212dc66b287131ac506062e9818105292dbe4ae8a430bed2db6521895d0f792d765c981bb060a0b625adc8f905b52d665c7862311761eca5a7c34f10a6111c306845d0eea375a5a4c54f035a2d062988c2d0a652cde1d983b517492cce4958a291419102e1a1840b0d0e26aa596cb950e9e3c2a56bc5f7121616d456b8a968a7b11bc29e845a96472e5c59788b391ee1952005c85311662cb46ea8b291646002a596c40500152ca65758dc0964f2e647cc84b91f35214e6c381711b11105e4298b98869f2c9c1a78627082d2c9e5c7841700820d3a591c361018d2c863ba8dc281d303b40748428963f11fc231427f84fe2a7a388c051005f00bc3f7470f8e1e1c445d34b1d86862c6e34289aa8d2b30fc4d945a78d2a169a58cc90b15452c465c981bb06160b522a4c549172d0d561aa832c961700cc3f74b0782da059c37145278a4e2e42582cb910fba1d543b04aff83ce1d8213fc27f152d2bf62a3853095233c747998f4515212be62e3859895eb1f7416d48f391e620ba10fcde9043e37aa433ce3710ce38e21b5c7750667375c4324145866605141b54af19db63bc23fbcde90fee37aa576c8bb07bd2b167e38ac51f912bae6f4821b1bd52ba67a684451e9d2b9e7d58fba95cb02940904ae392060b6a570c43708d505765c8833d0ebe0572567cde90fe637aa566ce0f1c2d2b0e2d285988c6b3d3431a8f4e9583066c0c989ae849705bc2774195936606544d542498492092c16447f9972a1fe463184a0957f37a43f58dea8e6f1cdc39a415d82ba1f5a548c8ef122a23c47b688fb08ee2a42431c85d10c52ae639a82ca91ff0b6c26f88ff138d2ade0d78b8e90c7218c5d34ab59e8a3d6a0bac133025e057c0ba4ab39d360d0c74e4aaf97260c2c0dd851a952b158c3e74529860e14a2549c7b302ca1ee2548c90f1f422a1c547cfaf151b3efc7e74a87913e1c8418f889d086e16dc2354a8390c20b6a53fc7790efa0b2a53ece171c5524fe49f8b9894f719f42f14a798cf2178a53bcb930a362fcc16b4a75848229ce2d4858e94d729ac5cc4a718ab614ea537c68511761b92536cb99037617c2535c1bb0ada17c2519c8af1465299e0c18a9694cb174c0c0876694c7036c183812094bf05b40b386e694ab2e5c2a78b8f0e8e2b2c3de4a4f814a108a366c46f0e161b32526c8a90c09292e2e4858c819f032c06782c8949322a44cb88a2948315bc2994a3f942228642da47b1972e1ef44ae816102d61ec251ec54f007a0e0251dc29717da0a6251cc2cb13b205ca174c24d05d1084e10986f294671dec4514a278ade14ca2ffc1a50bfd285e0e181c50745283e47c876a940b12e44ea49f78b9216c24fac78b035a0d8a359c67b0d66169a4f6cb2f0b5608e42c949e986c6314c41449e797222b6c19e46698cd20b8441449df854605dc14e49d98f121e1c16549d5927e2e444e9c78b0a6127060d482c8934f191c4ae862503bd269624580c508c5267618282dc933718045c849978f061e0416549958f461ea432a48318332066c418491b87d2032c48d46ab807e1aac5658b8e923b1e7448e498b8f0217ca4bfc6810e161ba24b9c6d3142a1a0438588af0dd125be3de828d0ca9258e5228a47059525860dd81a5171e22a40d7843292bf151449f4941948a2502174c0d105d125765548aab05b5256e344867092b306ec0d28b8f035e18424aac311060a20a210bcb8f042e252601d81dc853b0a6c5e9829c928323dc422493f8a622fdc3e74773896a1dca49ec335065924e601780cf03461fba49bc3570659249e2d482470b2524962e4858d1247094412782c8898f131c26282c89243084c10b82ce923f036c48ec48b08c5168e2d1859885d30c1417481a105b9246e05180830c91128e52184a30a8a2e5a018c031037e1fba48cc6cb0bc5245e5258a4d05952416525825d920a20ba121c24304ba2a5a48acf5b1eba10e47a08f251e5924465c9877b11521e9a36bcb930f121b5c1b148d78a8a2e6425686a2915b3ca47a1489b9e523cf244ccf031e31225e76b8eec8e533b5c77947278e521c9a449ce3d1ca1224671e8e56911b1cac713487d9c26389a43dce131c59117622e8e04836706cc6f048799b8e378243ac1b31bb521966e38dda8e6311cc44d8f5488e7112c44c8f3e8897112c44b8f2a889710344498f1a881b0df44488f0486fb0df43988eee86fb0df4206844b08e63a8a1bec37d1db11036432840d111a39a2432c76510fa394a3b2c73310f638fa399c72b10f238a2395c72b10ca3852395c45d0e56381a332cc010b421674332445d888e11746f844478366111c6ee41b3883606cc6e4461f83762e4c0d281c10c3e) (ReplayFast.packedGroup 6 0x25c43fd46cf87c229ca365c4bf1529086636586cf059502f65ca8055091e1eb2045c219042a2e92035c67b0bc5019616782a3011601ac0368065017932ce245802899633cc47e78f451f7e3d6c6438c00994f0f442438ca6995f11c44d745298a522e4a113c3d5020210aa0f0cb8f02d2089c0f04ca59722190c652499d84662672656cf571eb21d2c79c889a978b2e3c3ee87430f7108861108bc5165e09cc5f989aa995723e434a4ca988da2e92653c46708c132965c888d30679320e340870b0dd52d6e5cb8b2f12ba2db45f0874316b530265c980db16210aee71b82bb1c71293e5c985f917b60b6246cc5a51865233e46c88cf1c6e38e47178c091c451b9e32c858c83231b9c0c886e4921b090416e47d18022005c1d18353090e108a109c747171e05c43a282130fa11d261d1848b0d1e1d2247dc5c9149d0b4e169880888fb11f4486444d88fa23ea208c411089910162028df69713031c6fc490d9712243263fcb891f6111a62f38f531ed5117e22f8ab308d23b925ecc45f1dc12e2e22f8ede8bcf179c5c544779ede11da56fc0df190522fe2b78b9885eb0bd445f8b8e8a2b14545ec43a58bee2e5454f8a9b15be0d6c1d24bd7826231fa1aac01506a923d647e88f496db2db45cb40d185c603440dd899c973f260c5eb4b498a9e2e7a388c0c10e2129565a48b9882fb06dc0be499b8ef606bc4cd45ff8bfe2e62525c54514a927565268b92932727545cc4811901e204452549059326241248cc80d0cfa24624afc95f173114e62b7853889a313445cb46b78c7a1ada651c96b0d5a25d45c64ca1900e19d434585e2896312c41f283570db527a64f48b92928326044a048d791ae2e6264fc5ab15e6164a1a2c343068921e645088788a3319ec34c8518993b02640934c9b81e62e9264cc32d0591325e2ad85691909325632c858e97af2dac5eb4c938cce14ca648c73d171d323e32c832c991b1b14463881b1465322e5cc8c898a8a14c2643cf6d08ed31fe63f8b9680a7014c3f74c8585ca0b7c5d24355898e0d52641c0e105913206313838098ff25743a2882c98fb1cfc39a4c7b9552240c54d4c79966e0e2263bc7e10fa931ce18384a498e305ac0ac87d8897b12ec25e82c898df123c2314bc181a6035c1644129824e2f0409448f191e223ea632ced31db5318e223845d0c1a2bac6ea412b824e2f0c095406580ca01a41424c61925224ac6204c5d9eae31665c58f690bcd31464578c3c989b008400c82a3013228ea622cb370c4e0e12037ca3b172101b60368073050901ae035806f0509310e3748c370dd52bd63f08af49883206440b82ca8413082416d4c3f9aca04ec6b14b3b96761eba61ec41318b620221e6cefd079a3bfa47ac96311ea20ba1e4ceff07923bf260dcefd18363bfa61dcb930ef6231c3d34c359726104c404831118b60a62619c58f18461652618cb931182229c4144a31946230be50a8a0c83c72e3c0f18bbf03c11b265c9836318861e9a061c6c91a4e05146a78b71018634ec20d4c29860e049a071c0e3059d2cb67158e40951f2e2454747158e2a2cb2327cb3516350a8e151864e984f0f6c60fc5a90b3126465c8875515b61d8462a87d4931b26344c882ca983b290c60cc95d153d30565ca832b182a0e9a2dfc307054e16fc0528298982f035c3f744c1898224da609c641181f1df4606c62302e51ade3be86b6819b174c0664c0b81a6301a116ce3710de38e2114c229045a2e92603c0a10fe1300e7ad8fcf1eda3efc23b8c0197123eba5ffc0a5084d2fde53387f497e71a0416d4bd582422f540914bf186b620ca5f7c67b11ee0b2a213c429182a109a308cb93132e18425f6c0550b792f465e88b9697d30d6c1ac8be79542313454d4be3814a10a25f0cb97165e290c5e84bdf91561a143724bc7971e153c5e34bd9874e0eac2b7835b152d2f5e4078b3516492f464168c490f692f3e40d8b4d16492f364f1895d1797000c21f82ce9793126c1d64bc7807a076a5e2c8f7165e26ca5dec909105d2eee5988b2497732ab42be4bb785362f3414b447b88f628f25dacb93101e22a43cf4bb18622231c5d84bb395b60f2a5d6cbad17252ec60528292975f290c5a58b24975b231c488425b814a048a0c5c12500ce04820a9c15304b6062a5d5cee71e123b4c44b4ba9849a134a5d1cde91bd6089c11782ce97431254336c0a508450a06385866c810b076c04287ec81130a04044828486770cec1c44b9f971e15145cb874715961eca5cecacb0a652e6e5ce84cb173619625cec5a90b2a165c12283e097370f844934b8d86120b6a593c0db01ba10ca548cb3516391a5634a89ac90932e4c3628b6b0f3d105e20b8849164e3c3478f8f0715212a1e20b8a868e4b105c39248f1909223c2242c4170909179e42485e69143214c450472795661c9a226cab30899117e559845e91bb2acc46e440590a610121b0c85306c106ce1a788530365031e42980c688970d3c559885308963cf21bec85315660d3c1be488d90a60d3c446473390a60d3c3994473869e2acc4298472881b0d3c4298ab3081a3c6243ac34f10a621d23b2c34f10a61d94728445d90a60d3c22e444790a60d3c223441b90a60d3c20d414590a60d3c0a2472b90a60d3c3958e2c916f002c45b489f882e227a2abc4170aad1c8620b8720921b2c9c48648fb964e)) (q (ReplayFast.packedGroup 6 0x326c6548388993703cc65e40ef87020e140778c9a997b32a45d280eb08c1318e2b48b3691cb16ac59f84e880b7015c02d4061865a01841644613997a184c4724b899a56337c631434f997a34ac66f834e86df32f4309836e882f32f43098416969f34ac66f8b4e950f184c5434899997a2262473ccbd11cd17a665e85e88367337c0d9444b997a337c6958b890895223666f8d2b11191cce66f8d2b0e6511ce65e8d2b19be2e24239487599be21d23b2ccdf1a561d9222eccdf1a561172223ccdf088d051666f81448c1b34ac306472b9a56337c39548b79a5622da005cd2b00163834710431f8c260c7a2dbc6130b6d35ee65e8f1c9af334ac7054d779a5638226baccbd1e3d35ce6548ba508fe1182690cd21071113ce0b785a509e535c634288ab1ab605843724d5b91561e346ad81de9adf2c1c3fd4c0592162a82021c0430fdd165e2cb8c050b1d35b624784569ad70e4c2f64bdd88b22f742304d21943e34826b4c48f01b6115a105c7550416319a6b3c7551556319a6b0cd5709c531e66548c789abf08ec126879e9507217c5414d5d806600aa6adcd231ab3287c1c04d57806603640154d55806633a26a9c28b0916287c50a84609aa305bc2d284e89a9b1e7422b4d4b891617926a4c1e704162a72206c46f14790df66958cbd19be0df444c8d410819023e5c7816903c6023c1434d4782fe2ec26a2c5b1048a129a448c8910821350e0c186288927124c1924d419dce306c7744d3f9c621cba5f6cbed1729236612088d89a7b25dc50a89ae9a5737fc11d8e009a232e642a7893e96ef388c7178b7689e30f9c2e484f0985711842388d1097d734ac5c944f198561632276c4f117d613b269cc13d024534de1c883889a0f17246834d358f821f0c13f4d3393fe27bc4d94d3198023efa697c92912560b2a696cd23070134ae5d88ccb08251ed65cb8aa90f6934a65c9830717820b5a4e0c1b11381349e44b8d2591261c9a691c62700822e3a255cb370202120c23a84aa9a4301043724c138d8624ac6094bd3972e2aa45e8428f88562f4c216427184e20a3c5f342af9c6e0abc71c4d1f9c1e182c70b8b2c85232e4c18380db14ed092e25985a5049509ce139829117cd34762a885329a2b2e5424a80551a29346e5cc84b312bd33fe3628cfe931b0b2c4c6882e9a330fd422b4d178b921d9a68acb950ada1eb220dc41b19bf349406e8d26851b38647158cde84c309841468be6999702946654d1397163bd2688c685135112762a8849c84972e5c2a3824a9a1f233456c87aa9a1b04dc0998d0d17ce25745cb8b990b9208ec6834d0d920624045ca835b1a19166e2e483d50b3534362e483e71741342e1648d098146108a683c4b307ce2b0a615cc2b0b253416405880d0595340e25988d8856b126c15a8b369a0326a463689ac96e333ec5cc441b883605145b88d4e99ff22bc2094cfd9732151425987ce99f706b467cc54f0a652fbe34a8bef0cad33de33d82ca910b0c4444282d498cf2a746338a9e867306dc0df84e2808b06c40d484e280732e4c1708b9304820ce201bc039008a0e12013c037004e0e1267ac6eb0dd2310c02082f503b532a62328ca8971b10fc4ee8b8c8cdb174c3364cf386b2174c5d04ced972622ac3cf4cb19726203c3cf46ad9dfa1ab477f4ca38822390472a4ab39dfa214e6518efe80ef01dc1494731872a0e122f3ca150bcd0e5e02b83970bbd179e34289b488431a14676434f9712179c4298ab3069e1cc47b54411971210421b7cb89119e38c41b78e4311ba396447184210bd22e2c4748ef511e23c2c4878f1f19622a1a393cb890e4d33c65c4842091b72e2446d4cef97120dba1becb8906f910365c4840c99db2cd44d54a318d7628c25c6cb8d059d33ae2a28b9899d3036402787ee98530294614406392de082c16d406180c2018c2114a8f88ce0f44231499d85c22672472cedb1dee1c5446f8f1f11ca3cc44748f4511e23d6c4878c87151e2a1a38acef70e2901fe12383ef014201fa673c74b1e712b36721872f0e9a2b3225cc4b9173131de5c8863b18ed33962e585c71531338e2a885450d6133865cc854f035a14c23ffcde90ffe37aa4bacefd12ea3bfa66fc60b1c8133265cc877b1992264a549c5510a8a1daa104ca9304121ee2191c5a1064531d649586410bbd2eb654b8c75153129364018b93118e2eb46238a4c99bb18ec4ba87fa99b72cbc5d74cd997321b2c5fa860299af1f643eb80570ade1eb2458cc8505ad229645288b1174d335631d87e10fa5334e183829900f60a4a046c08d09e133465b5855f175d2fce5f984e0999f2e4c40d8a949957272c6554ccd9732153c0d6861c99970c1c1494113821e044c3bc873d0eb22ae2664c54f171d331e5b58bce998b0a9c1508ba49987060c14d4cc18d1a19c25e1cb95075a2f0c1954813902620541654cbf8e82217c3ee877699070c1c53b4c37990630dc4bf4717814a122c211430d8e2e0c325c4ce6305ea3982063cb89018e2fec6ef40c7818e37da5fdcde91bd6375c5fd8dd4997b3c541f58f129573245c55c4cbb8d7e0e3a32acc750ca9283e5cb8b3f10c2217c4ae8a0f05b5274e5c289d3172532e6555895d0d02138265bc2e101b606b43d24cb582d60b6a45fc8bf0be12e1e11a84c3170d2b562b78563153d2a565c988c70f160d8a4b8cb9515aa) (ReplayFast.packedGroup 6 0x21ea2f3cb3f0bcd2236446860b112518f631e862895c31c842428ae0938b26ec32b49c3938a270c5d649bb937626fc5d64e7d920623e44154e7b8d0e20da6bdcf091af539e650d878c9cdf0f9c7084b0b918e1b223b6ce6f1c81108623884670841038e6538f24804f0b240198b0b070a009c07145b79b0a0b6a228cd65027a358a20ac557090a0c7c3b684510b6e1052684c4951a11309650a8685167e23dc58d89b507aa309273bce75112d357606b8d5c9ceb2e8c36d4141827e0502739c06b059539c60b581590ec139be3a68e228db71b6c3934c25984a10b2736c183153d39ae5548901154115d61c68388830f063434e41858aea061c0c24e69827204cc09b8b809ccf31fc7df4e6581ba122c22b440180ae10024b5c96b078a1c9c70186db9c2a224a25ec4bd0db5398e7698b951dd21d3c61d4e61957e2dd272fcefd1dfe25d466f4e5d82961b926dbcdb70dc9306e6e18b8f1722375c5758e34975735ec60d8baa9cb33bc471e4e578c163902221c43d08862e926c5c5c51b1539561e8810108591c4620d87111a75394e18482ce9ca31e746a54e4f9cb233c24a4c11d161508a65c7822912923662724c48b01b60e8c22b4b8d888a2e32723c46d05e539164638c410d9137ce6f98d769a170e8c6854e2d8b3a1662684c3ef1c5915ee2bd8dea8aa70fbc68444f38aa613ca71fc4a706aa0b2271ecf071af538ee18983c28ce31a2c33843c18782331271ac8650c1938ce122824705910e3e403838e84533d347a78d99088610f41144e2d8142108a208ce5508223b6a2d3c8190b4d0a565fe8294846b08d4601c17b0ecd2646245879d08ad1d5e3ab8aab0e8a217c3bb48678f3a301a429cef511be17a47698f391db6184c7788f4d1e9e105c4f18efd1dea237c2f48ed31e723b6c3098ef115d2214c20b42bb8576219c4c8425784ae09a42c949919e722dd44c88f0b11d235d44788f31121e3d146014e298b3a110c32b86870d0a0a161418be50509389e232846d171e32a404582ed03c538963068e189c432b7c7254da3814e28ea1aec68f08460d6c1ae425b99520e2201bc3111196368c013803704b5387e1ce8ba09c2b183443e407d80fa0a5a6d1c3111b45083e2338aa5041e2572709cf4d1e9e2ba45c64e118916036c22b4e0d8eda16da693cd271131382e76e8ef0971b278c5c64e098d02278c32b4d439a860a5a703cf071af63cb207ac95d153902a607c80f5015232a2702cb95069a0ec41d54e039bd237ac5d182f90fe5300e6018a868d4f10b4214834d0d4d380672a8410810302043f84dff814620dc3478081059d37f601d83b7070937ee0528cd2828305045d24df986a60cb26fbcca9166e0e1a6f8c5b91bdf16742c9432386b60eaa179c2f3064537b61c98033177f113c1c0438987122efc1c3416f972e16940b78553097a13a26f3c2391a2d379606a80a102412a364878c01151a2a1a6d1c0a51b61335617082411b45083e340865703321dbc10786e8997b0d6c2114c57814a3314180829497ab0fb426040c199aa2e42018c04f018200c210cc219059618fc0b94b3d997a0b2259cc0a517a9246659e8b39174d1a5e34b89188db3232c36c8c57082535466a88b969877225c44c4805900a201c16545f988b617ac65740978a36025c2fc47ab919a1eaa610cb93103630ea048cda91842366a044c0910111378e4ef86a89bc302641674ddd860e036c28d4d359a6a2bd26edc6251bb31c340ef48f391fa23ca6e9c28b05b526961f3846f13493746120880889db13b45cb46af87362e4416d86370d5d373e480896b0ff5373606d8d4a955f2e4c06d8aae89a70f9c2694dcb9726341467647bb971e1f743a087ba9b4b20646d24dc9968a2e9a55ec755157a319a0f2cb8f15561d0c63381e506c9371e06d85289b8b172451d4dbf971e1f8431286729b7b0fdc20385969b7708ec126880895772aec4154db98d8a14a25e5cc4f179536366ea8d8d172136de0b086e89b6b07ec0904db3996636c634786509b5f02943324dad813e32626d5c685167e0bdc4d588f70d8136a650f8a1508b1369e50a86e49b4b1a640354da386160ea21bbc37703b9368617a82e10865363643a8d8c9b3f137c34086569adb1b146b64d9d83120b2a6cdca1f142a116a17dc2fb05b9097647b825c80830e24020838496bb2e4c1198b5c95c3155c3b68ae09b332ba4167843f9e9a10fc7a74cdb92f6336a6c6c60d16422e225e5c133026e363230dc61b141926467a68f4f15d22f2c31a45a78cf6169a3dacb9711f21ed2417c8f7120e20ba3f5cb910fd626426cbcd671b2b32ac5f94d93888a0b3a6c8c8f713551fce3f587f305b5058e0b18b86920b23dc4824d8f9b0a188443b86e49b1b257455085f712021d5c16d47f582c61fd26c5c3e70b61362614086e89b0f23dc6824d859b0a1bac0ab81650fa536160ac816b0fa5360e3ab85f694e70f6c5394d8189162b926bfc2f905b52bfe1008afe9ab3077c6918d590dd134de1458ac105b5197e50f80439a6e1182020c0410cbd00b601680429afb16ac14549d79e9a10f47a746e382b21b8a431c9d710c534ae47b8b1a99bf25ac16d40eb99522e941c480eb08c512062408462872700cc3f78393070925a6430885f10c625a416d4ae1863e16dc5704cbd894e1b82073c0e71479227644e85b69937)))) (q (q (q (ReplayFast.packedGroup 6 0x383c70d88cf17323f5c5c7854f1da615bc67089930a6219846888e4b03622e446ea84371bbe351408a8f39094e25d44a28e230c1615c42e48e2f0b5216947218f251f4a393c5c5834b0b9208e42a78b6b125624a42af86c9091600da1a5cf63081a34ec70f841b1dce219477a8cd711be347c2f48e011db61c547788d771e8a23bc478890f17ba264438b848b08ca0d2c1e68e3d1e5a24547a08c8718023efc7e787210aae0f3a4bacb99171e19842a7853103620454253803f1a8a34446708b910c96264c2b78b951bfa37e459e84f313210f3e18f846b1c1a12147e58fbb1f5631647ab8cad15d239dc44c43cd814a172411c8efd1dfe0f341e78665062e36c24a2cb91118e0cf43af8b4d128a2eb2279c24714862cbc6638b6b090e172405180370aa61a3c1ad82a3052e060c3648b031759045601f8d4514862cbc6e1836117322e3c6888dd51bbe031c0058e0f1c36233c7698ce11c9610dc5c8854f0a62192c4c986451f6e3f5c2b7874b1696359c7588e230472182c7178e431c9e2e2c75d890b1cd60f2c5f38183155a13cc7d28eb91ec610340228d3b0e36106c5ee8d6b10ca11c47928cd71b2a347c4ba8acf1c0223843068edb0bd221f438a8d251aee1ca44758e3d11e23cb44878f471eb6321c6008fbf1f9e1c842ab831f08d638342428fcb1f763eac62c8f57115a0df42e48d4b014a04546a74ebb971e2e645ca864b007e153c4c985310cc234446a28eb10ad2156c02285710b9237e448e80a51d6d045608a82929d732dac49589291d2d3ade23286649d6b37f411c846707120e041d88eb383a60192758c56f1722290c6b38b4b165e153c463875f1cb6057472b8c7b172a0114021865d1b5b11c45f94d4597322e3c2a785310362198425389f68a1f19ec4d5403f97322e3c2a78c2d0a6219842878b8f1732153c61685310362158c5ca856517221984325899314aa24ac49487e916d6157c6dc803e8a1f01142608e5086cf08e42e386651a8a2eda082c3010aca2e442b7850f0fa6060c3f9829f064203fc0828456807f08e42e3854f185a14c40d88661132629542b085590d920c3402284310622167401f8ca908ca0d9c3328d458a1236b23f4c5c51a8a12a2325cb99171e2e4c01c8ce10992132c56f44038ade15b45c8875f152e090c13f89470806192c499892f02a2055419e47e78fce1fa45d34eaf828a2192756c6910e11380e7858d769ad70f6c66ac46717b92a1e27184e6924f380c309ce010c1a3262208c3db0af1038e7b1874f19e22e2c77a8f0b1aee23ac478890f150e3f3c7df8c01190e3d6c0718e3d11ea3bc456f8410878300348018613094e249c792425b854e0f0412d43c78d8e0f1a2b9c2a7054231e20d0c1a119a910261c88d6a830b06142b940e597422ffc052838d069a36c41c482a3060210240768e29174901f607282a300fa0b3a072c0e5069a1092732c02d0591396e5218cc69caf2d544858bac9beb1ddc16d4c999c1e385c43d8e5690032e3c178827d178d1dfe7a38f5a8e3b1e743bf422b9bd208ac6f544159f961052252ce0f0e66182c69243c78e3a20021e0ccc5078e0f0215ac79d02fe2eda159c2b505662cda04cc0210132194201fc389070200fc079803307822edc252850902fe028464c4da5826a04bc5f946bd8d7a36922bdc57b1bd135d66f487f31bd523d624385e4903b1d143bb4113823e207408948db8222045c47a445f91b6117a677ccef08bd237646d88dc886f33bc46e431f863e10da473cd7511cd35e66ba8f329aef35d47984405880a35e2063c0c71af133c672d8cf099af37d46bb4cd1931e334212cc3bb19ad088612c82209c8f1b141f38e649c8b1b147324db99c8a2e4a6b6c0dd1ad9357625c861c904b208c41246d98db22e4a417ca45105d09764bc825c9a0f03746dc4cfb8472341a66eccfb173131d666e8b948d971b2c5cc4bd798ea2e522aac13517ad0d56008835481a308cc068430d8aaa391a125c24b172d02fe50d830c80ff02fc03f4a4d949a2e4a0bec17d1721223640b8a470eba262a1fec05707f9100e1ad8402835706ac6ae4727911a1c9a092c04b027a0492755c5a50b1d3aa67968a688823392c208434986920cb2748c09f0241355624580a51aaa1dfc4914087810e01626dac3e7132135562458d5494f71a6453d4d55862602946da8d16812b0354040c0950101352650e8b3a94d3400c748499d834226724dbcb3f11561a14238846717be195c4d58d7109be29a452e8d49154220d44db8d050286177a3b2c7650e4d068e0d18d549d4f22d445385b4833b06743a2876296a308e4132829a86ef0dd41bb47ab96a21eaa752c17103c511e6238846702c111d623c84098b52102423a8cc505093a8e3468a7a99bf337c73e4d219a420e12750c3951a421cc274fce4111211db63b6828c9d3b059c0ef4e919e8e3a4274dc4df12ba1a044da43c187820a8a74cc2a305093a467ad8c8708fa13c4740416197be1e340b08e909cfb137c4ae8e7d05b53a5e2af8cda9d2b365c749c5c913d93a4659f8d969d1f0f6c1de4e8d967e32aa745c24d060e0ea20c5c18b093519761ed84670085038e7a380e31e59019632e85a900c93a262e48de29d0f0004742c6bf0d860b2a741c14f05950b665c982e104820b62740cfb7172e3e943228a8c9cff273c4d848938c1a) (ReplayFast.packedGroup 6 0xfc3228fb71b860d84063800b1c1e386c4678fd7171e3b4c801806501c603b477380e515d615742b5860b0b363c940c98dd71bbe37cc70b8e310e5e01fc60d8c9910f607cc2cd8f25200612cc7d284cb099219147db8b8f1da605b456f899c82db392c21b8e4f171605b47b18a09027d07ce46e8cf11c462e2c43e889110a63d8c504813e80ff106c69d807f006219620c9c5c9047214b42658b8f0a9e08140f981ff03ba00cc32c84a70146164414f826304ae078a09fc3e7171e068c32c82471be201061f384cb09922e3c2a781a3123a1e7432c8ca91c4e301c1768303042a1a1c1338377064204fc020416d9dea237c2f488531c020aec72040e5971e2e64325803f022a019407180ed1dce3ce480184b31f4a14b426584c90972370c1b080c70016383c70d88cf1fae3b4c2b78b911baa377c305859b1e4a0e5411c859b1e4a17243058dc306c237546ef8b91200619147db8b8f0ebe05b4734886519ae064c11c82e101c9064e72581931ec6281c50483e718c224ac4948db913b201ac0538859091613321cace231c5e390c46e82f11c96393c5c58ef511be17a420683e71a76164420d886519ae347c7008edb06df1c547788d771e8a23bc17d8f2d122a3d042268e8108ee3d5c6568ae913ae10fc5d1848b0c1a0f3443e8d2685f73b4c71e8d7b1dfa3bfc4b5889685e308e429684cb09922e3c17080e483273b4c6e18361018e383c70d8e171c621cbc7278b8b0016233c46e8f39171e0dbc77e8eff10a60f14493416d972205146a78ca50b4e39443c38d2e81db153c1d08731073a00cc32c85c90aa5038e0328b99022a14b425984cb099200fc6e18361018e002c7078e1b119e3f5c5c78ed30ade1d2c0718e230472182c7178e4311ba03b477381931c96393c5c58ef511be05b4575855d0ad60bc45cc81150a5a2e3c2a7856f1fae00fc03280e31c4603b40b6820503e607fc0ee80330cb208e426b42f19bae377c6f98d1f1c023b6c38a8ef111ce103469d841b183621f469288971af635e447582f11e4a172420842f1a0063e947968f471eb6113474084771eae22b444c85c907ce0f246d7859082db3b4c6e18361018e383c70d8e2f0c16390c25c84c9099612cc0c98e4b1c9e2e2c00588cf11ba3b9c77a88df0472242c3a58b8f0a9e2e446ea8d671bbe0bc443282fb1ec6166c4f789f9141212e448584cb0992153c1f3879d1d2a18ec63a87fb070a05b401980411cf61962178c14505e228dc6a742f1971e051420d8d4f1a76190c01e843505e20e543fd42fba006335c68f8e011db61c5447382fb0b363c9217dc60b1f4a383c66b8d1f1c023b6c38a8ef11aee23ac4788e81190e3d6c7a382fb1e590e5604286f285f738f46bd8efd1dfe397c44b83c505f239d20c9c239171e0b8407240ed81c601945cc811509962e3c2a7855b0ad20e841ca8731073a0e240198659094e16442e480a3085e03b433240e597821e82071c065007e2e6408a84cb0992192c2b78e570eba394435e8d2e80cb400c5cc811509663e94296803f0c8a3edc6e18361018e002c7078e1b119e3f5c5c7854f1da62e54774855b0ada15a43a78dfd1baa377c0718f390326219466b8e171c621cbc46e88e301ca370c1b08b99172a15b46ea8ddf171e045429680e30326219466b8f390e9e3ba480184b31f4a132c264803f0c8a3edc7eb8ed30c16019479282fb171e2e645ca864b007e045407184b90ada2e44463840316ae01944268b530ebe14b426584c90a9e15bc23a8ded140e28244f783e7090e19643cf86d70d9230c44f68d0b014622d43c3835b084e2fbc54e89db0b690bee7b188f51c420dba072ce230472182c03285c91a3e3c942f482fb1c960dbc7b1830d13de0f9c24380e485f73b4c6e18361018e386c2b68dd51bbe2e3c296819310ca335c70b8e310e5e33c45c58ef50b92182c11c8f390e9e400c2598fa5099613242a782e107fa21f44488edb1de2105c17d8f6286df370c1b080c71c1e386c70b8e310e5e393c5c58ef50016233c46e88e30bd22e3c20b836f1de22ba421f8edb1746184a23acb8f0a5a08e42a784cb09920b8417dcded15be0bec1a543fd8ada37546e18b8f0a5a064c432860d045606ac1a5c2390ad2156c2658659094e028c2c88df10b42318c5d280e907110cee1ea85788327106c3888d3b00fe1962071cdc306c22e645ca856d1baa377c3a78ee9200604542598fa50a5a132c264803f0c8a3edc32580c70016383c70d88cf1fae3b4c2b78b8f0e96064c711860b1c5e390c46e88e300ca3c942f480e317322e542b7864b007e0454296856d03260bca071c40d01c634ec68f841b10ca335a179cb95171e2e6429682390ad2156c265854f1bda0c3432c84e30ae617240518df105320c0463c40c38c16370c1b080c71c1e386c7118e2f1c86377c5c78e4f19e2392c68f82e119ae219406187a480cb08e42a78dfd0ad2156c23a806507120e0417982ed18c600cc2dd8b9a80cb08e403283b108ea0cea0c9cb910972359c5ca8b8f0a9e231c3af8b5516fa31ec121834b09722e443af8b550486064c35e89d883272e443af8b5518f62df44638d6702ba0b6c349885b0326166c50a89c4869724c449986bd091a276419e815d0fae05441fe82db0d720a0417c86811b4201040f0849a822b00fc3228fb70c96370c1b080c70016)) (q (ReplayFast.packedGroup 6 0x2eb44e18909141a276448e8b6916c6057410787d682c32eb40ae890913b103e65cc8b8f0a9e338429886611a2206c45c880f901c6129c4fb40f981f22e645c78d111722153c29881b101ce264c3308ce1005e15bc0b084a702da0cb41ad839d04721b1450a84a701ee061c3628a29141a177c5b5863b0d9e16c46ca8cb90b9601fa0c3c9f716d6333c5218a0d093228bc51185c9006e06120b0cb99171e153c29881b10cc22e540b08015167906162a683631d4e2c0c550416d805e039c3628a1517322e3c330854f0a6206c42538d11172233844c9856f0592091c0b6802f171e2e640d884a701ce28a45068b6b13ed05b64fb8b6b199e290c506848b0f3a28bc51180a30b9215c441b803704da15341b182971d4e2c0c7364161971e2e646708d11172a153c6fe80f9172214c40d880e71326198450a86c50ade0b24123804501ee16bc2798b6b1486336c6b38eb5014636543ce86490d0e26ac6c788f719a103e65cc8b8f0cc2153c29881b1094e13045c78b990a9e14c401780e70cc206c42b18b950592091c0228ce11a2215842ac8b91142a1b143ce84a916d6333c50684991452171c57c80a308c603a433240f78b562cbc2c740e7971e2e645c9803f0071018632b87450a4900fe06f80e10cb23382017cb99171e153c01f80610992132c017858701ee103407c8e4701ce287c5ee40e79ae2039a07dcb4b180903e65c98adf007103de030802f173214b425c803f171e153c07b840d101e2dac66d8b9f16862e3c34288ab0d8a28543748d210dca35c4691814d07f20e04315869f0842119c47c865703320aac0ee89e5008e2e3207bcb8f1732018426484cb17262b7c01c40f3863e11aa072c54f07120e041c8838d01c900be5cc8061099613240178e5081cf1a1459f8bdf1a4605341fc83810c62119c49a89ab11ee24b2042c75f1cad00be0b08b9900c230b429684cb007e2cfc5c7854f0ade1a144558a1502da00f451e847b086a039c07b80fb16360a2c0798bc70fda021447b8171005e14b42a7856f0ada0e4c204849b1722196446582f905ee0bbc3f982cb13b20e52017cb951256341426a8835047220042e48591094e00bc0f88b9105ee34bc36a80a7108e0a6414b80f9030905b650a81610d8a00fc455868517320184616852d096612e45c7854f0ade356c5ef8d711a42348c0a683f9070218ac31885d70bb617bc49a8187007e2e645c7854f142a1b146b888ab0d0a018461684b9167e15bc401816d040a099a0b6c6c5142a00fc5ef8d23029a2e645c7854f1ae20fe431889350d0a018425984b9167e2e54497856d11ee2e444da855509be05b20c3c27f12523a846828187142a1b144558685167e242c14182bb18ce2a840ce8b4509aa20d40f38197042221ca0c3c5c9078a31a42968b8f0a9e15bc17b8d2f0daa06340c386431b9e0b6c0c987eb03b90f160f48b90872b05443e941e9847207740f481ed05362d44135c26b03b50aee59f8aab12ba3a6c53081970da10a0e17b8d671a5e3a8c66f427f967e2e544978391071a23dc4d589b50aaa0ffc1fb84df051d099e54188350e8a1cfc16d8ca11a5d08165e58e6882db2854362803f11561a145cc8061185a1d7c46382f7100612e459f8b8f0a9e15bc5ef8d711a42348c0a683f90c6224d41028d2f1cd23284541816d05b508165ca892f08060e441c68b57184905b63a2883482c32e6403084cb09922e3c5c98adf007104563ae8d2e80cb17242a7873107420e740724061807e2cfc5cc8b8f0a9e338429886611a222e4c0d88b9100ca203c0308b8f173233845c9803f00ca153c4c98d11172214c40d886610ade04545c78ce1007e019468880e317210456206804517ba35ac210847111ee04545218dab02c10186253806119c234440718b9080c310343428e471ab633b457d8b0917ba35ac6a5848b1ca217242388caf00c213046b8819906b625745f34115972622ac5ee846d08ca15642b085c7022a22ac342880f167e1b0439f884b09aa060c3ac8239176d04560368239198a0d9c21840e39726203c4558848811f03743608e8f1b52364203fc755153101b65c98803118e10ca032cb99171e153c29881b10cc208e42d7403f9732192c08a84b90992132c2968065165e16242c28587007e15b40368b951d723942036ce51171e153c10b8cc703e500fe08a80650b0e16142c08589173214b426584c9097200fc3258b8f00fe038c1028e5117222e3c2a78b6b125624a42af8e4700da2e3c1708e8a80db212417a808f014a122c3ce803708520d8c036816d004d08160718b8f1732192c08a84cb00ca161c2c285810b1214b4264854f172a156c2b4840d061a391c243857301da0bd41768be518f20a0c3438d21071a10b472a8d0b1c5237b432f41ff95be26720f9c313014a122c6d8416d85de2762076cb8f0a9e37f404786a700da0b3c24d834d070a03962a980330cb1038e5cc864b022a132c03284c901c63ae472840e3971e2e64325803f022a12e426580650b0a161c03f84c90a9e2e542ad8569061a15cc7288b4b172216142c48b2f0a5a153c2b78b6b1bda336c32c882301460a5c14c81830622090c66889d902a218a203fc56f17222cbc2a78b4d198e1d7c5d68a9f048609fc1ad8aab0e2e2e44463890b0d7a2e544ec80430cba05746d64065973204542598fa50a5a) (ReplayFast.packedGroup 6 0x1d3c72c427f86220b52133c0810591097625a853084b72e4c45586c500d9093e5c78027172e12cc2a38d50844716ac59a859681cb03944ae408f87ce023a0f8c4cb099207c210ad0030b2e169474042138472309a108c9c10a61083e1ad890b0e2d07c65c98adf0071023e245808e83d31b4c30441d39eae11da0e8c3d514e907360628c6e833b2e44465863c83272a243b0418797b23bd20c2cf5908ed05b614481cd0641058e2658659094e301a09fc659167901060208b90820b1e7463740f992ba258c54f40ef8d0239fa076cb2f1cb5039e46d82da81cb1a044e789b4818706a40b140938b520f542b8408f8b922f8a044cb93035a00e45ed82d880c316ac5978c3280bf090419d40478b92093c601404193b201041654027971e2e64206802680831904463833c805f23dc5de40279732009c01784c90996394201bc803150620d2017cb8f1732039c013802f0d0a2cfc2a7856f0a6219846888045172200dc2608e50806f0bdc0478037167e1a1417b808f1ad62f7474684711ae22fcc3aa89c4806f17246b58bdd0e2e122c0528d5308e232bc1ad84291ae2278c16d895d0eaa16b42d8402f9732009c01b802f008213242658e5080830f9c79c8dc306c2031c0058e0f1c36233c5c7830d1ec634ec20d88791fae153c769856f19c214c43308d111c962e446ea843710ca335c70b8e310e5e393c5c5804107ce130472840419f6e19140238b9107ce1d7c728832d06b601044fb40479c4608e43058cfb0b9215c40238d1f184e3e947738e011e4a3bd476d88df0e2a3bc42f48d7705f63d14796891511de3d04643844d1802243c7df8fcf014a122c5ee872101d21a3c2ab83cd079d01065a68bac805f009c5cc802f0992132c728402f8e9600dc6e18361018e002c7078e1b119e009c5c7830d173234ec20d887901ce00bc7eb854f1da615bc67085310cc234444c98e4b008a2e446ea843710ca335c70b8e310e5e393c5c5805f1a222e442a78531008a06c467089930cc20c342ac85610fd2171c11c818715f2309c2ce8c9b02160bb4020836680bf021471182390c16347c07b8e011db63bdc38a88df11ce011c7738ef105f635e4475805f0b92309a02fcb910e963d8c7928f2d14d2290c1e5818317ba11c46cb863b0ff205d42e48bb0808f06c42a7855b0ad21cc41d0839d0ae6074c0e88457065a0a2402f82c880832cbc65585c70d7a231c40d8bdd0d9211c45848da504ba041431d86411b2a0b2c3a987390e6900de5cc8027171e00dc26484cb1ca100de5ca83e70cc237e4728402781ce00bc5cc8b8f0a9e15bc3628a1501f212e461684b30a5a009c34288ab1ab62f7c6b88d211a460e0401b8ea1008220bc3628a1517be348c59f8a29121611e423389b70ffa2e4465c82130d6101060208b3f100608140b68a83106a166c03040418b92348c0ee81e9008e119c5c88d23167e195c145819905562e344ae82db0fe61d143aa87eb0eee190443683f900822792032c3f707fe10a2020c7230c5900de5c780270d0a2e6407c80e70d8a153c4558d21142a2f7c6918381185a14b42b78b950ada0e341c88b91006e12e43628478806f17242a98ded0cb1009e5cc80f9185a14b426584c90972285407386c5005e2e3c2a7856f01ca20bc02080650b9208e40138b8f173203e4072802f185a20bc29684b901ce1b142a7856f040a00dc1758033188206740ee403784722e6407380f9097205b42b780e5005e20bc29684cb09921b1432c84a71be203b42ae856b027d009e0618b2f0b02161c5b58a31141a12645178a23196e24743ce80a50e2e119c6aa842906ba0d6c5c8835f006e024c0c287890f0e27642af8bef05de19a42228089004d030e5c782390b9214b47eb854f061a0f9c6f880ef07ce16442cd8f2520063b4c6e18361018e002c7078e1b119e182c7118e2f1c8623745c780651dce3ce42598fa5185a14b469d841b10f2064c6ea886501860bc466b8b8b1c96347c77a8e0111be3b6c2f4836e81df2e442ae856b030e28ec05186590066077410a80ee833b2efc3f7805703e22e44463875f067a1d844ec86710fe505b65978cc681db0bbc5c78b9113b2231c3af833d0916329402b86411bca3104165891d015236847528734808303945cc80f90a5a00bc5c7854f0ade28a4485804100660e145df83970fdd0106073802f142a1b140728a29141a2dac5c7830d173203e4616890b0996132425c856f0cb2129c1238df1008228543628a29141a2dac1238df105de0c342a7855b0ad205b463c810b0b92164405186648083177c3fe815f01da2e64616852d0ade02145c8855d0ad60102076c5c901da028c5c8855d0ad628ec0c3c2a104b503b674a85c9173503965cc80f9185a14b425c8a1501ce1b140178b8f0a9e15bc5ca855b0ada15a45c88187165e16242c085850b0e2dac6638a0d061a37b42b984990cb20bbc0518297030603945b586c5169628ac5108c67175a3a9c65b890913b230d2072c0e501da10a423382ed1c5232a20c3cb9517322e3c07c854f0a5a061c5cc8b9501f214b45c7854f1bda2e645ca80f9099630b426484b901ce00bc32c84a705de05b417941879bda196412384cb094e2e3c2a78b951bfa14b42e480a30b220d2c07282ed090e113c3f88dff04f6088c0f1416d8ada2e4450a86c50ade2d54463875f15aa))) (q (q (ReplayFast.packedGroup 6 0x1022146ca1f17b9028e67d80a2811b02342744269915e0f220bdc4e307fd04b65cb88f917a5032e1408c42815b0ec41a640a382f6028c0968b970196028c056412d8b9208d420640ad892a015415288af025a02b42b683e7051a13242658e51123a2854076852b0a660dd41bf8bed19d2250432c82ef071209a2146c56d084229ac61e4269932e30f2051cb97060612fc3228fb70996132425c812d019605ec1528239115e376c79c85ed1a76106c45080c700163e94056856d090e0f9c2f7895d0146121c1f38303099613245cb812d0ada223472880ed05fa06bc3c183270a66169c27985cb1239028e711860b0b9209a446a855317a215445638b9d1da63f5c23b81bf037606bc4ac82bd1b82342c725828d0826028c1b5835b1c0210dc18888c511a236c470e8b7705261cb402683b70d56393c0c18385143e2e2c54d8a9d0c4e2c0c4a686e50782267c0f48f6281db260c07643398bd223a217ec12d01960a9411c83e71be222bc6ed8303097213242658b971192121c2f7856d082606ec56f8b9d08c6154c23285ab0b261704299866705fa0b7c16e430381960a942b68b97088a22bc6ed848707ce17bc5ad89f6854b037436288f483eb08e451d417b83ea05ec26484cb00aa1e7471d417b972e0ce40fa88af025a02b42b684210b7601541f38df902f615b41f3849500aa0a946198df10b6216842e08475166e0c0c6f2841682f7345c0bd8e3a865728a46978a0c854b206c66d41f5825a2e5c06588af0bda15b435c8ddb0472121c1f385ef0c1212e425f84c912ba107c5638b9d189206ec0d78959057a104c1888c5b11a2277c0fa84d70b92028c0c189ed1476134415282a905b6126c3bb832b0f522a6c2fe81de883f2e5c2b78b5b0aa616ac2c985d5083d1826065848707ce17bc45786b91bb62e5c2b6844516b627da2fecb450e1d17be35c88af12e61b3423045ed959235220bdc17b0f390ce62b680dd0d8a35b4247833907e6116c2f8865900560dfc29945d78cf6310a2e5c37517d916ee11d8dd0839b0a8c0e644c18cb227da065c0cb0992132c26040cb815a121c1f3846f08c637e406584168983121c1f384c08b3f08e42dd82a705310cce00980170b3d0ace1d883b705650c6618c8324851b388c1b58b971a3e0a343a38b3f0fee1ffc26882da851b388c1468d1f0c1a1b64199459f8996105a22cc0cf08b115e63fb87ff05b515ce45487470f7115be5cb874315561ac215cc68310690ace15c82b2869b0d341d6402f948a00ba096c3e70ae612cc5cb84cb099215bc5b589f1188e02b42b6812d0ae6132c2648487098104b62bc8551173a0af4295879d115e04b41288713180e1a1c6ac45798966132c26484b9015a15b4243857900aa1e7408284650a5614cc1bf802b0cb238cc6f28df106060c64333452b8992132c082846d0f3a015424388af037e14ac15e8e3302c637946f8868706060c6462286e48af322bc6ed8c370aa616ac2c845738ade2dac2b68b730be20ce4492856d0be20ce40568df88adf02b41f388f501aa036432c8df9082d154e5cb895d0f7a1ed42cf454796b20b2a096c48700aa0294189879d025913ce6978a30843b087416744dd862613720fcc655152507d612881f503f2135a15dc1bb05762582260c0cf08de118a1fec80f19b50af60df83fc85730af415c82ce815b0f9c05641cd82ee0a7a057cfd70e4102b60e680ad015e132c02a879d1c75126631281df02d62de21d7c9a70c8e0d7e3408c42839b0734055856d0be21f3c0db837b1239073624a80550ada0ebc1b987ce815b07341af8499015a12cc1f7841689331694259859688232cfc58e435f87ce10421a3cb970e862aac3e24345868a0d1c1af44938bfa271a246c69b09be240c5aa89c6882326942468b97039a0d0c20889f709722f442d58590843334bc4cb82cb0c460862246c48d099602bc1ff441f92ba107c73e870507720eb2246c56d091a121c230448d86f61f3a23dc95d17a111e62e0849288ef069467c42698b9227b20adc239186616bc0bd815b04d20a7223ac41f083a0eba195c35b12160caa235cb2d1c010c6e2a7831a86d721e46f9836b19ad111656587ce887f1d4439b40b9816602e45e14421835e17c220bc56d16e60ff42f844098d5201360268403876e30520e6c1cd080610243628a15130622bc1a180af0966132c5cb8be1165e2aac208840d091e01543ce8e9b0bda189438f81de8813073420186c5142a260c5b588af0ada29ac2f887cf036e06bc4ac854d062210242a886c5115e25cc6ed8cfb16b51026206848f00aa102400080ab0abe2ccc05e44118d8a22bc4b98ddb12b9103602a85c91c7602943e8879c881306fc0db82c90f3a3a42201c403015e161c26583fe880715b42f887cf06720dec5ee43ff891e35321fec1b70591073623781cd015e161c26580cf090e118a0e6c46f0ada17c419c81cc87ef12cc3e7429b967e1cfc63e86851156060c26a829a879f1e746aa43cd91560f263628808878b390467843a1926e0b221cbc8610da10e565508c4f15390e4e50d8ea6872304c43a2803687130c2c6f2431f88360c7a1b7c5ab0b250d9e4ae882c869715bc5cc433d9e16239a190cd250e9a129218fc8791be50bce6368e5d064d0bc65018a0106c50b664b389688577311c3d3429788de2f72141cb951dd2) (ReplayFast.packedGroup 6 0xf345c9447788ee2e62026c04d172911564be8a7a84bb09745cc445395b21eaa227c1371b4906d61f681b486cb30f45c94355917a17b215ac97d0d79084e4be8696803b007400c821c803f008c00f821c83ef060c0fb87d483f7266453c41d7814a32ca0b5c95d05b6240c5f3414d866a15d449e40b781b62e4c0a08b8f140e11544f789ff08a602dc2e38b99048633641278b95068624a44958661047216c41098ac315f2157c5cb85ab135634cc33d879d122e02ac0fd89bf164902de05b8141171e19843ce40b78002036c5c98141171e281c4fc845513de27fc22980dd03ae2e64688854f0f9e264c127834301560cdc1978335172e02dc11c80f71a6607ec4e489f717220d2c3d58239171e290c75c8d671d2e2d2c5ca8d9502a2053400182a30c7a15fc5db818315aa1f54753816b03bd090e5cc85f117ea1f3a0fdc0a50da502de05b8b1c83af2e3c5038b93173234442a78b910f9e14c454a834b068e2df20eacb971556075c54f414181b605020e5cb99096a257a0c4c8af0e5505565648b2b03a901e63a1877680ef01e403b414197320ad40c48b93018a072c3bd815501ba314c4f78b911a3636dc6218781173211544ff8453132610842a5853f0ada2e54697824306aa0c4c11c8b990ad6029c2cf8141024607ec68b43558bc6208c4fb4243904a178c344824313ed072e06e89ef03122e4c0e580c5069b22bc6db41cb973233ec06e89ef03122e640e582b513fe2e5c2e482130cae06640628c42868f08ec2ea8b030b190ad626484cb0f39072e5c98a0703962e54494892b056a157c13442b597320ad426484cb0f390ad622a89f684872e6449f855116b5072e5c98b990146072c5c98b990312281c22a89ef13fe2e443b282b5069a2c0c58a8af713561cd468682db04860d2c24e87cf0a8a0d1a1a6c23b0b2e16ac53989aa839705545c98b990312281c22a89ef13fe113c06e8343044a031413488af0476104c3728627029a32041c3855f0aa2153c2a283b707622e5c0e583111d11072e5c882b50e56165c5398d7d05b505565c98a0701ba0d345c98b990312281c4f789ff02aa1dec5c881cb000224a45ca83330f39072e5c98c53173203744cb8c4105de178c4f4884f0d16214441e80c501b2072c6db86e50f2619643bd8b91173210844af834b0ada15945cb8b95175a25744808df4869b22bc61e42c78e860d920e5c7950f2e1b920c4c189056a2e620c4c455140e036c0e58b910eca062411d858d0b910ad626584c90f390a266c6866c84872e443bd87550dba090c0a8855e83132e640c484cb09921e720c4ca0701b6072c5c8876503122e4c4108b991a5e2e5414488d7172e206c2b185c7160608ec4fc845513de114c68782c717c20d0c1ac8355075a0edc1d882a305690a265cc834d173233ec4fc8a0701b62e4c0e58b910eca2c0c6878b150312208469780dd176a08ec3bd868708aa27bc22982c717c22f9c1a188f706b60cb42af814d05121d4454f88770f822de4330879c869b33ec5cb4289972a2e641a5849d117e1f3c1d686b117ea0edc1d8817105460a2417a854d0f862de2163cb910eca2e4c06e8aa7069a0b1c3b38750869b2a945c9877b114a1534461834c8ecf21dc06283ae8ea32e4c5c8877b115e104a0e5c75103962e623b2cb930ef609a23a8c751173213243ce4751801e004c5cc865883ab22f43d741cb9a222e3c0ea81cb0cf61d920e5c7511a2224fc4958929140e115406e867b1a5e072c06d86108ea31d445ca41d599d624fa0e5c6810aa22e5c11d81d5039603dc671896f041222bc60447658ea22e54697893f0a8a34446488b9683ab07546ce47518ada29ac2f88b93034a028c5c7474d86e60eb239cc2f5115e0b5a39bc2f516b907260e48e828e6b171c10947318e862db2397c1a5171d0e0e6918382817b2e542b680bc8e5b2e3c457877b10e11cae5c7877b17891c8e5cb8747166225ba38ac0a312822e52389cb99036e132c297471197321514259893e8e0b323c16446f3892a048a36bc74716621ef2369c0170022129c2e484228a932b2c2a446cf9732154429840b78b562cc42cb402981b6122c1f383070e2e023c0528029016e334c16746ab835a1e2c5c9469f93a614c2336cdd517222e3c6e087751c69185e5c786250f6e1ecc45e86168cd322ec3dd465f869633f232ecadb17590c0e1818e008cab029451d464f901e2eea325cb931152203c610891106220a62324cdb70a4910d621a8d208c7b260c597802708163a6228bc4fb0596145c42246319306193a316c1a513ea2e42309cb310c1b263c5d74609918623341b6434d8b6a2b241a645fd8b922e820dac4c90dc1019e03880670851014e16481b500a517be70b8b771c622b322e5c1830ebe0a4a042cadb010916ee3428a150dd115762b58b988a83037422b442f8ba610ba295c3a30cd90c0e20d88a11bbe37cc70c872b0eda0c0a274c3570cd911d64ec8b0a886f1e7402c441f901a178a20bc5410a6510362ae853283af075c41644099c461d921e4ca370d22271a10fc7f10d0e285432b421d9bd237ac5d18b8f0eea2e4410f821c82ef05dc3b343c18baa029434743898476203c142436b87a22472124cb93060e092453b434d94262cea181c41b1142377c6f988650c1a326470787330c16224217ec9c10a9e14ea152c9df015a)) (q (ReplayFast.packedGroup 6 0x2a143de4945860e029414c4935973212cc670493387c229d2432c865172124c649f87cf13260d2c0ae492f9352340450f8460904b2e5c59f88248f4f1e9c6238432925b0db443484de82bf057c2ef492b897214ba141caeb1721099e1418bab1c7904a61d182668137026c0338128924f0374362851a893f0f9c2c943bd8026003424f83bc922f245c5c947fd8ebe197200bc017001e004c32c87fc924b16a4491c4bf0b31225e71e8d7b1a82225a48bc0a3149a2e420b7cb97002a05ba488cb97048e38cc0b7c33702dd1ebe0dd87ae852712fc1494867802a004c43347f589961fd2486cb930d8a3142477c6c517bd0a4e120829283272a040c948378182312c63b47d581a6021a282cd651ac630fc38c8ab281071a1c04186e8824f122c093443b9e9a276c7a7429387aa1f5210acfd7173208e480184f71d0212cc10a42578a0a0a4a08ecee9172a1d3c47140a991de22bc17a8257173208e426984cb09921e742e483e70b2616846f880a5015206c42968163023a10ea12bc23909a62e6426583e709921e742c880a90b92029411c81a503622e440b188cb0c862b6c355826d106d02a65cc854f0472134c26583e7099224743ce85911be217240528533015216442e480a50472095c13d82991292058a054c1db03c600cc0548163087709b414c411d972a04741808317166e3052118c231087523f61518836882f156c20b48ef85ea2e4c1268b99035a293a2dec5bd049d239618b832491c318dc33148598c8621622dec343135502f624583e508ad02d65ca80bd091e015405a85bc91bf270429948db972237543ba884491b317bc727406380c61ac245fc6c51b4d22f65ca848705491a8e2a486a28793273c1e448b38972359a144c5590ac22e9204ec28910f901a604e80690531229645388b5174d131668e8b988953005c00884c5095122665c7862316f122465ca890b15b62f5a439ca430c9d21b646f88e11a823bd2432cadb19491b4e24a80a506a61b4a42dc41b10c9214e42989b090b328dc384439191561a1459f839090a70d0c472485187ce1c5a427c6c519d9213619380268fb7086c3ed484b959e35d44ae88fd0729211e4bb8c2e885b02cc05d842c88a330fc2288e530e3521166ef8df28baf285435f85d6908312e425f8be690730d2c2f848379476350a416c3e7041d16ce14085b2904b2e5c52288b290030d2c66e47e584621f945c747ff9726232c30247fd9246134a3a9cdc7172501ce3a98cbe80d301a4039842885231ffc14847f98cb2024a377c6850ddd169e4c285a68fef2e642b684768fe3172466544ff89720d2c27f8aa08fdb25741ca47eb92b62d6a0dcc0cd03711f562e28c1e8b5b2aac3aa85ac8fa70d4c49e47cd8e7a1ef23e2c775171d057e0af87fc8d27290c735434985b62a0c349885a833b2e443aa819c86630cc41a447c19ace2e423ddc5690f7506260c48b8e8f77170c192420780ae0d2c3e682068f7315b45ce47b78baa109a3dac0491a711ece06687a08f5f15142b6853a8f57121c230442199122e6218dc34b048508066648b910ada0c6c2108b8e83df07bc10088348be3090c55b85f08f4b15b429947a18ba606e23cbc3371bf117862e285e08ee71dcc5cc479581b60efa3b9c9830f2e11bc34288bb143e290c4c383eb13121d1c598848b1c2221042a08b9301b203543728db7101e265c3ca862315da2ae45bd875b03ce2e4416d877302591e5e4c183eb17b91dce3b9895e8f2b260c1f5874711522cc44078683106a065c722883917b90fde5cc854507ed07e62a481f88f272e443f086330fa9139e5c886370fc2136a1c1c693139e271a148c7f71afe087212ec23b101e139a124cb99099624fa0f5c551069614da0e3c113059505ce24b877082cf028c18d8b8e81cb263c5148a1517321b0c4958a0d16d62e4c0728b9101b62c42072cb9901ca153c6098b8e81cb071c5cb8641125628a44858adb12ca177c1dc86c3131e28545068b6b17262d2c072892b14521b0c4c78a15141a2dac5c9877d171e08cc14840e582e6348c0b3838506862cbc072862314aa2e3a072c97b148603945f341c78c8224ac514890b15b625942ef86c3131e28545068b6b17262e645a582eb0a8a235c3c980fb079609c40f58383038e1df434f825d171e12dc56f8248870725942ef83b902e60e0c691816708ce0e1416d834301dd1cc639882da852b0a5414943838bbe25940b983b907051e4e49584b9094633840dd8b8f17221904607478f896623623b6c1830eba1d6c6f38b908247172405283130d1e048c03382ce8ecf17542e28bac8ecb0b844864751918e181228fc5d50a3d1cde0ef819119691cd611c8e888daf2e6423b86bd81462e3a261cb99098617c227ecb910c862b6c27e46b393121aca34bc4bf1b150a3e1ad890b051d1a2669186ec89131224192466d8b921a9a144c41b051119a65a78b89171d18f61d189908c4f32bc1a18380880b04bc09a84df12f626b2090c0570c860c1c0904361880a37a406383611b8637045fc8dea834f2e445c781a70f1d0fe669183f8854b0a945ca429b90160a6a2f6c36517d5126624c8b8e87430e8c1d0445d897e1cd2181c45d060511d623a8b92872304e41c845e3915e1cda2bac6d7172d0f065a583c0893b19a45c740ad815a2e52199c333173109a61348b92879b) (ReplayFast.packedGroup 6 0x2e5448d88c90e0218fc65d85c90fd62e5c4a08963079a0b2a48dc31100ae25aa1e6c23905350ba650a86c500ae256437b878d0a9e0ba449c83cd1326246c32c446f82b211ba4b5c48b0346379432c8d1088df055c23749598622015c24581a31bca1964688403d807a348c45f4949897234424a2c1570dd912167068fd709090ae641f8a8312022eb205dc139026219f436a803709aa029c0fa40b395820ae204cc0b30176109200cc01901311bd61f38460821f043c08886f4926f290c49b48c183722c9207ac4b3097e03d45cb483187b6119c637482f99f62e5a36dce230c161b6a3b7c98717251ca65bb85ef149a383a2fcc7751c4a1dd472585f9149a388c377ce2b0c97182c65145f99c1e25f228bc48b167111ee3a58f391e8108c618888c7053108ae6f48deb045608c410e406f8b9202942b889f7047209bc5b5864b00dd11be45586ee88b334642fc405580ae0152212c425184610aa11ec0451681045e42d8e151a4a3b9c5ca8c3b0a0a0df2034c24d00520c1c24580688027045c0098d1b172d004e08b8001047a004c6a580470f39102650f84671355033e76e8728802706e40098c09022d004e5ca8b4d047a045c52889070002256c009823d1ad5004e47b8937165e2d9c5b087110026033c34a8409165e22bc5f08aa50c8e269c0ef876f132a23044184409971e344423b85890b0e009c3ce81a31b5225ac32c4013899609244a284cb0e2207e40b88013036e1c4c122840917ed08f64a08b94844b06ec5c9411f88de116208bc47b022e089423d8a030b92252400083ef1706322a08bcb950222045c08f85171b99089611e8225172a20bc5cb447b94062e445098b93172a0f9c528809319f615c45cb85ab12b206e441789f517ba198450f8b8f0e5a065423d4a13972a044408b811f0a2e25641f385708acf2d342b349d59726203c4ea4a03972a12cc5cb84cb0002250472849f9969a1ff24fac001022e047c6978e5093e3119c1b546ab87ea260c2c6453d90f2385461f857a847f034c11f8080819f033c29e41c1835e07045c786ab172118163028b9293df2e3c0d2854f042d27a62a7853a93cb397c3a78b9493bf0cf44e988e691b7106c46d8dc293af380c4bc89d39a823bc21e1c0510785271e1a587ce93132624287466385b62bd43128b070e3e198a4e2c27304c226c2357cb9111961dec35749c38b920f9c2144483847630d21d9cb950766120c1d649b78472340a4dac3270cad06060528a6517fa060220dc41b1be6335c5fd885a933b2e4c06d830b0a352666480886f1b89263e2ea85c71541261e4ad8cb092fb224c3058ca2926f2cbc0dc8bce8e272e642b2871280ab01543144605915e1812492c5c506b2342237ac6c1115e1bd2472ca430d2e2e622b9c573171d22de0bf85ec90e71dbc57a46d990fa2dda337cb950cde0b22277cb930f121b62275c5c70472249224bc343126d11ae42d8e1485b3125c47242c585b22a0a035c6bf00d508465cc854f04210b0e2778c1109d50b06711860b1c560f12157ced31c0625e45ba8ef1003e0abc76d8e2508d50afe5b382c305820afc162857710e51fae5cc84b3084105160a28df319ae2fec757431f971e37043ba831e850720dc7128dc30eea0a0c6e0472f916e1cba399c87b10fa233c5bb873288eb26243f541b388ea06ca4bccf0d1aed25d67868d7891cf3c3447349739e1635e2436cbd910d9237e5ec8ef691432e2c436436186c23872005c3610015031e0638e1a90fb031c70e487b818e002a334c66910f521e6334887c906f19a470c441b883621e2416c41b114105160a28878902f15441a587ce82531e7409441f983f22e5a15dc1c105751e863d08b98898f0054263437191be2e62046c37101191fd62e4882c8083206440b80408cab2dac64644d784aa135a326ca530c99105e20b8b9882e720dc5c8410b83521fd2084c30f02e5041e2ea8654807f00fc5cc40fd8212042c08380fd18ad25be4be8cc0810f0354043402d81ae071401648d98b9209441f785928fa70fa4433416f802205ba017c979005d115640384548f4306ec251475d9a362e5a397c8cf0e5d1cce7278cee8e5f23646774475828a22821f5c0c70016387446743d387a61f4a1dfc0a30e5d0d8e06187a0837325bc5c88b990eba25ec4c1848b0e662c045898b17161a26244c383eb0f2a15041df8b9301aa03644ec8659047211d41b182430696172438b80a517620d6c0dc8a6692df2e64399896f1732260c39983eb13221324688496f8a9e09223aecb990eba2e4c1888b17161a25bc4ad836292df1ccc4c4875d1726261c4ec8b91034a153c4b784c90a6125be4c1875d1726261c4c489d917221ccc2a782491b691d764c18e6e89fb2e443c384fc898f131c49b44fd9722232c27e47338e66036c4c183eb0916115a26bc1830eb61d745c8830509ad1cce5c78b17161a260c4c489871a96037430843dd8b7238b2190c7330641021e1ee808691bf153c46f496b8816219a350cb9115b631da326c75b17651006350864d08011b8e0ab86e2811b126c1ba808c92d3055c26d40c197222b6c060839b05b5102656e8adb057a2e42190c3210811259e1a18704864b15ac192496597222b6c020495b8d8a03746a549458cc22e3a325c0a5128a192a4acc5a511ee2e5a4a4c23915851cfe5cb8c7d0e7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a146db8b8f007a2e5c59f88ef0a9e06941b2814b07f218bc3c881a7039e067c26881fe8a27092468884c913e113fe5cc80a309fd04fe19a813e89ff1fdc5c744fb9e7224547a284d792e6274c4ba44ad9aca1c7c6b1446f97ba1bec50f8c42883f0294245871c841f1be45ca820f0dfa177a10bc2170e690bce6db89b503320bcc6e942679dba3bc4133440f9c720aa471b4021804600843564401825e04c44f243cd826e04e44f2438f895a257a1c3ced300990aee3468675083d0ae664390031519086e33e86d509aa368a0ffcb8f167e00dc0ee868304361d5c16d41ed900622a43a387a7107a20d20a1c143127d06fe2b284bf034a27a205dcb9912be12dc05d41bd9126192a062c8971e5902ee0d1863c806300c431e40359a3606f45cc80bb006a03145c78d110992132c6da40c5972e2cfc45588030d0a1d1c41a8e4707ce39bc245828d086603143cd8a0e837b2e641f380bb037a203c4088017099236d20dec0bb1732346c0de8b97167e1a14455874709aa07d20decb8f1a2213242658db480df0c4c037418d9c460ae20a7ca83070d050e27f853281771b1405d81430d0a2854237814f071e26143458d1b172e0e4459f8dd2829f1b140a18a1508de1a1405d8803006a22ac02b814f17320aec68d8b970722250459f83e7031a2cfc4018747149200dc500828a831b2e3c01e854f08ee25240ee8a410b7a07b41028a0112d6122c16d882901b61b34231414f82a22e520a1c18d0b3502ee36280351156050c0a781bd1732346c5cb81bf0d0a28542378941167e34140ff89411a0a2cfc50a86851732070445587810e8e265c19380b3106a32ec11c895d079a029c0f380bb133217545d685f7097220e21e6cb3f17320b6c26c88f90a6206544d98521152507fe5c78d1108ee132c26485bd140207fc41441bf831a166a0dec1511729050e36288ab00ae06f40a181bf0c7e0c4c34285171b4d06fe5ca815182a22e620dec18d006a22ac0de8b991a362e5c1f385c9128234143d382bb060a093406d859304f20b720decb95173215b436b418d96d6063468d8937172d06360dc880f006a22ac2ec824d0d8a2dac4aa88a3037a1f1c0a783cd07ce172468d8b970c2601a406d82dd14620b8c0df85bb031a1ad21e6c80f115617641e680ed0eb90f365ca824d090e17245cc8b95060a15b4152418d82b21bc40c684010d39072626a81f4837f252c0a789411a0a2cfc2e486c5142a11bc34288ab1a5e07244b1819f1cd220d411c886f014a28ea0bec80f16d6184a08fce25058100d602b83110f9600d411d880f1732047c0be8513037e056e25f8a86823f2e6401a880f1006220c405823b0f960c44455805702b61a142e483e70b2616ac26984f1002e12e42648b9700de234446286f70c7218fc682890711ee25042aa811f0dd2077c50d8a1d0b6a2f445258b8f07f206943158a410bb61d8c54e42b7856e37220adcb99172a028c3fb8b8e818b1a14455846f02b603146cd43878da20b6a14bce3d12e90a3614b828c85d335b414642d388ce0412026cedb00990a3614686e4858b2e5c4888eaa85733894377429b9c4a224a0f5cd23070d07a65c789970a8d056e0ac894482a315b436b40bf817e16d20a0ca1f0f19048e3da812280df122c023879d15c900d63838034809b237c4eb403580ae0c445cc8035171e25aa01ac03500ae0c442458de5028200d4737806f006a01320a0cb9911560f9c68d89a51a962f747238b9701b21a1459f8a1f0e8e19646db893f02b600dc47c81f880df00d402b83111156222c4438b99091635ac37a896b1a3626945798b0d143e2e5c24c868505161d1c26a8835150607d2031c3d119a900c6245803101b206fc3f7845b1a46287c537404d891622ac6b586f51a3626947238a1f172e1a140dc8b3508de2f7c4048747016620d43cd8a4300c500d601a85c917321b14455804d111e22240dd80db049a0f9c16982790b2501361748b99171e0504174804d11921c040378151171e1b1418881e9110e27f43888a79172e34bc2e48963079907a649486c5197618420a0c0a3172901361748b8f00de0c4402b81411b0100d603786c503d61c040fd831100ae23241748b8f0dee2314468804d111227fc06d815109f62e643628b6b0c3e2e3c45580570b92346c5cb87471662193c6dd81e9006a0a6c27d8b97166224a46978ab90e7e135c32c86ce85372e542b688bc809b2e643628b6b1156185469785c9172a08e42b68c15009a0ec46f14035806a1fba0f5c2e9171e01bc18880570916050457241e9972e290c50c8a11147e15dc56387bc836f119c48f40d1973212fc207406f942a0ba45c786c51732028c5ca806f0dee1c0431f878d19760f9c4648b9906221724068888716d61c445cb85b1047212e414d8715059503465cc80a3172a285436281e913020344308406f85d22e3c5cc80a3172a1b1450a846f0d0a0c4445580571a362e5c59f8747106a13540378b6916c62dac0fa8037107e20ec16284d911f207ac0df81b70fd20ae4554890115a2218c41541eb973213645cb81eb173212fc2b2852e83d7283c48081ea80df2e5c5cc86c50c3e122c1f3868511562cfc3a388351bca269445f8d2319d2196448d806e83d707ac5d641f5814a17240fa491b8d9e283a3f5cb9909662bf2174cb990622069417488870fee) (ReplayFast.packedGroup 6 0x2a8a14fc29f172632dc5cc429f853e05e45218b91172a135c5c98233165e2e3c5cc812d0a2e144c282451797262e3c5cc823301b60c1c168879504121ce45c281c510e202f45218adb165e28540528d97060e08cc280848b0b92285c6d8451397222e543218adb142a1aec2e48c3715ea07de5c9820919962e140fb45059726036c1688209038a02f214fcb9919f505e62828b9880cf0c1c11985d3091630a428080a50746019c34782a3053e05e43a44505972e33ea280c30701b6075a240cca90902321227fc67b1b4d02f605e863c89af06dc5c9417f97260c1c119817e84bf146412f8b8f0226071c697890489a30c4439c44c78ef6243224fc6b91196127a08bcdd51a76216c3058e231c1e2e44244811689472dac457877b0c1e083c42483110476033432983d18f3a075a0dbc3d1036d12867738ed3083e385c7158ca31db63bc45ca8dd5172238f417d850510e9127e348870b10b112367738ed31db63bc43058e23172a383c13382fb0f8a1b6a244c60b1c46383c69d86db1a4a2afc43c853d026e1c6a08bcdd50912007c08b44899dce2e546ea8b911876398408b425f97262954042417f949e0b545e08b8702fe097c14f41bd8c9606f459081c888e73b4c1be41c79826071a234c11308d111be5c8875f15b6190c469852688d317ec165441f905a236a12bc50104ad0e0e4bb8382881b2e6429f840c882b34c47e7872111d631744788fab071e3eec20a4419945a25dc246438396aa0e0a1ecc3d9083503460dd80d08707242c514838287f3319426b43e598ca277a1eccb291089041e0a28b29020d0ae64748ab511e20ae218acfab06290f3e76988a0869f11cc7ac834e87833d5c234438f98fe244a1b2cc0112250c566008fc085e73d1c7ae42e39e8a23b216ccf451eb90b0e43d88d4853b21ec467400b8016233a146d003113d0936801889c848b1bfc23740f5897203d20fcc54503f1013e2e8804e81cf1584073421b8ea22e4a10bc011083d07ee35f81fa841f33fc5c942099bba2e4a0ffc3ed098d07f61ec893c83db1e9c5c9406b930a01aa0f4c5d105b1073e1618b9683972d045cc41c9830219a20d9c1c11255042e122810a834f07045134181883620da0a5c6c1039d041e0d98df2819317a447540bb942a23ba018c0311cde052c05d8b99006206ec26584c90b120c1408380c905c60b72083c0bb1732052c407818109662e5c25c8b351306331c2c48b9f12b622ac3188685142a16ec47c8db70cae066416d874509aa041a0cfc02d02c506061e881b70061052e2e48031049a0c145cc81bb017613242658adf093e09e416e4123972a1fec63484a0817726945cc8031037602ec0a586cf0302290c598880f0e8e22a44af819f0246338401841238d0a0c1411984d5053a060c2fa880f15da1a144548b230d8207a435a818f16b61ec4091419f8296060440780bb0e8e2bb43b98b99006206ec5218b311152257c4308d110d9e1c8c2ba8209112a2f3a0c0c03107ce2ea20a5cb8f19c200c20a0c0db11e9048e31286ec81cf17343b840bb92be2e5a027c315091100c64d280e7006203746a5403181ce2e640c08685024602ec5cb814b0ee6013c455880f02821d1c1ef885f1662067c1f283e900620af420c419f851a2f743128a1f1a6d0606073806282972e64027856508ee2e3a0a0c3130301026e04d87488177013c1c78b98809f048c0cf80e7101e2cd405d804f0282069c35c8b9912be072c25b8030828322ac3428b970e8e13540fa404f8176039c5c78d1117320502018c63d009e00c20a0c3e7008e13244c840bb81ce048c0cf81a70d722e6445588c90a9a02ec0a5895f096502ee0cf8b990246039c0d386b9101e23244b084a302a22e545c7854f148205040738b8f039602ea0a0cb9707220f9c102848b0502050423041a797322cd40d38b971486122c5b08b6707ce1e147228bdd01b2035450f878d0c8e292c49f8658834f257c0e584b7083e18f20cfc123166a1a1440788ab1a362e5c49b819f0e8e07220cfc1231a362e5c49b831309160f9c4078b35148623041e08b99171e153c0d2821682972e5c3a386b911561a146ed8b3f006e04b447c81f91409048e073848b17320f9c22b80d901aa19644fb40e789fe2e54455819f01ce293460985c90e222e5c3a382f7167e25041658d050472086a073c19f09fe2e5436288ab173207b45cb80e70246067c071859a824728542dd868511de2cfc4a081ff014a172436288ab07ce357c6e58177029613bc20985ed062207f4245812281cf067c0f68b9705ee2e3c27f8b9515b61b14455880304b61e7c3c487c70f7e1d5c073820f034e2e62107ca150b762cfc17940e7972a19fc33c82cb1a5e241c2ef84a113e627ac52f80e683db2e645c781a50fd5067e27f8b951156067c3888b970e8e28543428b3f1282043c0f68d0509aa07d20f6cb97111a200c3a386c5115628544778b3f12820d3408788350596283c36a879b03d9073e16589971819067e5cc81cf142a1a140cf8711172e2cfc0ff419f839e28543428b8f1732153c0d28d1b172e2cfc0cf81b90b7a14ca0cfcb99039e346c0cf84ff171e17245cb8b3f07ce22ac34286c50b7628545cc854f034a005c5208d1108ee13242de83cf13fe083a0ffcb8f140216f423b41cf971e2e640d3c54f0a25067e50a88ab0d8a)) (q (ReplayFast.packedGroup 6 0x206c4bd8029165e231c04284bf19921b245b5854f0396198425f811680532e645c88b97049605bc2d283f715b61fac4e08029008a091c27a892280532e44326875f12ca044428e401980b62e4400480191cde2dac32a8b8f126a24dc5cb401980b6391c004881b1722231c3028b8f03ae2e6440d8b9702de12cc3f58661152a2dac7284009972a016c00c8c5f104620840dc8b9104762c545818091005235ac04e80090e5a2bdc1f38bdd143e1412004c009173212fc5ca805b00322e444118821162a06e411d8c5f160602440148af70a9e030c08b81ca813b2e6467d8b9680132e4402d80190476317c4118821162a2c0c0488b99172a2b6c4ad801312162a842af80ab019a34ec7078e23172200645818af7162a34345ca805b0476317c411882101222ecc3aa871b0372242c56d8aa101562a9c0048d4f013a19145cc80130abe0bac0c18fb71dce107c70b882d018e17bc160860b04fe061c14e845f079e0f943a580291ad63c941c38ed31db63bc47b18fd7196e042c0a48e4b09c63cb46928bdd0efe287c6438bf3080230ec456825f082903365c788af06aa188c0ef8647146a114a055cb9919f62e5a048cb99172a122c0528cfb07ce17247238b970846024425f845d15f213a4664859d0b4202ac24584e91732030c0668243123a03f4232828881572e3c45781211cde22dc6da409186b62e6472385c9172a06e432e8be70026060c5528aa713b21fc42f688a7115e22d45c780ab1a960244697861a8293392c7738b951baa2e4469d84a102920bea090c0a509162cbc4c18a1501ce304c1658bef00020d442518307024109fe20f8e171c5637545c88ca31d3e392c65b81ff971e37043ba846a8293216c6a7860f1b8500a63628a15065500265ca80090051006600c8b9919f6290c5cb41178362122c052863d0ed20d5c08b89d1085d045e0318991092e1a52066c48b1732153c298824303621424295401980b62e4400c8117171e22bc3bd80cd164e352a08bc05b003209fc7738e0f1a76107c70b882d018e17bc1608e231c56182c5ca805b173232dc7258ca3030e0a7422f83cf07ca00640a481ff0e9606e47eb8dd517223edc2798adb12b62d2c3228cdb1da603ec3028b6b16ce3b6c5538dc31ec635ac778802910b63c9417d89791a9e3cb447581170efe22b46438c5d08fa0e3c7338fcf15c23f2c7dd825f1f5509fe2e38b99097e173c65b82391722153c664824303961b242ac804516d62f744918465014a199212fccfb1f4907fe2e48239172a2e4456d895b03ae2e3c3bd80bd0c09075e5cc801312b6029424585c907ce108c5c88cb70c0a0f9c2458b2f173206e42a780ab151e02443c286c90c5a276429981798cf616f2055cb9901b2035432c8211048602ac0134149973233ec5cb40cd8d8a2dac519407b9c1e2ad416c8f4d1e9e2ba47a089e30af605e47964029972a242c56d86430d7228dc1e487fb04e21b1c156828105b6229474e4019972a016c5c88149173208e40dc8b2f18aa23344658311091602941f385c9052a08c40c1807b003211744918d47019a09b43e9802916d61e1472880d903fe0d5c1a1842f13a21a52014cb99097e06e459788c1137e1a541a18bd51ca208447238a1516662e3c4c58bee803317240528295030608e400c83e7091606e45d98adb12b61fd44e180291b6216b454e81470006075c5c08bcd15f6036406a868110121fe41c9865682f31b6c1334149972e2e6467d40cd814a122c27480cc828f02943fa81278b962a5a066c0cd1b6102f606d8b910916029405e8cca824308cc2e985011bf61aa2066c0a5019a0f4205ec183024218a202dc05b173101c65c880a50242215c42a852680b7016c5c981ad0466082202ecb910c762e4c3af86a100ce2e1413f405b80b60172033cb9115b61d7c293405d9726036c24585e480b72e3c0bc8b9100b62e5405e8b5f16ca097c2458adb14862d343af8941038e175c05283e70986191c2e28cbd1545016e5c980db060e0b4412b8e49172205e45c980db171e02f411983070e7208245c28871142a282c4fd8a0700b630dc220405b817a281c4fd8a15172205e45c980db171e08cc183873904122e1443884d7172a1e545978505172608cc06d830705ae0b7c5c88209170a095c1688b9500ce122c05281d70746049c6c0812108c636c4078805b15b61b742ef85d500ba1a4c147814905b601c438c814688832e445ca864315b61b742ee84408a0b365456d8a430eaa1412279cadb1486359a261c75f086111fe5c88adb160911b63ad86a08863191c2fb40bd817a2e62153c8990595039e4c184f2817b2e4c05e80e7061e0bfc1f38241097e1714491891f0b3a168423282a681cf2e4c06d848b05aa039c50b891f08da11945c982d50386095c12084bf0b8a10c416b859d05be0a9e33382890f9d02f605e8179165e2e4c5ca8b9113f2290c5a689071182207c1f382a71722071c70842a7996e2e3a14fc1c30985019e5c980db05a2019a05ecb99017a32dc5c940bd817a2e6212bcb93038a038416a40bd84ae2e4c11980db05a208240e280bc84af2e540bc84d7053e2e445c78b930466036c18382d104120b5c39c8b85038a0b7c43885cf060e28544c18233165e2b6c52180a50ba631cc28382570b960a5415387cf0a0a1444333847f0a5514164858b4b1972) (ReplayFast.packedGroup 6 0x3f5c39242e391ce0b8a1e7c5e905c50cf619e88e887930cf4475420391ce23aa0dece251a7d04961888203024900a64638028820f041c0de423384662e4a13fc80304fd04ee09d8b9280ef231c03b428f88ca2c7a141c6c5051d095e2b18256842f2d2c28f400f801e085a0fdc81503f5041e0838282878f393c39783ce87872e6441743bd898e2e4a143c169050d0e8e1f187d4844b2e640a8822487272cfc6c8438f8fca15f21b7ca1512ee1b141b1cdb71b29099e50a8b8f0d0a22ec3a3835d100a20d442f8d370c4a21c41338a7e856f2e3c45788710e56365213dc2b70595078e13d827503c50d7659f89811a550d5e4e48a2514360f1a1a8c4cf0d8239ca1a7c6851356043c6c3434987ce12c44c8414b9a5e052a1a2c685115615cc5bc8549158e348c49682fa846f08dc1648bb7013e060c19fc2310775037e06f83bc86573a1417842fb8c4e26b2178c62314dd0b663ef87e310e5041e083841e827b33cc1f48495014a04f214fc563092a2e0c14f853317820b24028802b06f2181a119c2330532099416b42d182e21352160c6250b650ae65aa825e84e306945c881c1115609c4036405b973212fc66c85ff00b50ade3ac85f2855b15a40f44181830238aa14ac8bb0e8e1352147cb9301ba320a144c30b124d09a61b6826880cf0c44033427f96aa1d7c463834884e301146b64269923226ba133c6790a6909862ea836e84bf2aac6c14257869615b43e0424b8972154a11ec5d51081085626484cb170607fe5c98bc10a5107de17a88af149d013e2b5804e83e31ae44578dda83db12d421041d7942a039c5c986b910461acc41441c997262f04588417f8966165a04ec2df013905d67078dc10392182c651416f869e112c7928439078105167078d4f028a385c715840f1945056e25987ae8293035c1e141478e1a1f84470413d8ed2355c1b1413b8d8a22bc2418268824b015c3ec40c384e6098406141238ef6070416a412181b6123c2f540fd81fa04941674117809604f4379411189a2139a07ec13b193903365cb8cfb1731030e4818271157502f64a88947141902c65c98233060e0cfa04ec2e5166d01a606d883080bf37540ff8b908013017c0048b99172a02745c880690d2e0212055cd9f05b501c65c984f704120fcc1f88b8280d33b9c69d882d1c1e031c20f85ef00b639347278e171baa00245cc80891b82216c5c88b8f0eea25f40c3872f079e0f9404e805f0e961b6c13383f911d63f5c3a58b9500e225dc5c9830704822e443f8859b0b9202940c180ab0bc212a41f7806881572e4c1208adb13760f9c06d8257043e1b9a034cb8300d101c65c9830704823d8c6b580db04ae3c94168815b1d51017e02f800900b62e4c1208b9517220f9c038805b01122e62038cb8f17322b6c3af848b01b62e442e48071014a1332034c0a502fd017e79c8ee71a7620b470780c7083e17bc02d8e4d1c9e385c7118e2b0c16328c0c3872f079e2e541f280091726172402f8f25070e0b8c04e80ab1f4a09046ea8b9109a60f9c25c806915b627b432180b1171e37043ba885b0db6099c76e84fb1e5a11347a0821503a63d347a7812d13c62bd40fb40b19726090426981f1173102ae5c9878f1731027602d8009172609045cb8d031731016e02d80090d2e2e62048c54f0479016e5c88b9515b6002411c805b012202ac3bd878b0f0e1e245cc8b8f099e153c04e86c5142a28a44a089d9140a14cc33d8d67049e02c45ca890b1392273426f863b12e236dc43f8453114902c64da85c90b520fec2c9409d9732002411c809c8157024402d800904721724723833b173202744bb8b95145228542e4890b17222b6c1f384d313da12e42278cab1ace0b6c31d8971024605d452f896d0622230c45a82b7028d027600b84d3099236d202dcb99172202743bd8b8f0a9e1e2c0e5809100122e642cd805b0b922e4404e877b171e153c3c487870f160f9c4fb8017099214cc052848b13221a3c1ae8345109902765cc80090d2e0f9c5c88b95001202445cc809d118e279c320859b0b9208e44fb89ed0992132c6da8a151282310425c8865014a17245c888c713ce015c56d815d0ebe122c3fa84cd14c60e5407a8b53168e07b41788aa50cee229204ec0090b922e6402d8239172202441f3801709a627b42648029013a3d8c05280090472134c26484b9002e0f9c69d882d1c1e031c20f85ef053a385c160845f079e166c79285e91f4a388c71585c90c162e445ca8adb1e723b9c6ea848b011e1fd448e80bd0d1e392c651838705c602ac058812d041e0304500868113c632ba058cb8f1b86216c03d844d042a02c40e98f41091a3cb204ecb91001208e42e48b99002e0f9c26984c9005234ec2cd8f2500b63e9404886451f6e0f9c7eb882d1c1e031c20f85ef053a385c160845f079e17a47118e2b0b9208e43058b91172a2b6c79c8ee71baa023c05e8e4b19460e1c17182b911e20272058cf4f0c6a278c3aa80f48157000c31d88fc813b3d3c10a89e313ba321c0608b8f1b86216c03d40778b920c4442880a51a9602c403b879c81232e5c004805b8b9208e42d283e70b2500a618888cb091602943ce8db28033182c1e2400980b6002440d8b91118e00645c788af0ef619545938d4a80332e5402d800900320ad45c88029010a29545c88019172a016c00482b51732))) (q (q (ReplayFast.packedGroup 6 0x7040d880810fa609b45db8299030600a45c88adb046e2a743f28bb880533054025812500fa0e3a00ecb990b362e3c05880070506153c50a8b91014a17245ca800912822b6c45580bb0d0a2cfc691801d1866164446c84c907ea27042de8532803b00745c7827d04de09e40ed8bb7046207640e08183081e10cc3208d04803b2e3c18381ad05c209ac14c401b9722001c5c7801d01c600245cb801b19b23edc79c8d3b1baa055420f8b771c96393c7118dc3028a353c42d848907c61d3c0148ee91c160a5c416873310da0b8c3698b99055a125470781b9165e02942e4860b0c8a3e941f3808f061a0924347822b09960b4c79283f300f6381c228844d1e8211cc487889b030a34c405783e501e612147e58ae71da605ba032ce0907e60b6a014cb91000e007407180090da60a0c5cc80b116d606e4597854f142a172456d80bd07ce023c428813d0b5a0e7429983710352070404387d3005238241f986870b6d007665b8b988037001c5c78b991baa34ec6e1885b02aa107c5bb8b91014a1724711882d00362e6465b80e680372e5424a86d3039a392c07187331c9e383c08e8a7d0036024c03284cb06d5006e5ca8b8f000e2e5c0e68cd91f6e182c7258ca301c63ba43228fa51e723c941c383cf00f611344878f25172a2e3c0038b970da6073466c8fb701c6383c7258b99055a12543a78ee9050606e45978a15014a17243228fa51e720f9c186868f003a1b6c7058e071e8209242c08e63113605045c7801b1c260a8c1258131050a0bd43438414828306141e0814080372e545cc8b8f0a9e006c02583b7045214b460a424b9b320a8c143424987ce2e6415680a50b9219841218571020a156c75b41cd97320c1c0d681cc83af2e4c35d8b6b0c2a075a093cb990ac613dc25f84a907de0bf2073cb911726001c05284fd0b92038c5b5800907ce121c07387d111f60bbc093421b8e1e020a0eacb97173206ec3dc824b14d505d650a898106560c9a093c39d06e101de5cc8013102500c629b86ab0b79001e5cc8031000e23d41f380d501b219644fb40319732001c241847107ce121c2a0807715f62c240188b6716c205445c88127115e33ec2fe8063172d049e5cc81270992132c72841279732001c03b8031171e3364653815117222c345848af315f6120c238848707ce0c6c12185690ab6093c2de8cfb047217241a18a9108161a041ee842d03aa26cc654827305da0b6c32d80031b2619b2031c3af17d100c600383e71ad22e4a003cb99000e13242658e50800f001c1f389f6800f2e6400384c909963942003c063024e01dc5798b0904362d9c5b0895b006203341248e4b1a363e943228d3b105a383c06388af1732004c5878ee707ce3d8c79c893f1a2214fc2a4854b1b82106c2f783c71c9e05d44ad88af17320f9c11c804f07ba35cc0f8812d0ade001c23a8553050225fc34086ed1436188c2da87cd059505d66a78d4b1ad62f7406a80d91e4a11c41ba837b1da604b42b783af1dfa344c38d84b11c060cf40ba8ab511e22bc46438e0706ca3d0462e8315015e0f4407984851f962b9c7db8713074109261f38e1084370f9c7088b92824f2e641f3824900c6002445d8b9517222b6c03b8afb16122c3c1a3877b12b608e409383e71c21049e10d854d1a96029424583110fea172406a80d90f66049a1a3c3e71c222e4a124cd4b01aa0364260400b801605561ec836080c72e645c7854f00c6344412484c91ca1018e03b83e71732018c6a580d901aa19644fb4063971e00241f38b99161a2bcc0318d4b17ba036406a8a1f0cb21a142de824280ef01dc1f38b99002e27dc2648e5080ef12d40668937173201dc26484cb1ca101de03b8b99009e0f9c2b885a10b3a24fc29f8d73054207d20a0c31515ce02bc7e583e5090a03ca03bc3e7096a39145c884bd115e1dec2618ca70282120c4048413143e08ec03b88cd068e172426980cd011e1c5c52181b902aa2fa470489a689872e4425a83e71732002425d84c90996264225ec3e7173212f426484cb132112f61f389f7096a03345c784bd0906119447a893717320f9c2b885c90a9e0ab406a80a50da619944e08a70897b2e445cc84b5001212ec26484cb1ca112ee1f38e45102239bc67644b59cde2e4a0e6c0db0ec9008e011801b04720732258cf4f0c6a0d344d189a117a1073618985c9014a07320c5c18b074d128e57884538536192a19dc5d5169a0cea152c239062612542e482a483e708e42e481f2828f18940a3401f9456114a00ec01d003e1a9c1f98e091ae912863238e790b69125e3108dd8891b04c437186628587388c30582c289070f9c3d5446b88e22f72231c6e31add11766db847117b9112e59f8d6709c109565c9825501a6146a220cb95145222420a4c307029110e636182f0819f2e5c50a83af0d61030e55e80c305b5031606780c487db12ec1f6879681971aec06542038406339c171442f89c2137c4294423942a1a144c289af051622ec342880708461d0442f88348847285435f86490bad106650a84710cd510561458d88881f1f6c31444018dba30e41cd43fb9a6213c47d242c7971e2bd416382da84f7310413d43f9986e121c238846087e723e44ee869487d304cc09c8418802b004400a84bc87b320b41ec841e87cb3f3c2ab40af9f9e02ba1f1cedd11bd0a367eb828c87a3) (ReplayFast.packedGroup 6 0x55c2ea876703260e9203bcdc31a76375442d841b105a21f45c88acf037a0fac14d801908be006c08e800517322e3c04488c7172a153c01184bf1f6e1d7c5cb800701da1b143a78ee91e722dc42998e4b0382114c0ae8c71070e2b6456983cf00821a9421d88a503be05944b44041972e19147d28f39156a1134487828d01e609340578d3103a63d047038ed315e100b60028b99171e02245c888c70a9e008c264875f000e1b1450a853306e207041778c710596188437586870fa5008e5c888c71261006e0028077173201e40038b970082006c26584c9005a0f9c011407b9732153c0d28a408047122c3ce85c9014a008c189800f013501e61f3802d00822e3c03b8005172e001c0768477173215ac6f88b8f034a132c26481a3061a24743ce846502c6022c0f1859080ef0f9c0038b970082001407689f680df22bc3628a150c4a1c0c0ef81590295019e50a8b9905960c9c0bc4063942a304c4b1867b051626ac52c82c680bb1b1450a8681021e310c0cc89b4809322bc31284990e06265a020c02d155e2e62018c2e7059500b65cb8007000a01dc5c88adb000a1d7c5cb8007128228545cc802d0d8a0104463803118262234457877b14660c9c4b286a107762d8c5b486710e060ebc57a87a90f4623e4480876b01ea0182018cb99171e00c41ea829300e601e2018c3e7000e2e645c781ad006201e425c8ccc805b2e440028b97000e2e640448b8f005a16a41ea83d706760a4c3fe835b00e601240e281c317060cd43824049928207dc0248b910ffa24046098b9900ba097c234806f192a002406b895300ce0b52016c3e7000e2e5c0028b99011200b45c88b8f0ebe018c0d786a100f612e44fb407b973217847db8f251baa34ec0448dc110b6107c0aa8b91171e1dd40de800b1c9a393c22f800508de353c0038c1315b62e5c4a086451f4a3ce4102805d026a18d438d830310da0ce40378009094a1d3c1f18e03156a1134487828d01e609340578d3103a63d0476980c480c7001c5cb8005173202240168df10bc22e445c78c131282285452781f705ca0b7c02480630972291c4b180610a5e163474283270cf6108c4d585c11b4e00241a18d230ab637da031c2df17222b6c5cb8b99040a017409a807b167e018a03dc009123e036c23282d5192e0c3c6494077972603b42cd83e7000e2e4c07686c512822e4456d8041118e181403d8b8f0ebe2e6403b81c10c5a0574314825b08662d8c5b48009114e254c4a1895713ee12e407a80bf072901de5cc800717261b144a08b9115b601044638605171e153c03b84b90c3901de0038b9301da1b144a08b9115b60104463860500f62e645c7854f040a01dc0048533073a17f203dcb8f17321784254803107de270203ccb91000e2b6c102807700122dc41ce85fc80ef1b145c88941142a1a1445582f7072236dc4b282db130a3282018cb99171e153c50a8cd90b8a12fc00480610d0a00c2039c4b9148629d2037cb3f1176018e3a38805029d01765c88adb040a1d7c57a8c19170225743f6874300e61ddc004883f12a62bfa024cb9115b618940b9805d14fe037427f402d97222e3c609875f128228545cc8b4d14862cbc0dc81c70a86099c17785d713122304004834316ca2d7c0da829f086100a65cc854b0956199a00dc941111a169c10c400587ce2e6400285c9046a07d400d82a1014a0c4c2cf858d0b2613241368b99009e007648e87d319520af4206401b9732006c00381b9172e2cbc5218a1503ea0a8405283130b3e172411a8b9907ce023c0f9804f000627bc02485e3025a0074264806f123a075c65481bb081900765cb8093127e38242a4873080372e542b682a4800b0f9c00d801d000e2e5c014800517321b4c01682ad092a166c5c880a50b9217842c685930bfa37c44f68bff0d1e12e426585a106b604b403182a30566012c03b800309721b1450a8b9117322b6c03c83111196172c08b835f01e901e65c88c1315b61dec45786c5142a083c0608b6316d2278c34083af136a1db454e4077982a156c33280e90209018e3bd88af0d8a28540528b97176e0a6409d818306022d8c5b48b37075e2a741a58adb182a04943ee87370f461ea4067400597222e64369802d0ef622bc00386c5092a285405285c9060e036c14c806307de2e0c16e82631866132c32c8e650292014432888cb12fe00140608e0480c702942e4830705322e645d485931b6209b40cf402d814a17245c98307053200b41f78b83149e07fc13184cb186500b65c985c91752164c26582631a5100a65cc859b142a2e4405285c9172a00244a08c130d0a2cfc45d8747005a1dec17b8d0502ea135414580b3005100b605285c917260c1c14c823304de035c0698659186500a611880c0803b006c0038b91014a17245cb8a43165e04b400e802d07ce001c5b583550ef622bc36281b9165e290c50a85fd005221242098b03119a018a016cb9100362e5c00385c9014a00745218b2f025a06e450a8b9307ce00a605285c9060e0a6415485cb092a2e645ff8db1000600b40148e0900ca257457a807880530e8c3fc401d965e2e445ca80091826038c34288bb0e8e01dc18384d50531006e1f38b8f172e006c00e8127173217242c685930972132c2fe835b0da62e6415684950162153c5c880a50b9204143ce84650cca0ed42ad841706e2)) (q (ReplayFast.packedGroup 6 0x145c88041077a2da450a8b63075e2e6400d8b95122e383c69d841f1baa05543948e4b1c9e03b42f08fb7111a017479284950e9e3ba45ce852f0a6612e426484cb0a9e15bc6e0872d0962216c2a9803b193e17545f4802d0cdd01563128c7103bd01060028b97000e03b45cc85e100362e540198495015a0034446805d142a036c5b8872d00aa071402084b90cb2058c11f80a10d0e0b3c08789b506120c9c5c682db0f6e2712020cb95092a2e645cb80610f9e11142a9804117060bbc60589630d0e043a02acb9716e21cb45cc85e100ba1dec50a8b9d0a5e0b1c25c84c9025a00c42d58c0b0b261a1c2ea810f04e626d2011c3e7004500ee7018ed31a2500c65cc8b83172a14bc29984cb0cb22f0402887ef06f23052011c00d1732006c5c98b95004637c401881af149e00ec64b80550992132c5e0828e80ab2ea45c9403b835e00ec2f8403180463c945cc801b172a00c42b4855b1be22e4c02a84c9099614b45e08a4f051e321202acba9172500c65c98b9900aa070c0e2801b172a00cc24a80ad0bc23edc0068b910eea34ec20f8dd502aa02246e0885b037a002c7268e4f08be04743a78ee9172e19147d28f390062132432c8c0b1a520bd413b88711c1e384c2298339070e2ad403c403197262e6402a81c300362e5424a8df1186616342e087cf0a7e01045c18bc1181609d416b82ff006101566f88a4f0a5e00ee5cc8b9305be13242658bc105aa0c3c299853f006332a448e402397262e44006801b172a12545cc8007142a00145cb8a43165e06e40898023035e1df4527860317de0b9416f80310696156c2b4856708860d6c5f8842b0b72027403b83aa806306bc5cc8b950be214cc26484cb0b0a14fc5e081090886048c21380a10232196460a8379182d008e5cb8b2f001a290c09680051722044c5a68b9901121d7c00d8b95000e008c1a5856315aa159c555835b006214b45cc8a4315aa2aac2b1834b03722cbc0038a1507ba00ec00086e1068626240ca82cb0f26307201dcb931732070c0e28495000e2f04164803b01420c4410f842505ae10f464b4023800e2e5c0028b91165e06e45218b4d173202245c9801b172a125450a80ad0066008c26484cb097e16145e081ff038a2e0c0b1823f0142342434382cf0852087c1ad8be913560c2403289db13c2159c5308a5d15b2185a011c007172e00140068b91165e06e4521812d02262e640448b930ebe006c5ca8495142a1f3c297844507ba14fc0e281c30ade008c02a804117062f0401d8c0b0622234c3e1840b08f20b5c39c8b7f0ce6027464280f103d501565cc853f17261d7c5ca84950ace0d6c1d987ad075a01541b98311036a11e45e088b080ef046408682d48063044c5c98a15149e07dc43882db04421a042fd8e85006101065ca83530e9a1b8201dcb99038628545c18bc11816028410f8687135623dc7428c4318e21492011cb95092a24941ac874d1c7d003600d8b95001a0f545cc8005172e001c5c7808901da16a461984c909960b4a006cb8f00362e543fb83e70082001c002801b00ee12e45ca8b990ac60d2c0118b8f01122e445cb8a1500761e243c3884d064e073403e84111c96383c00d8ee9172a1d3c69d8dc3083620b443e872f11c617bc727800717322e3c0448b9100761e1c3c48041172e2134792800500ee14b426584c90972158c7db834b1baa216c07684950c8a3e9479c83390102003417780a113b2026403c8ab5070e114c10e82f9109502065cc8b8f1aae196203ecb95092a3d347098e0900960edc19187ec80f33ce4226890f051a03cc12680af1a62074c7a081291c0e087476984a2807700145cb800717322e3c04480ed1be2010400d80770a5a132c2648b950ad2156c1a58b91118e1d7c2a7849500aa1f5c702803b171e355c48e812919520b3c17681e080772e3c01d822f03b901de5cc8b8f011200145cb800701da153c30e8661036216ba020c0231b8634ec5cc8b8f01120014792882d083621f45cb800701da153c00d8b95092a1d3c77486451f4a3ce40568041099212fc7db8b710a660dc4725827107de383c2f7872f1c9e238c0198e13067201dc7078dc31baa216c20d8b8f08a617242c881e917fe16841154077870e2ad4226890f051a03cc12680af1a62074c7a08e071da62bc2020cb990a9e14ec0d881a9094e27da019cb950096100a016cf391dd22e543a78d3b105a21f439788e3079e0fbc24a80ad172e19147d28ab5089a243c14680f3049a02bc69881d31e820254703821d08a63b4c578402397322e3c04480051722231c3af8f25000e1b142a78a15025e04cc01184cb005a00145cc8b8f01122e44463801b172a153c01184bf1f6e370c69d8dd510b6106c416887d159e06f4001875f1e4a0fac5cb800701da1b143a78ee9142a3ce41ae8e0f0536006422f811d00ee0d2c296815d1ce200cc5cc80890356036c44086590106058a019ce4b08a60e1c1e78033171e355c5ca40338cb201046cc816919ea1a1c3e9402d805a2e645c78089000a2e444638b9705ee1e1c707815d069601da016c079005a129c1a5852d05d600cc73882cb03ba19ec3f986eb02ae1d8203ccb99000a006c5ca8b8f0a9e022401184bf09722e44463875f172e001c07686c5092a2854016834b02ba39c43c489d900ce0bbc33d85ab0cb21bac2c9805102ca) (ReplayFast.packedGroup 6 0x15442a28b49172e188c3a382f7099e209401682bb0595030e01480230136001c5c98e47004600a404d800717262e3c34288bb018618941f382e88187001401480230136001c5c78b911726123c5cc80cf0d9603a45cb84b30a7204045a58af316122c344ea8b61018634d427683430d2a137c30487550e822ac4105877682032e64078c3ed002e36d2074c0290046026c5c880071726033c5c7877b0d0a22ec00282f7167e039c1cc87dd00f212741588ac71132348c26782fb068a182456c839a81cf2cfc00282db09be32ac47c83f51855033e5c7877b117600145cc85510a8a2d241cc8dbf172e188c16d82f7167e133c655407d87f6243c03e409b82a202f2014cca700472e3c5cc80291726311c5b18b6901361a1450a8151069a2e444178b8f0ef600144bb8023142a1a1445d874706ba2cfc32b8d05106a0a2c16c8344819704dc09a800505023ab205fc1330581026e0148b9316d6166a030cb8f000a034c5f387dd12120a9a029c3db05a500a65c788bb000a2e6412080bf013600a45c8815b03760a243dc8061173200a45c88a6b099206ec2b68533171e0ccc45d805280c31a1459f8a1512ee15bc1b1405397322e445e081c9112a2d2469183a300a500a604d8241171e22ec01480610b3500a600380290d0a089450a82891b6d01865cc8b6b01ce2d7c5878b0d15e6026c05f8b99019e03a405f809b15e62c345878b5f019e2dac5cc83a300c2032a074c007044a1e92073cb91066629ac26481c881a705ac00240cf971e140c0028b4b0e8e22ec5cc85511496148c5528aa70c4618944ae86d110d6066c0c784e503f6124a065c5310a52035c32c409b84822e645cb815b096615140208007038a026c2e485a2817f12e45848a6b03a2001a05ecb93173204846048006811f2e5c7d28ac5011d02ce4278b9281630c5c3dd40ad801a22b4045c44d0115027602287ea81370d0403a83e081332e642598045084102460488b988117243c0e9808a812f2e642658660803f2da400f408f921e022e698807d851a02bc12680f280d7382c3a78e06808301045cc406589723382030c1c5038604fc5c1405180a2196202ac8bb072d00363bf847b05e5001e7378b91000e01540148b9704820032014cb9900c22e3c45d800512ee28543428b3f1956195c3a3844f1972138457a87550eee21a4014834b0cbe2b64569836d15920e640d9856e805328540028977167e113c0308b8f19562bd434284e10e8e32e43aa8777104e2c6c32b835d117600a45cc8685000a154452c86cb089500a61cc802914fe26e40354055972239bc003805500c309045cc800512ee285434281ad1002022403080650d8a36da003cb911cde00145ca807d171e285456d890b14521a1445d846300522e44737800508822e5403e8b8f142a2b6c4858a290d0a22ec23180810116001c5cb4029860e09045cc800512ee28543bd81c10052048c6838a4f04aa2e5c06b8a6f04f22cfc6ca8aab0cb21e6c227875519ca2d6c2ca408b971e2b6c0028977142a2cfc6ca8aab089e1d540318b18810300144bb8a150d0a2e6410b8b9706ba2cfc65586571b2a1d1c555844f15ea26f43aa8777104e01ac4b182cb14fe10fa03ecadb000a09045cc8977142a1a140d6808900ca1b146db806197321a1400281ad19c21fac52a84b900c101e63aa8aab0fba207203bc005172a28a44858e57022a057a010c8e3114200841e68291023d01ce26e865880cb0bd44558a4e80c3112c5cb4055860e28545c788bb17321a14098812f026618942468db7019602ec06e8d0704a604ac5c281c5013e1b7c164873b1d0d0106259842080630014140803080671d1c59f8b9911f213640fc893e80631a2426f82fa805b1a1406e86c11b360e4a014cb990a8a06bc34f8123005212dc5e0402983da2e62011ca150871006e50a8b930d8a0bc41ae8dca801b2e642a284b3001a1a7c6818a150b92006c5cc84b30b4a15c41f7854507da2e0c30e401b97261b144578b6b019a202420983550bda290c58188cd03061f3c1d78ad4801b0fb45c78b99096616942b883ef04210016002800799f62e62002c2391732006c5ca800d000a3454051835306660722002c01b172a008c1ea8b990b5200145cb8007172200a40768c330992132c169402986760f543af8b95092a2e645c983d7052601cc016834b0ab615a45d6835b00521324265852d0cb22f045278051012e0b9428a8101166e16e4419402997322e4c149875f067600b41a58bad06b62e542b4855b07aa01cc1eb849507a60f745c18a4f0c3a0b9416f809d044e00a40818514805b2e641eb802d099200c2016c3d7172a0f4c018402387ce00345c880050046231c3af877b005a0d2c0038b97111a017436288af00aa0e6c16d801b172a25740768033097227da019cb9915aa0984096402d87ce006c5cc8b95006600340028b910ebe001c01186c5115e231c3bd80551c2612540568b97111a01740768f251a7637540058155083e1d3c77486451f4a3ce42f08fb70082392c1de87290866393c40c845f023a00b44fb84b90992132c19c80611c063b4c6894061956a1134487828d01e609340578d3103a63d047038061173206c41b8877b142a04a43e98a01140e0b3c3438309021e0b6c479827a80c3370442d85f91da62bc2016cb97001a008c45780070d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5cc80151a22132404b8db480172cfc34288ab00222e540028b8f0e8e00cc0058b5508aa200c1c88055006e20d41ab834d093221744218a1d0f06258c56b400b9bae002c4558685171e08e43a38b3f001e203c26a81f4801f00545cc8d4b001e134c06a865880170c4c69d8dc110b622ac0118685171e08e45cc80330e8e0f6400580051da62cfc01a8f2500223b9c416821303e200dc36c88dd004200e44ae82db005a392c0dd8e8b04ca006c25c8a4512c61b3c4cb8b58807300140088b95146e1a1400a80cb07ce0912016c0111dce34ec4168b3f0d0a1d1c4558015006600dc36c8e4f1a2608e468d8fa51f6e3d8c5ca857905b606340168af1070e080c478808f190e003470385c9189a2aca016c74700222e540028b4b101e2dbc0f38aec804735ac00ac015005a1b140118007172500b600a8b9900722e5c0168711000e038c4db40399732005401c8b93000e034400a80391726001c002868512ee285432b89cf00222e540168adb08822e644858b5d05ea0b846db8b8f12ba137c040807e8073001400a868512ee285432b89cf167e0d740088b95005a2b6c2208b99121622ac1b78d0505ee36dc3a283910eaa2aac0f784d506a203d46728239014e332451d833e805b2e4401c8b91173200b45c980d1173200b4044802d000a00543428977142a195c4e78b8f117636dc4ae84df17222e645c981bb04822cfc5ae830504ca09e400d84b90f4230ca01cc711172d006e0028011172a242c5cc82b91496290400d402d802a001450a8977172210440168005002a2cfc455868506de0e443a28a1512ee0d3c26a81f5172100b65c7802708ed008e36280dd16222e6200ac1b70029006e633898f1985005600a80e30b3500565c88d1b17262e5c002817d0b3500465cc80111726005401f8038802b004405e80111726008c06e8b991622001c5c780151a0e0e8c0e281c300362e0c49980010a063a12011c011172639bc3428b8f11762e640088b93000a28544bb8db7004600440348b928047001c0ad8b97167e113c0ea401b842a2e4a00acb99172215b40088b9303760c2c588825501ae19645364011803600545cc8011172e12cc25d802280532e646578bdd008a1082012cb990992132c04d40119732006c014802305ee00b459f80050d0a22ac00889cf004a153c04b809b091e13241f887cf00ea30aa012c0050052006c455802305ee00b400889cf167e1a145c78025195e120a016cd6d07ea123c0164011800a00a45cc801b02a2001c00a83fd004622ac3cf823b007a025c04d8011099216ba01ec8ab004600a400d8151000e005459f82f70d0a00145c7872d0ef60d54012848f082632ac07388cd15ea00c61a280788053006c653402382a22e4200dc01b0fee2e4400a8023000e22ac5cc8029172e12cc059823b0ede153c04b8531036216ba014cb91002a008c00380b3101a22ac36285bb00361a1401e80bb000a25dc50a8b990a9e0d7459f84111b9627641b784351a5a13bc2098309076211241888bbf01f9008e014801b971e00545cc802301462e44003801b105d008e0498b99000a12cc5cb817d0b3500565cc8023002a2e4c01f8038802b008c04b8043002a35b41f8809a802b00c401180431732025c455867f0a9e005400280310046010c6b589cf1732025c455867f0a9e2cfc04d848f09920fc44978075048500565cb83f70132026c19b8015071a10d203ac343086a0e341964043915600c433f82f91732008c2a78005188e273c50a8977007a010c018800500461fdc5c88c47115625dc15d867f007a273c5b58b990a9e0f0c17b85e7068623dc1c082cb1b7a101c17588d90cb1010e0218d3d13622e5c2d5834309660e0404684348063030c01880230fee001c5c98b9900ea2e5c04c8d6d07ee22ac04b86850a9e026c19b8015071a10d2061c03100461fdc0038b93173201d45cb87eb0362025c5b584a717322e5c25982c480eb00c401187f7000e2e4c4558b91012e1a1417b804300ea026c00083f10d82030a03ac031004601d40218b990a9e01f425c8531008a2c244fb40c397ba287c6db409b97320ffc0bd80451aad01f63fb8b9119b22e6404b854f000a359c12b831b0a66132402283fe80eb00c4021848701cd010e59f800500461fdc0038b9311562e4466c86851732153c6238a1512ee16ec69e8b6316d20dbc2088db71636191c15589cd0eaa10d43f383b9103a21a41348ad30896296418e4031804600a65cc809707b6119c02984c9029a090a012c00507ea133c31182e880472e3c5cc8005004600a4342809b1722001c5c980c3026a04bc17c89cf091e03a40188b970966010402180dd1ada116c68c8d9b08b20fc4077842f0b560d0c03a808d02f600941c24043973200c45cb83f7171e00a4011809b1722001c5c980c3091e03a400289cf0d0a22ec03e8af3080a04041a181710652160c5868caf008501f60788b9880632e3c014802301362e440038b930186123c07486cb1f6e34ec4168dc1083621f46ea885b0eea06f414e8e4b1c9e117c002812f026a04dc13f818d10da388c38d89cf0d0a1d2c7928f63117619143a38b3f04723b4c22c804d01ba03240188d4f0e4e03140068c87020211f403e4101800a273c3428b0d161e0f7c17d81970d1100c609b812f026a00c41fa83f881d31dec45d80051732) (ReplayFast.packedGroup 6 0x1d541ad86db034e096442d87dd1b8500d66a78035008612e42694043807208e401b8b99012e153c0028977142a007c11c8d6d019a17545a285b113da13246ca879d0612359c12b8ad306e2025404f80590936087c343840b1392229421a4035800a25dc7d2874b1e4a392c69d882d000e383c06385ef1c9e1cbc08e8ee90e9e3edc5c980cd171e370445787750ef6216c2fc803b030e0f2401a83210db635946b18b55056a0ef44468719140e25740178061059612e444c80f719562bd201fc239001d00f65678b93000e0334002874b1c9634ec4168e0f018e17bc727872f023a3ba43a7864503e2232c3868a2d0c6e370c384885b0d36114c36d8187070e01ac1e48e63015900e60028977142a033409a8137015500de066895d173200140698be70612359c12b835b06362f0c264849b012a0dc201ac0050e963c9477480cd0c8a01ac006808b1cc622b2019cb93119600143a58f251ada392c69d882d000e383c06385ef1c9e1cbc08e8ee90e9e03345c78dc1115e1dd43bd87ff041e216c2298a070076061c01786b70792310436d802c8063001c00580091732119c2d48c6f01b2035432c8596805b00147d28f250e963ba4066864500d600340458e631159008e2ea89ec803b2e642598eaa802f002c00380090046005c04b8028802f001400380cd00162e4404280111f4a00245c98d6d0046007400b82391f6e003c5c88acf095a04c4002874b1e4a34ec41680071c1e031c725841f0e5e17bc727860b1c4629f4651886d1baa2e4c066864512823b4c02680c9005a370c42d86db018a003404588ad06fa16446a785ab015213f424b8cf706dd00b6066894117221dec236806e803b005c00280cd15b6242c04b8029003a2aac6b38755097233942d8401d847200740074029973201146b0401d800a28544bb801c8047001c0058b9100122e4c066872d002e2e3c11c802307ea00a400780cd148e29145c7877b0e5a001450a8c1300ba0b2c031867b14ae26d44e582c6805308e4010800e804700145c7877b115e0334396823915b6003c50a8977003a04d43958d6714ae018a010c005019a2b6c6b384df1216285460980ab0cae2aa473488f9105619ec3ad893b1319007606680051d26365200bc239173229cc26484cb00a5002e5cc8b93019a001400d80171486002c0d1807b0796060c0858d110992162400e80ed1b69002e0668b930036005c5218b2f0372256c0028b4b17322e3c45780a30026002c3888d6b025a008415a825f132e1264055847107ce2f72010c3e7019a2e645c9801b002e2e3c4ad80a300262cbc00580051ad608e40dc8b4b17ba287c024844f16de060c68b401d8b0a01ca00dcb99172a02d424780a302ce0efc5f68b8f0992132c0d18e330f3a0b242718c6f012a24841bb401787ce2e4c00a8239001e05445ca8005056a242c0668383002e05445ca8005019a250450a8239056a2e645c7888d05960bac087868710ce19642694017929201ec03b87ec802b08e45cc804709a60f9c0fa8591009e37c4264826d05420072008cb990b4a05fa005c0cd000a03946684007800e037400a8d4a800f002c5c98b99000e00540058b931732037c2338005048216a474783db01c2118432c841d0b31001e60480068017008c5cc8015003612fc34280050042006c0058b910046001c4558b99002a12fc664806d0b8e1a14008854507ee13e4286801700362e6400883f70a1a002c5c88023000e22ac25f8cc900da171c3428b3f04722edc14a880f095d005e00b880f03722cd4276834308122f742c58583176e0b440e740179732005400b4021971e153c04880970486072c111850b03622f7450f85bd06d231ac12889671351005e00b83488023006c0058b910046001c4558b99097e332403685c70d0a2e5c59f823900220244121825d0a1a0a545db40119732006c25f802300162e444558015199200143428b9704720da459f88e5025a126400889cf195e0f9c5ee4011967e2e440088b95000a0b1c06082db15ea2b2446680308037008c3428b99002a006c010802909660fdc04e822317ba287c2de81b90b4a05fa014c00b0046001c5c88015115600140088b9512162e5c0148b4b0ede2d845b38a4317ce128432388c30f1a15342388cc90b0e2f72014c0150472003a010c01b00222e540058b910046001c3428b99002a22ac002890b00422d2c5da89d516c206e459a8b671612230c5f38bb309421d545cb84b3013a00a422e84de8043005411c800e8037006c67d8b9880370014011801100162e445c78007172a2b6c00a8b970472003c5218bb513aa2d843b982bf01f6230c250400f9732134c00b84c91b69002e5cc800b037e2e3c4cd84bf1156001468d893f172e154459f88e50e8e12645ac87bd0aa620945458d050be625bc165400b80161c445cb400b973200540058d11012e13246da400b800a00445ca800b010a388c0118ed31e4a00547738d3b105a2e3c6e0872d063e00cc11c86d9045a003c09a849f0e36353c0c08447078a344c73780111dce34ec4168005172a021436c8ed30586237401080151a363e9471186451f6e1d2c7b18e4b055e192c0648af111e2243c00d8011172a001452189d50f922eca00dc28d01e609340578d31190e003470385c902ee2dd2007c72d00222e5456d8005019e0b6c459893e8017)) (q (ReplayFast.packedGroup 6 0xcc4ff80db18de2e446d48003001a00ac1bf8d5d0031003600b8b8f00222e640008007001235a40198b9101b60334002800d1276253c4a68e7d08fe1b741888122801b2e44001800d0ef61d4a006c0cd00222e640008007001235a4019895d13fe281c5c880db1b52000c1208005001a123c6b48b9101b636a4597860d195636544428cb700520b1a006c01d004e04e4006856f00ca0b1a00fcb99196e000200cc0cd12ba2e640008241000a180c29982571b2a009c57780d2802f2e6465b8000801b1b3c5ce84b904ad000e0088b990002001c0e181c50376138c0048d6900662e6400081c3038a138c00381bb001235a44ff80110832123c5c881ad171e070406680050006000406d8b91171e09040668871060e1ce2001c95d00062d2c5218b2f19563654163830904ae154422286cb0cb22104010801e80072e6400080070482070c0e284e3006a03345cc8001035a2e3c00881c3038a138c00381bb001235a4503835513fe282420c848f01b62e440e08241000a30dc00b800312ba00345978cab14862d2c5c88b8f1b2a0b1c65c83090802095c40b8841003e1962006c01d004a3e940038e0f171e2e443ba8d3b083e37046ea885b053620b406385ef00320a7422f811d1dd200243a780050e963c9406686451732234c4658e231c9a01c4305805f031a349401d8fb700d6398c064800d115a022a012c0270272100401282c715b22b4c39c88b9102e046c1b6821f0cb100965c88b8f061210043ee8025178900d60dd80091ad227fc0088419091e036c5c881ad171e0704066800512ba009c018894f129a1b72019c12f007100c60d681bb1722070409c82c70aa21b2c5c787dd0eaa0c240e2824100520c4439c889916f2348c01680f70b621f3c40b85d504ae03e452c850e805b07142968659031608fc025849b059e02e41c2402997221f7418480250735009e6ca80ab0b5603dc481823d0b2500961cf84db102e015c32c83a7047e126a001c1110005007e1ad823f1791005e5c8893b129e253436e81471cf900460db8000801703344ae8005154207945714003826202fa000c3e717322e4c000800700b62e3c4cd8003097e0334002800b171e266c457895b000a2e6425f80cd11ca15943888445002213ac5cc401183722cbc24c856f1b2a11c450a8bdc80172e44004872d11ae1a8c275823906d203dc5ad82b7007211aa001cb990d2e000600380cd0022002c0048b9117322e4c00b872d091e153c18680970052009400380cd17221cb459781b91732153c004800516d6285466d800103821dec1008533004e102c01a4001800e00245c8848f17320334001872d006603b4058800516d6336c4118821142a007c0dc8029012e0c344ad802d0d0e00d4121855b0062000474b86210c6628e405b8c6f08ca33141c4857f014a1992018c437042100b65c880cd000a36dc32b88a7116a21dc1b68ad31b0900965ee8457004a0ffc50f846504020c6c12185310ab615a401b8007198a08e40668b2f0372000c5c9802d05ea22bc013832f08160a1432d857f1bc21992016cb9312b6001c2a68db706221a1c142857f0b3a19945d280ff05da05b200bc3e7000e03340088a4300160024002802d03722cbc655801700622f7403e8a1f17e500de463815c806b123c5cc80b10052025c18684c90b021e74082846517320e2402c8cc50ab60dc2019c007001200a45cc80970a9e119c16984c9066a0cc40fe82430a620e341c582391d6500c60088007019a2cbc0dc8a43001600245c88b99172600145c7877b091e2f7422b8a1f01b203546ca82b70cb2095c22240178022001c066802d165e290c5c980051696002c0048b9116d600e4460895d01a620844118be70eaa242c00b8005019a25745f3890913b22e3c4578060805b001c005846700122e64637808701b21fe2008c3e7002100a604b8028804700144bb8a15019a00e406980231b29005e066895d091e2e6401b8a9f074a091c028831a80230014018874b1e4a001c0058009172635b47258d3b105a383c063841f0bde393c3978017023a3ba43a78dd517223edc0088fa5007e00b42568acf007a353c43a8107030e0e1c1e4803317322e4400380cd0e5a025c2a78239001235b40028b55056a1d7c463893109921e740b08b9917220334396854f000a25dc50a801f06962b4c0d3837118e2027c02c821f010627344e488a4806734ec43a8fa5000e00143a58ee91c9603343228e0f0db601ac006808b1cc622b2016c011000e002c0048239006234ec20f80171baa2e445c98035006200144bb8a150022001c11c80170016002469d841f1baa2e447db8b9917260334019854f005a12e45228a47140a03dc18d824319563654227819d0d5e019a016cb991f6e002c5c88dd51a76107c0038009002e00c400880330a9e00144bb8a15047203340168b5507d202ac1848aab1ace095c5f3831b0a660d6c26489c11786025424d402d97323edc0058b911baa34ec20f80070012005c01880110066025c2a78b93119600144bb8a15003e182c3a58f251ada123c725882d1c1e031c2f78e4f0e5e0474774874f019a388c0548a7d12fe328c0c38387079200b402185d5168a16c44f684c91b2a1e746b3825715a6069c1b8841300b22d8c10d4043800e03344ae8dd51722383c0028b991a76034c5f38abf1ace) (ReplayFast.packedGroup 4 0x33439681b71732036c6d48241000a0adc0c48b2f004d002e65b8b9880132e640d086bc800f26940db80331732036c6d48003019a00140178241000e2e540048a29037606844ce830b124e2e3c1d488470092103444a8b6b001a12e40078005133a180468d8003019a00bc2ae8491063213142ea80cd12ba2e3c002890b145225dc3588a9b001615bc39e818311fe345c10386990295003e6f8801e801b2e640dd840d04820c2c1d4858f0a5e16742b5801e80070f9c0018b9900020904066800d133a06841858b8f07521034007888d004a16fc00f400f800600345cc840d00020344020801101b636a4120899d0342006c5c7830b0e72003c1d482df05ca001448580cd002a154462486cf098a290425c856b0026007400b8153099e188c0878191133e0d9a00ac0030082000400880db1b520034120899d0342006c5c7800f019a001400a897b165e113c5ad4015800600340008241133a006c002802b1a5e0ad400a402b9cde0002012c4910b860c9200fc2df01b6120200ec5ab14b6164c2ea8142802f36a465c8bd102860d0c2ea8def01d5004e4bd8b2f197203ea007cb99171e028c00980cd0482003c4a08e6e801f0124144800e80272e3c0668b990026256c024400d800603345c8800d003e1cb43a9400d8022000400380091ad2))) (q (q (ReplayFast.packedGroup 3 0x31246048b91091e00144bb80db1b5209043ee87550eee00340668b8f173215445c8800512ee00cc6d484b914ae290c298881700c61004018400d803200846b381c50052271c56c820d0cb20db4050821e8017009c5978d948013001c4d2800512ee06dc0198b9901b636a406680091722002c5c7872d0ef625740068ac71592003c52c84b914ae1a5440b8d950c120e6a007c0070012002c5c789a5019a00144bb8b91036e00cc396895d001a2e642a888af0ef6123c06d8da9001e071416686cb0046008418487dd1ace00a45bc89c71196348c016400f819a1cb40198b990c06006401185510e5500365c7877b134a) (ReplayFast.packedGroup 2 0x26945cc800901122e3c6048b9101b636a400180cd000a00bc003877914fe1e6c3cc8e850c31001e0048b9918122e440448b8f019a036c120800710e20c1c39c4007934a2e640048c09172200144bb81b70066036c6d48241019a257400589a5036e00cc066895d1732001c0048089171e15443658ac9158e)) (q (ReplayFast.packedGroup 1 0x2245c78003060e1ce2001c007000626945cc800918122e44044800512ee06dc01980db1b5209040668dbf178a25740054007801209045c282088007) (ReplayFast.packedGroup 0 0x269400083e71cde09045cc80db0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480002010000000000020000000040800000880240000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480002010000000000020000000040800000880240000a0000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480002010000000000020000000040800000880240000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 74, 77, 87, 91, 115, 122, 157, 204, 213, 231, 234] 0x480002010000000000020000000040800000880240000a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
