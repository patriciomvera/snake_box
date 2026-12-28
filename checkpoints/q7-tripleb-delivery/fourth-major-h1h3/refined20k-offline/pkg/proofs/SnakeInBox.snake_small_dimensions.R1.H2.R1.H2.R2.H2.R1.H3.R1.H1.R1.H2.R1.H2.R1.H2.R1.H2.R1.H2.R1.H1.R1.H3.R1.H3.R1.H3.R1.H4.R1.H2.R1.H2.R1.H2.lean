import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x17a2b4558a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2cc52835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x109159) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c728c9)) (.fork (leaf 0x110197) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x130830))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021e43b839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x85)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c631461883)) (.fork (leaf 0xd619c31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1b435863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21c434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10315d) (leaf 0x1be36c678cb)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1662ac51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1942a845)) (.fork (leaf 0x10f1b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18e31461883)) (.fork (leaf 0xe619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a29451825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639471863)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2344580d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1a233c668cb)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba15426845)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x87)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d452835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x10e1c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394718c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346584d)) (.fork (leaf 0xf61b435863) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a804)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10e1ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d459835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a26c4681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746689d)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb155b2b4)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43683d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181fb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4d897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x10f195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133836))) (.fork (.fork (leaf 0xba15429815) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b23544c859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10e1d1)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1ba36c668cb)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda19426845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10c177) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4561234)) (leaf 0x37c3f8600bf1742d84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc588af) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b454831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x17a2744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x87a117c48d06ea0d1a05ccb03092a0ff421140ad88a2114c062409b815a026c05c8b12845702d405b80be812719f40498678845305e41a040a79216029c480422784960312112c08301ad08667978a151e61085e10e8b310441085624b8b04835b2bfc15d81730359084e431893e83cf3dd47bb81e715262c02108c743173e1d02107c923123e03220fbc95b03ed07c64c081f0841b355c6b6420b9b42093c6d142098df606c2103c8431496282a0f8c7ed03e108167af80e31ec107ee4ad81fa814f025405342039e5e3cc45118a25019108064218aad120107fe7458ea083fb3bd406a8ef683f33e040fc41fb8c5a217c4a240e781ce3e2a0fcc0e71f1107de2a7862d128507ce5078a0d162507c65638ae483df19fc5cf868083cb2ab40f241ed8c5217620f5c7490e9a2c4a0f4cf2f08aa3cc20f3cf750a2e3dda0f2c8431201039e7c280e71f0d077e37189fe839f153c4ad885f039d07760d38a7083a71dd43b980c283a3217c0e341cf8c5a25fc4a041c98e762f0439e40a7814e03220e3c975128d051e0a386d1160506f657f82bb050906e61428afe836f0fec200811d160d06d61f98482830b0c640c241b395fa2ac43d341b18dbe1cea0d7c1cb050906b61428b6c835722a45e888ac835329d458341a7934e26a4061419b955a2c1a0c9c96b12ee2c4a0c4c911122a03220c2c317017d041e08281070189060657e824516aa09020bcc36906de03120bbcfa51f69045e08b8e0482e3045c701416f822e38020b6c1171bfd05ae08b8dfc81df03bc68d416981de34620b3c0ef1a2d05960778d1482c703bc68940fb81f634320b0c0fb1a15057e07d8d0882bb03ec683415b81f6341207ec0fd19dd054e07e8cec82a303f4675414d81fa33a20a5c0fd19cd05260058cde827f043c6434139821e3212099c10f190504be0878c80825b01e463240ff81fe3152095c0ff18a504060808c468223040462240f5986e044407a8c2882530444612412785e6209c5814121927e2f644a1411f92be25d44a1411d955a210c4ff411b92ea24f208cc6d90e85045e6fc80011bf5045657e82bf0dc61ea2011c33f00460d1a081cafb0e262e64388408798ba317c2f78087160103f667180cf19c903ee68086e51a0503de6788b4f19e503ce68e8d1f01e3060437f8afa81df343c0698d1081cb333c6668ca1168e328a03fccb701c9002e0058cc9196e03b400580f9021e332403f8c77190e3264005810f00f2332403f8ccb195e32c46508ca3192a321408a8c7481db322c5a28c8c80ff32dc6368b3b18dd002e08b807f021e322407c8c7b020631ac07f8c5b01e203bc07980f701f603b40058fb31f622faa005c00b17f103b60768c0681f703ec60840f781ee307a079c0f3185d03be0778c3e81e303f4626407f821e03e403c80ff0202327464f8c8d190e31dc63c8c6f18ce3154623811901ea03c46138c291846305c03f8c14823330dc6198670822f043c07c8079196632d46508ca3022632646438c79022b319462e8b3518bd044e6518ca119162d0464641118222304c0658c14822303c460b410f98fa034463f40f980f2040c6344079821e044407c80f501e230e461d8c33184e30a46118c1700f23052088c1011891043e07f8c568207040c08080fd1895040e07f8c58820331040018c4281ff313c0668c5081fb03bc07c8c3c81df03cc0778c2c81e703dc0798c1c81ef03ec07b8c0e81f703ec07e8fb11f5e2fa207ec00b17ed03ee0768c0481f303bc07a8c2a81df03cc0778c1a81e703dc0798c0c81ef03dc07c8faf1f5a2f9a07cc00b17e903de0768c0281eb03bc0788c1881df03cc0778c0a81e703cc07a8fad1f562f9207ac00b17e503ce0768c0081e303bc60480f101e63ea47d38be081e7002c5f740f181da2ff2077c0ef01e23eac7d48be281e3002c5f840ef97fe03b65798bfa80172bbc5f6400980122e5c00540eb80122e5400540e780122e4c00540e380122e4400540d580122e14005400780122dcc0054005800a2c8c00340d3800a2c8400340d1800a2c7c0034003800a2c74003400180022c6c00140cf80022c6400140cd80022c5c00140cb80022c5400140c995ea2bc458740c595e62bbc58640c395e22bd458540bf95de2bcc58440b995b6002a056c993001502a64c7800a814f216400340a590aa001a051c84d000d02864258006813f2124003409d9002002a04dc7fd001502663768006812f1ae400140958c32001a049c615000d02462eb8002811f1754001408d8b92001a045c5bf000d02262c3800280ff15f400140798af6000a03ac0070aee0012039c0070ae60012038c0070ae20012037c0070ade0012036c0030ada0002035c0030ad60002034c0030ad20002033c0030aca0002032c0030ac60002031c4cf00110186266800880bf0fb4004405d8616001202dc30500090166181800480af0b6c000405585ae0002029c2d3000101460b78004809f05a4002404d82ce0012025c165000901260548004808b029400240438146001201ac09f000900a604d8004804f025c002402580c20012011c05b000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x35d46c3400b801635920b4c00b1ac5058665e814a81eb058407a8c9282c3323c65440eb9f1e03aa0a9cf8f1f2502ce0598d4c825302cc6a5400b8166002c6a740ff825234d2059c2e102a605a40b080b301fe33f2170c1291a710b7e0948d3681d73e4407540e79f06039a09fcf71027d0a267b6828883cf3d240f342519e8e079a0b8cf4302e105be773816e82db3b940b641fd9dc607f41288eee83fb07f477d427f9cae09f612e8e4282cf38540b341659c2605920afce1102bd09ee706815c84bb051412e827d1c1609ec70d427d84fa38a212ec25d1c6d045e6ed8116829b37640a6412f9bae04ba0b5cdd30255051616e816b04fe37440a28de084ff09fc6f742dd9b760b6e6d282d99b1e0b5e6bc82819ad609d66aa81639a82056e0798d2e8297334c08840f3840a03cc0b1815b19ea33440a540f381e63482102ccbb02ef323c65240859846021209ccc21010903ae0bb813901d63e6a09cc1391f4505de0bb820501d63e62102c1391f41079e1028f5d03ce3d4a102c2051ecd05c60b88f5b03ce3d420b8c2051ec905be0b782511de505be0fe8efe82db05b41288ef082db07f477e416782ce05b413d8e2282db09f4718416784ba38fa0b2c16502ce09ec710416784fa38ba0b2c25d1c79057e0af816504f6387a0b2c27d1c59057e12e8e3a82bb05740af827b1c39057e13e8e2a82bb097471c4117822e05740a28de882bb09fc6fb414d82e205340a28de6829b09fc6fa412f82de04bc0a28de4825f09fc6f9412b82da04ac0a28de2825709fc6f841298252059c0598cf902bd04a60798d24822304440b2815d029a33da088c0f31a4502160978275010a04ac088812905010b562d0803d15ed0b4e200899f1605061e7aa8a4d1ead055676f8edd02aa3b741e68ede82ab255c580409d8fc619f404e873c8263033c0c38155026109be1478143044109b60008867107e203a11fc74704d908de57d874b04dd08d6124813d046e08d20f8c23f160d002600481f0836f0fcc0db423b95fa111c224823a85a30c6c08d4115856a04520d7caff052206ba0d0c93f1766251a0cfcafb033e2d2c0d040ab81a202aa167c71515f50b361d18b008597000440740e381c6297206dc0db15ed0b2600185cc858f108c58142c5819e04c2161c3a116010afe1d38b0081af035c57b40d981b22bda06ec0dd15ed00ae065802a857b001418742b988562c0a158c42116050abe2138b028557109458142a788522c0a151c19f15f5068e0d18afa853b120c582429b819e1af214cc00915c90a565388b06850f29ec583415194ee2c1a099ca73160d040606685d8816705440598cd719b2333c66680e5020202cc66b8ccd199e1a3a080caf7021a32dc65e8ca7020203b66458639191902ce1438133196e03b40998cb7052a0a1c05981011952323c0978275010a04ac0888281025230845948c22852b04cc65b828715ee328c65380b3020103b66508ca701da0402059cc8b01663232107ceb9041e3aea0cec19d15f50a4e49e8bd712850a366a8874f1aa50a2e1ff80be82331d1c08c4281850230d2099c133198104fe09f8f7a851304fc7bc42878266330a042c08518c109d613a8c70804b00e401283408483092c12480c505d609041a34285843e2d4411142839cd20dc473542139b421ef46d141b39d72245c75d414992b6084c49f88650185016619f80590681051e3ab81c30192001406241459bbe03dc6ee412d9b5e36c46d08da31b2a2dc46c641139cd222ec735410f8f4e2bf207ec347164e0d0a07dcb0305de145421140df95ee037c59380da81f32bf430381b281ef2bfc15c8afd0fd503be303867881831b8c39d4087876e245c580407f8196162a03cc145028e2bea005c0f7050603bc07d80ff19fe03f40968087001601e407c810f19be33346708c8b022601fc6468c8b199e333462e8c5f018218ec57b407f98ca31e403f8c8d199e31bc332407f990e31d46428c9b195e01fc6624087810e32540a480e5195504b60a480e5025a32bc663800b19c10a0e0798d2881ef34f469d82831a5603dc696428381fe33ec0b0816902a703cc69340ff82a60a0c0998cc701fe04b4658428399ba04cc6608cb719b6333c5a48ccc826703fc6568cab0226040607a8c9081ff03d40438c9681eb04cc141828501fe040414080f4850b0214631428384ea31ca140cc310b6e30ca13fcdeb000e37b213ece25000a389a12ece3310d638d2128ceeb12f63ba20f3c25103ce2c0c7a58a371e99094657d8f4b09523d320f3cf4b042a3d3209fc13f1eee09447ba413f960604fc7bb825d1ee904fe0f38b0681d73e540758f9682733e740048f9e825b021c64d813f04ea03e463b40878272021c042812c810f09d463a408598ba021c57b808518bd03ce0798afe84f7385c4228e1884f308ec57e42778186219c49e427598da18246374273819209c606880c484df166438a426d8db21d02135c1c5162109a61c083770189099e01c8381068109965388b06848b091457e425d8a0609661288b0284a71c3c57d40f181e22bfa128ca8f0a0e2c1a127c67d0126090e34480c88483091c124824d018a0dcc1178b10847b0d1c0118b030856108c02e823c847f2a2c4cc8a7a847b013c06242399086242a11bcb37044108d6124813d044508ce08380c5006e0382118c50d049a) (ReplayFast.packedGroup 6 0x96454582be812f024404b80c2876307342058156875b2c1c4cc83a28757124c172833e815703141138081004f00d4021802701550ea6696816315f6356c6ae81bb1a7e05721d3c639127903063f280c08447088459b8222874b25e449e42f595160e8a176c2f505da36846d18d991b1a2dc46c54209949608221d1cb0702662f1c14343298a9e2c120b4caff031605a20afccb701da0392097c12f02bd04a60948d5e82cf02cc6b0416582ca0ca40b38e528743059472742a982ca3932152c2a515f60aa43ef8af6849f01c4127418d863206320bac04702e90d9e1b38b0482c701e40b1439f82a20e762a78b04817b02f457e439b955a0a1a1a7c409081602fa0d4c327059d06065458b0682db2ab40d441559daa05b205ec2b5030102ee05d80bd017d04e60aa813882eb02bc0ba834e82b703cc0ad820d037634fa1bfc39b03662c02014c9551285009e0138029043d07f657b807d01bd0126760804586fe3b440fe40438086012410f4035806a011410f43278e960c9a1cdceb9077a3aea195c32b02d90e667348b811cd50dee4bf8678864b36546d5410d95ee328c08641c782e20dec192411b82362ec40e34397928e2ec449e42278492089a1c2c191001a0c640188384825b36c40968d8b1b290e564bc82928727072c1184391955a07c21c2c0bf045600aa03fc5b30dfa164403f42a395f60a5c1514341870a24f2120c34316ea0d02114c493045101662498240804b016401280c4871f09fc4a1438d86f63c5a188cafb02f60c421c5c97512010e265048bbd14050c4657d849d07110906188803704810e2601d819c84530c4c114423d96060bbc11e42cb90820b2a1c3c11b12ea0e164348276870704dc150821a87030f2c092430b806e0f2c185411d9496047211cc9750471070e01b80c481b3035c01a80d8837f35446a981bf03860312121c68704850c2e1778493067d012e0ce804b0545013610d804d043d0be61748346821716d433e41098212042c58842e19606124c07d42df95f6050c019817d82fa06720eecb07155e0772086c0e50296043465b416f8a0a0b320aac15502dd07f60aa81fc80f301e416f416b865205aa0afc32902bd0596194816482570ca417c412980f204a207fc07901fd02ce03c80b2810b01e4194808502550516042807906520514741415b80f202140ad40f380f20214079414b80f202140a540e580f20214072425180160b820c3c18704a104fe0c3813e82e3061c0b8413982720c2a0b6c15502d90dfe09c8f0686f704e4784415782ae0b120d7caff056a06ba1bbc63512790d9e14e8b5e84a7082c6d7424f80e616a4127423795f608dc2cc874b04a50b3e57d82cf04a72edc12943658b6a292c45242619b4209846d143639602020c28a82c286c3333c3478ccc86bf153c4a1435d810a01e4079828d04190d6e57f829702fe06e21acc36b06da2c4206ecaf701b22cc406e422595ee00ec1e5822481eb145407a4169856606e2005c07902d20d7469f835b06b2002a1aec12900150d6e0dd8d2a82732c1478082d31e0501e6678807919e502161ad808505aa04e21adcafb027200fc042435981fe02ca080c6350c0204021abcafb005e12540a1819c86ab09fc0d041ad95fe02c40d6410d999e043466640a38146281a1a8c6350c6e030a04fc0a5013e242a1a7c02f00550d364218a0a842b085458143358e8e1b6439e40a3814627fa193c7470191025648083271216025406441118c0e240207ac0830669039607a80e502210d2e7248e5c867b35443af8d52837735440dd8d528677180c06143399aa21d5c6a943379aee35fa19ac1430435078e6d087c51b4507860f081e3017d0cce0ea81d7017d0cc66a887511aa50cbe485809512010a6e14d80c2865b3ac4762432b9d8a3b52194ce07024e3822193c8371216029445743259e2e3c9c79b4087810e03120d6caff052e06b2191cd7f1b290bc64c286070b6a19e2087cafd0dc6181c55c810e84b3146412c4127824e0bc458041f3929e25740f94125893a00ec19f4123824a048c58843218bf61a1c342431f82f602fa18ec81510620b2a18dca450e9a1cfa188c34116ee0d1216dc99b05b50b765088a1301910b6e40d826c85170ff4145422595ee0a8411242d99606050c25282ef01f62e1c15842d795f60a8409b819c831b00c40c6802a850326844d180c284ff255c1e68b0084fb3a54757427b9d2a3aa213ace6f1d0509ce7228e5884bb391472f416b82d609ea102cda71b7907b66d38dc283cf35ec6c841779af6365a0adc15b1ad9058e6988d4882bb34c46a14145825609fc738412b825609f472d412b82c604ac0ae81451c1d058e12e8e468257058c09582dd1ba9058e0b182db1b7d058e0b182d91b51058e0b182d71b25058e0b182811af9058e0ad82751add056e07981631ab103ce079815b1a8903ce0a580f31a6505861c088c111960ddc13941478ea206fc0a340cd8bc203343b8860303d903d607a8160822303d465e8111040a33520a5c0f5029605dc65f413f83ce04fa128c251027d0c3e7968f3a861b3cac79d430b9e163c6a0b7ced902dd0c2675a8eca860f3adc76443059d6a3b22181ce8b1d450c067328e7a85ff399c73d42fd9cce39f217cc1671ca1045e6e4811685ef372c08b42f59b3e36ca179cd9d1b650bb66cf8db485c3))) (q (ReplayFast.packedGroup 6 0xc9e064832701161d021acca2506b1057e059812901fe01e469f815f1a5510660ed841880432ab40108bc505290a9657f8291066606e213dc869054a2b22022c04504f63b0a20cc4e30529105e31c81b886bb2bfc5af81ae836316d452581b081eb0a8407a40ed86ba03b457d41e38416078c57e439b8c5a25e40f742d586260b52124c609049100e611a8038825304a46a880b301fe34b46958b611aa50b2e4cd82ca86db0c4c1b6413187fe04c2043c0871d7100861cd8b06803b008400e81be85af00ec16b438384b22a341f5838285bb0b74064883b071103ee5818143094a03ea1bfc37f160d105624980228827124c1b3437f83a60772108c9990735083e0f5821082232ae408840d381a6083a099c133160d0b9e556890a81732c0c28a8b0305ce02e2043cebb06fe021a01cc28f007202aa0cac197032a035a208c49d04810a8e57d849d05450fa61f482868297052c57e424592ea2ab4421832e814b124c12240a18142029445343dd82f201ec10ec081043908d60e5828f0469085651b82148597206416541018eea04021e6ca4b07b90df62a58afe86eb06cc748426d94960f32124c97503c9051e124824b028e0dd41be80c484a7069c13680c281732c0c0a180b8825b35fc1298d9b02590f962a5839e858f0b1c79743c792f20f1a0dfc1bf051a2bea1abcafb05420d5a013c3e5004d042622b845b02110db6246825b86da03f203dc36906de096c03d4027844e009c0624131839a04c2075cb07151603aa1c8c391160d0a7e5888247053e087a12fc97f063e24f212dc25f04b60312207cf3f02e1027e04f80c8804f01f401343f58c0624021f8c15904f10c966bf8325025d0f961248141042d04ce0a88bdf02650f8e6d5814c879f39dc13a4113822639020d1cafb051e068a151c2a315f5068e0a181a2862b0c541e743c78c0e241a1bdcac9160d0a062da837a81d70a041d140e781ce03aa1c2c843130a0d92016c07100590de61d08e60849f0f1c123417b82f6093a1b9c62d07c5028e37180a280832ab402043598db22802181c3e506f50bde072815c85e339dc1f0427b9d4a09ea053ca13014d095e1a882f084ab1414041821e8247333c0918ccc838335440e08d52828f091c1bc837280f7095c12a83588027051c6a8400d8026003403d424d80da1dcc12640118022003c1c2416585ee059208bc11702c904ae17b812a82a7045c09540e781ce054a13ac27506050fbe13a8e9e87c309d474e412982520fc2059c0b307e105366e3814c878335741f742f585ea2c1a04bc3c11e3d02260448096838f3ac40e342c7858e3cc20f6cdab03d90cae759832a86e70dcc11340739d4a3ab2016c07300590ea63f683e0841b08340bb427187520fba102ce7507e905ae102816a84073cbc798820308c6118413843cf80660d0a102c1e704090a267348e6b079e0a220d6c83f06c9057e0af810d035a32820cecafb00760672206cdc502990f061e0843d055d102e6ad83ee88130da417c4407856a06e20a3c1471aa5101673983f4854700ec151437386e6091a201c951034106be57f80b1035d087610e8b4b043d10061068d8087fb072c13741e7841a079a1fdce7307ea3a6216fcafb051e0b7a097cdc1025d0d160628179057906362888b10815f0d1c5958344808f011c057818c87ef2bdc07e80df00ba041a0a7c14f050908262da8208855f0abc58143e392fe25121f0c98905310ec63a887570191093e09b83b0805b090c12785a917561a0a015c02d00550b1e50d8a2116250a2646080c883f30a240fc415b84b22a2c16340ed87c203b40ad435d87c203b41ae43039cfe0c0a0ffce7f03fd03ce07680f281cb03b4072420d87c20832128c3e104a1002e1f0800b1aea3622073c3e301cd07e61f181f887eb39fc74343f187c235ca1f7c3e11ae109d673f8e88829f0d1c011805d044d01064218a08805701040154145829e0b12042c3e11cfe03b40428275073205121f6c3d307d72a2c0418b0083db07b4097419d894a06721eac13b07a90fa612c82c287cf25fc08543e58c020c7a1ccc3991ca90f8e7be8abb1efd0f866b381db1ad1094e57e8d8d1b32094a0edc1db15fd0abe15c8b51055d0f7e1138284807300e41b78240838f3b140e3433f871a3c9a18fc86710d2030a16ac03f067d060e0c1831e845308140b54037818a00dc114403f85aa00fc57d424585de0d1a03fc63310d201fa098c13b0261052e1138244821b03b40a5810c87bb16d44c288b086c30aa473041c782aa071a12bc17904ae0d620a5c14b06c105f608481230cf9043e57e87e5021d00be57d802f02f909a673482691cd50f6e0978dab1b810f6631c827f0241059e1718332825f059c097416b82ce05aa0a6c16702990bde0b382f6822f059c08b408582ce02120a2c16702890f5e12c8286866f124c582421b95fe152a0fdc97f03f501ee0a1828f066601ec10d412d9b5e04b4109833687ab145410d43d384b22a3410d42d385a62c121e8cd510ece354a1e7ce69119639aa178c2f10fc90f364ff8bdb14010f262d688cb114d0f0621a8f1e877f16b43a5873e800b0014064429b80fa0382126c06700d21bec36186dd0535091e126824716210a9631b83a482cf373c1528dcc8167059c05983bb1a8d02ce0598d5e877735446a98b631a7d0a6e140829a8773) (q (ReplayFast.packedGroup 6 0x7cc1a6409795fe2b24582841b023621a4433809680df2bdc57d807f0b6a292c037806d0df60802050c08f0529025e56481b703a62f740e1406f92fe16d45258aad108601b410086df114e08fc04c832f01420c9a030c219061d00ce01981cf160900ce5828b0316020bbc57f806f03b6145457b84930a8615245af809702860a3c006826f01f60b64158811f08f20a2c03f803303be069457e8061048e051c1e18288812f2bfc7488ca100f235dc05981c71b7203fc096840d022607fc0378d7f1a7e2bdc57d8d2b051a05740978ecd16be153c1be8b0309262c04177811b10d6217c7208097012a2ab418f808f05fd01065568843149601040ab41df8eea074c41f81a71496077a037c06f160a073e5838aff0a9501be5828b01160601bc57d80fb15fe047e57d84930a2a0b7c006828a80df0df4581849316020bbc28a8af715fe153c2a1854900de34ac07d800d05a611e41458033023e2abc14a411f95fa073c1fe8147068501be7488ca100f235dc05981c71b7203fc096840d022607fc57b8aff00fe0a346bf8d3f02ba04bc7668b5f0a9e0df4581849316020bbc787897502363cfc435885f10ce390404b8f1f012a292c42180c30c62047c1a384150792080c03740979e7e2c0c78783f303d20a7404b806e81170c7c045424b8dc6292c2da87e5039107ee5588a4b10861b8c0d38a0a839f2bfc0e7406f9d2201ba0e3c0790495070e5838ab1073d05c621f81fa810f07e413c406f9caa3a94724806f1cba0c240b881391d320c342028187002e00640738087038d037606e81fd038506f605881bc84372c1410d433b875e0ed458843019d4a05c2088c843022108064c2833b0401071e0e381f885db3c4c19e41139caa0c04089821082e30c24756813905da0c340aa8187067e039c79b817103f10c3e1c6830e867b0e3479443219d663b1a184ceb106110bb67588ec68017002c176425184a20bb20c3cf69030d04fe7b4813e83f33da40fc416f82de2c02036c06b00d90a9e1538b0282c70c8458240ed82c603b2049c3f90125058e0868162851312941a44215842a0a72139c019010d01c64538bd91155001619e83d1000901be72a837904e5006603780710511005e00b801904d109ce1788113052d03260718a290191001600281be83cf328c0ae81e704e50e8655c860505fd0e661028e9886af3a4417842fd880a09d214bce49052d0836200820c852f084c14b418384fe251a05fcafb017e060c1ab42c195fa0b041f840ad960602b417e416b95fa3634105816a864b082c192434985de0d220b7c08302dd05de7248176871718b41ca4111930a04421bdce4b04b9077e55781de86e709fc4a2425595fe06e45af40c9944e0322125c10d04aa34b210ec24b04390aa669f82a8852f0bc414b83991cb90b9e1b482e686b729341b3432187e612cc189841280b3051c02c418d8a16063217ecb0307e60aba086c10d08160f041dd815c811725d4045412f841a0f6c09782ab84160aaa17ccaff13322c14583854a859705740f342ab9b16079a153c2a716ee0aaa15ccafd1b1a082c6ca83e285530efc6a383c104aa34b417b40ff84a203fa14bce7907c109d673c83ee84e339e413a421787420bf2109c3a11cc5084615482fc82ef0aa4731414d9b5a0532097cdad025d02ce0598d82801702cc00540ed81da05da0b1c0ed1b010436086816280f3043403c404185a601020dbc373160d05160a28b0680db01b420e4095935202520d7c62d064105ce1088b0682cf2a2c15c4093839a024a0afc1db082d054e4bc83f482530b4c20c411790c60b2a07fc2ed0716045a072c0e51b72054a072c1291a5a03fc0598afb042606dc13880e5196e2bfc05882b503960d6c582412995fe085c094815f06f504a6059807901ca25fc094810d194618b465b80b11a7e03fc6958173052e107c0d78afd02ce19441eb4217842e0be46dc8152842f085c6dc8152877f039403c42f995fe084c0db8b0503960a441ae8cb701ca01e412a85b502d218e407742f395fa363410582f885cf0bac07e42179b1a2bf4005820b05e5084e0058d8505d906de6c58afd00160bcc17682131aee360a04cc84305cd01061f981b70132010204ac6df0239022e04580948233292c1df8119019101460288216844f007c00b8291044e01f40e582848847181c4bc890084e7082c114408b81162292102c405040a0e6413940f995fa1f9436e80f8850318d4300828081df25e40774421834e2c1a118c08304610dce55881d3052909e62a780e683f7110c13c417585a603ea0b3c1fb06e600a44358b05160205d40b3838087af16d43f283d686df16d41b7441f82e606f214dc10505350c863f285b512fe0c8212acd3f051a09521c5c12d0819034e545819d1605021e069808685ff210c1c542fd85fa0bfc1cc8e60879b210c1e6441d92fe20fc18f88a482bb04340ae43d78c0e0dbe4c2868484ab351c205421f8106087c12a83d686b30ab415b8b10838b07143a78afa85f336646d742cd8fc61fb458940ef8fca03ba092c0b5045606141718124857309641f582cc84db0be4062402180422c1a045c08b115d02ae1b4836f0155067657d81430339055e1ac86d904da0ae20a2c1a7004104d609a8144812704ec0ab408d812619f404680c8836b124c0da42d785ae2bea20dcaff0a95) (ReplayFast.packedGroup 6 0x2a141f6822b032e066402a819302d20f2c43580e1006a009202acb0701420a3c0b983ed032e2a144cc811b0a86020c0a28193022e05a44328095078a0e2c0ca4053960e2664582854302fe0514000805300ae01541c08173155a046c0b58a8507da0a540c98197033205a4149835b10ca057c04a80f701aa0a6458940a183b20284583400d8106051457d828f160602e428a80ff001a02fa06dcb010a0a020c0b782bf00b6030e02181be8143076c0e580a101d902ee58381db03960994050cab115f9026e14882b300be24f204ac54b0a9206dc588839315f901b60dd828d15f501ae57b886b12ea0e5a032cab100c901a614881bc80cb074c0a8404f960e2bdc4cc811701e500f617e8f1f043205b201cc02100650056581804f02820a9a007cb07070605ca004c313093a00e2002cafd005201941488639020a063c0cf8083000a18b40678351002a003c05081d500be03dc43381a112fe05a401e835501b616d44338b0713420c744bf811b00120614112831b00d21a5404d81a880d319ec2fe811880cb2c1c014897f019e24f443388690401017e31c8254800b2c1c13d80cf033e069c7488029160e086402f8005160e033c032806b0401001618f8f1f149616d44bf85490a863b340a2808305222bf41c9820b1b1a03fc786818f002a003c6bb825301860e9c1cb8127103201b408280a102d236e4651836d1c8232dc01d80bb024603940348229000a08440ab812f0129017e52585b50a8600a40d38afd02f62bec37e805f15fa05ec57d8b07019e1bf4035820080bf2c1c067814502f62bec4cc897f033e020c148839303aa0d0418f8253018618e43168355024e20640368255020a037c1b680f706b2072402f89fb07d1069e0148b07151605ca0cfcb0716022a2c0148172811b0c7c046418595f6127416b418381620a6a0b4c3970306035a082c1cb02d103fe0ea83d48193291451680c880d335dc1df80b3055204b469f8afb1a560a3417b806880fb01f408280da80972bec150803b093a0b5c0258185033d014607b8254809f013c028400b8042002a066c0ff160d0086582802115fe152a010cb070052008457b89a9019a03ea073c02901cd06964ab81208347128412d413d84ae20f4211400995562944004408d92fe16d40d6836510720d4404640a183c2101a043ce8f05e22c0409e83fb010e06cc195408d83560284046415d843205720c2c185004905ae31c8394817b25d442f8951128d02561bd816b017a0254043411d8dc60e840d1811c830f0b6c0c34087960a04e404341a384f6069a0a9c1b5160904be1bd812e828b2c142a7821b160e2ab4421827b02a60512056cb0704f602b20c3c35104bd05d609f863101f505b605e813907f60254043c33f061e021a09fc9550241021e0ae813f010d051e554800880e70cb403981b3028d044e343811282d70dec1cc413d836604f20a3ce9107f502f6752814680d3083405e4067960e019c034413f9e6e04fa0aecf37081d055e7258212829b3cfc0c34149879e0c220a3c2710611050e1e78304827b09c4183412f840a09d2095c2051d3500de0a3803680f701ec1ee813d0441047e6a88d53038209aa08dcb0714fe2a8c14340fb863e046a04bc5b512fe18b43f2824d00fe09dc04b812081f32c1c4cc816c81db2c1c076829481e7050c0db40ed97ba0542024c33b057901160248375008902560398154808b09f4022407380e60c82005c00b160a2bfc583854a801702540058af716062c141f984b5092618b457f8b0506ce00a4168409580522bdc31683a504f6219c04a8200818304ec0ea82c4815b0e841bf40ab95620f1a051c0f915f901065818493015900166bb8d2b021a35fc57d80ed01e60f6c1308d77025e0f6c0f18004802f005c1394029873a2bfa005caff00162c1c2a58b0480172bfc019800b02c62c0a005caff15ee00cc08f80a315fa072c581862d159225fc0148b0105de145400584a5051e03ec006823501560c541458b048017047c7208ca100f235dc00580b3038e04b40958d7f15ee00cc05182b9042218b4564897f00523a440ff8b03160214546c68d9515fa082c1418d3f15f634ac05d828d160a05740f68db902d6152c724825d080a3cfc316897f00523a4474c8e41052e2c0c582849306262c041778ecd14963c7c2da8f0f06020e9455683a900823cbc798888f02420e3c5118a2112ba253c20a82d5048607ac164820281472bfc581824b15f612943f285b514961b8c39e80c101e2068c5578a4b0c5a2b244bf81af00520ec45808175014500e620481cb0071002e059800a828f124c18982eb06d20d1a08fcaff023e2c120a1c06700ca18cc0a4411f95ee256c2a781d080d301a43b981dc81ff18cc07f41138bfa07ba080c095040103fe31881a681f31dcc07c40bb9a7e02ea05ec3e30556053205dcafb1a560a3416540af94961b8c0e440a194960cd2019cb0500662bdc57f898512aa18b41af409782021804323868480df17f4343836e80672c1457f8033160e152a019c06f15fe00cc57b897501fe2bfc04b8afd039625d41478b01056a2b2408d8b0510d6217c20d85430a92095431780a107b22bf40e5817b01760b8c0578147049202f2050c0951332079455680a1070d03fe2da862d15922c141af811b10d2219c5258999155a08041d486df013a)))) (q (q (ReplayFast.packedGroup 6 0x16d452580710042002401c811115fa00640ac8a4b160a210c2da807105662bdc4bc862d06be253c005802902ce01d404b838f00f6046c01a838b0a8615240e5805500060f244638b13059a001c01680d70582052c21b844b05d208bc024402181ce056c04f40198012395457b802907163904010811115fa082c035800b1b720f6c1a5807905e60f8c1b080391aee09440b282110c5a3b340298f0d02523a440378019007900260888afd15ee00a4582838b0016059c12c809712f218b41c7839700122bec01f86fb009d00fe005807b00522c1408d803515ee25e4316835f129e059c03a809704b20e2c1c7811115fa002457d81eb072e00fc3eb8b1303e628b4521888f01c500fe005807b00522c1408d803515ee25e4316835f129e059c03a809704b20e2c1c7811115fa002457d81eb072e08dc167803f0c960324005807b00522c1408d803515ee25e4316835f129e059c03a809704b20e2c1c7811115fa002457d81eb16be072c02a80e7056a210c06b810308d60d4c1204103820600a44bc8af7072e002c361804e8207040c4db821502e20e22064c1130216223c06482cc811f002c50986d9011d01be073800b149604bc421807b15ee048c4ff873500dd039e073819a809f039c0278b068067039c0198b0682cf039c0b9403d81ce00f2002c0e70009058e073819e80cb039c032410181ce0402043c0e7010d00d6073803481ff039c07f40ad81ce02b208dc0e7023503e607380f881db039c07640ab81ce02aa033c0e700cd033607380cc8147039c051416181ce07ec58340f581ce03d2079c0e701e50266073809882bf039c0b940d381ce034a06fc0e701bd05760738999160d036e07380da82b7039c1228b0681af039c06b40d581ce0352075c0e701d5055e07383908267039c09940d181ce0342061c0e70185054e07383ac817f039c05f415181ce0e7a0a6c0e70745050e07382f48257039c0f840b981ce02e2053c0e7014d02560738094822f039c210408d81ce0232040c0e7010101ee073807a80eb039c03a406d81ce01b2086c0e703010296073829480e7039c0a84053960a2bdc029897903ed014e039816300aa014a039c0e700aa002c03d819b1086292c0398a09137a00a41434073960a00e40c584b502a501560398b0480a7039c04b8b05001601ec0cd810d014a01540738097160a0434052837100a60f3202ac843130a292c1e48054821b039c57b862d12f2014c1b9409782522c02035c02901ce002c0108d7700f6066c6508af70c5a0a541d2810d0256039c005807b03360a540ed817304b20e445808af70c5a25e41c7806b07162c1424e802115fe045c0738af7012e002a08bcafd043a045c00485b51086292c038812f04ce0584136410d9a5a04341918d8d00ce020418f412b81ce002c0108d7719422bdc57d8d2b021a0c8c04b8d8c811f039c005807b0336081a039c86b06260e12030c21102ee023a00bcea500e6005c19640458256011202cc2ed00c2057402c409189260b9a047cea50285009e048808f0cf1008e173802301fa068c013836b0319038604183cb01c105265828aff0722152a022cead0089050e0a1814903660d5a0a3cafd1b1a0c9209bcafb054204dc188413595f605fc0ce412f8db2284c17c834c8253002c07383910051039e582854b15fd015e02b8af68177076405d405981ce01640a6403d807a2c1206ec0dd15ed00260a2800882470b740054105820a2bfa00ac0150015047e0bf8b04823b0a440c1407d80fa2bda034c06915fd00be148802e823305141134117828a08d208ac3170755039e08a80e680f300846bb8ca100f202ca08ac1f900b1014e0298b0680cb0194583410195622c1a01ac035160d03fe08e8b06812f025c58340ab81562c1a051c0a3160d03d61008b0681e70794583409981322c1a069c0d3160d037e0948b0681b709ec58340d784922c1a06ac253160d03460ad8b0681870fac58340bf849a2c1a05cc1d3160d029e4d08b06812b269c583408d8ee62c1a040c775160d01ee4cc8b0680eb2a14583406d93462c1a02dc1cd026901661be8b0480af0a4403b80b501ad0156053838880a7219c019404f90ce09ec100403384f60402012c5b50fca0a040e486dd063d0076127805880270824046400f81c21a3c06b400d80522c142a5833906620034583818912ea0262006cb0500aa0034582802100da00cc189800b051a2bec1478b011aa22ab44cc800f03b6004c582854b001a002c4cc8aad004201b40198b0515ee2c041468afb071625e43168287071e0964004401395fa0094009806d051a2bec0108033001e076c57e8025001626645568b0502fe0c4c24e8af7051e354c6a887530eb2007406885ff037e05e4029804f050e046c2a185490812104454283c3032e064c08f8223071e098c08a815e8027004c040804f0a861524143825907a601ec0cb841080ab2c1c2a5405395fa17fc03a833104860e6a012cb050a95003e0058aad01da2c142a5400d801e0a340508b01001a2c12007c025160e003c5808083028a0a3457d828f01ea2c0c0b9825907960ee406183b900b6059a01aca49028d00960078b01028a0a3457d828f03b20f2c06d400f960a152c5808d511aa61d640e28753051a2bec0e0828f01062c1400680a100a62c1c4cc8145003a05cc007811b04b2) (q (ReplayFast.packedGroup 5 0x72c14880310002000c58285b510be008458083cb15fe007c581886910ce00540028bd910d603dc15b802b0002000c5258b0506ba16d400f8b0317b208240e4831f13f6009c076402b95f6047c01d82a30822018c092802a8063017c12a8943024a2bec04c80f502be046c05486fb0dbe01d4107402f87660a7a015c001000600ec57f8291028a072c580823100120894070862d02f9008600f81571605007e582886710d62bfc19b836707e600ca00ac10100410046001800103960a440a2809107bd002e001825901860434161400180022bf408080a30279002658285428003000412c8aff15fa00240008259160a2bfc01c8b03005a002c57f8b0516bd002e0058b0515fe2bf408081db07c9002e00180690006000412c8b0515fe02c41488afd02020ca4028814d00e6020402040099602145458181530651000657f8009028a000400f803915fa0054014800b017500260018aff0002007c58280391606050400480b105222bf40808b89051600bc00880470b6e02bc01480df00a1002600181450522075c004401f80062c040008aff05220514041804d03b6043a004c07700990006582800300022bfc058829115fa0404004802b0062124c01e818b057600a403482a50176037c0ed831705ca054400f80fd01a201740fa810707ee033401f4041815e16cc08b403f80062bfc148813f034a037201ec03115fe00b457e824a80732bf4080812b005100c6581800115fa00a40ae8142805b000c1488134805700b4000401b8696021a004c0030012041c0018aff03220044074800315fe02c4148854904aa006c01485431606042424982eb003d002657e810105fe0c640018aff032202c40158afd0c0a000407f80290006032c57f829115fa03ac00480c503fa019c0ba402d805202f2010c0b901d9007e57f8afd0202028406f82ae8037000c57f8291037200a4050400180062bfc0008b0107960a4404180b10466006c00f8b0105d22bf407f803105f600841a28a15005900c60018b0105d20f2c0418afd02020084161825901b603e41d0884302c2292c0468a13011500b606d83a102c100865808afd02020edc11c401f960a2bf400480fe8003000c57f8b010796047401d8031052202c403e802100062bec58083cb01062bf400082e3003e0b0c12c807f00ca00a2010c333065200b40108b02805b000c58083cb028a0a4428a82ef00860d8a010c00315fe0a440588b01079601f408e803b15fa0404076808115f602fc07d401f96022bf41de80aa800f001c58140198616000a005c0950159002600f801b16060bac020400782760ffc170400395fe25e404780091086) (ReplayFast.packedGroup 4 0x3c3c76680930242046409883ff01823c7c4a9894b0552009402d86e50b6a00d40968147006e09a404e840d042e05dc72a82c70035001e000800310d600240028b0110be001c433886915fe072c148800b0006000442f886b15fe05140e58291016e02d4115814916060a2c19b811505ca0abc063814e8017095407b8149160600b410480f4800f00040018aff028a072c1488105097212bc115854302922c0c08a801d018e0a12002c009160a005400280f717b2219c0008aff039600cc11d860901e50016001800115fe0a4443380050c7218b41a88105044a082457d40058002000c1ae8aff0b6a002c0678005000d002e0048019096a000c42f83cb10ce21a457f800b024a003a005c86710d2002c007401990ce00ca00ac00100062bfc435810110be21a4433801500ca02e41e58b0304b2029408c833705a608f2008c00301060064008400586060012007cafb041203d2005c00100060f2c57f808306ba0a4400540098012219c019400b80760894007862d07cd002601380010006008458083cb15fe0a440a281cb0462020c004801f16062c144348867002a00145ec886b020a02dc05a822b0a920d3c1718367013212340af8259005e002a013c00100062c1401a8a4b10be008458083cb003e2c0c03d8aff10d2219c00a800517b2))) (q (q (ReplayFast.packedGroup 3 0xaa40a3806102ee34fc7868b031d4a3634105800d1d9a0e941cb81390c72328c1128d2b03ce0dec17e801702aa01640228085199e199407382fe800f001400386390749001e001800115fe05140e58291000e2c0c5828255045a0d74080821f01da01b40538351017216bc07740078006000457f81450106072c1488285045a2c14000800315fe0a4400281cb04aa18e41d24005960a00040018867000a2c0457f81cb0522001c0d283d900be0d4408280f703620824078808901a604ca003c0010006217c72080e510ce2f6457f81451aee0d7465b83bf016600145808009149a36e400380cf026e058c0c783511606) (ReplayFast.packedGroup 2 0x2c040048255056e0ab407b835d000a24f431b8377034209fc20181450026082418980d5030e049c58184930045001e00380050709002600286391279001e0028007034221f41e6400785062bfc58283130022000c0008e4101ca36e40038aff028a35dc582835d196e0efc05982f3081a072c00289790136)) (q (ReplayFast.packedGroup 1 0x100c0d0827f12aa00240018001000a2bfc0e589790135002600589790011002e57d817f0076015c02580d90c720e92004c00300022bfc0e58291000e) (ReplayFast.packedGroup 0 0xa45828003000e2c040028aff0522)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008848000040080008000000008000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008848000040080008000000008000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008848000040080008000000008000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 123, 159, 175, 186, 207, 210, 215, 219, 231, 234] 0x48008848000040080008000000008000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
