import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d45689d)) (.fork (leaf 0xa213c26811) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1742a81d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0xea1942a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcad8e240)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1aa1742a845) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5b036)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10616d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca19431825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3345686d)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd9dac248)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0x101153) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x10218428821) (leaf 0x131832))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x1b21e42c855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f2fc)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219c23827) (leaf 0x110619268))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19623c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdf5b736c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1a21c42884f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432849) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b8d3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe17c2781f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdcdb224a)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xea1742a853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb6d66234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1a214427849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba36c668cb)) (leaf 0x34c3985b0a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2781f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d436865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdbdb024a)) (leaf 0x3703005c8b61682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c631461883)) (.fork (leaf 0xb215429845) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417829) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f637c6d89b)) (.fork (leaf 0xe21b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f80e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2444688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xb615429843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4c859)) (.fork (leaf 0x104169) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x10c15f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744d81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b21842c855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108a0f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12681c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12b826))) (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744a815) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd7da8248)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23346584d)) (.fork (leaf 0xc21742a81d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720d412815) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x202384688a1)) (.fork (leaf 0xf21d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102145) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c32849) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc214427849) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (leaf 0x16e2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcbd9031e)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1aa1d42a845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107131) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1ca1a432825) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1101ef)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12589a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631461883)) (.fork (leaf 0x108153) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c32863) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b234464889)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4581300)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c698c7)) (.fork (leaf 0xce18c23827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c629451883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1962ac45883) (leaf 0x143856))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdfdb836e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc214426849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1101c7)) (.fork (leaf 0xc21642a849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1aa15429845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba15426845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x124818)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da344668cb)) (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc7d8830e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21a433865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744888d) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1a21842884f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ba36c6a8d3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ca1b432825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdc5b124a)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1aa1642a853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc658523e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c62cc51883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1021842f821) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642a849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19623445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1aa1642a845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x10f195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xa213c2684b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c861) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd8daa248)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xba1542681d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x109145) (leaf 0xc9d8c240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2744680d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1a21442784d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10f1e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1aa1d42e855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbc5712e0)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69853)) (.fork (leaf 0xda1a432845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12581a)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103153) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16626c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232462889)) (.fork (leaf 0x1b21642a819) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61d439863) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc3d802fe)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31847) (leaf 0x110619430))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15626c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdfdb824c)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1a214427811) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a432849) (leaf 0x118629450))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1be17c2781f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xda19416825)) (.fork (leaf 0x17a2744d895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x10d1c7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea15429845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11b806)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba344668cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc758730c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da394568a5)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10e1bd)) (.fork (leaf 0xc214427811) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11218f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c6a8d3)) (leaf 0x34c398570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x130830))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca35462845)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda19422825) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdbdb035e)) (leaf 0x1141b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xea1642a853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb5563234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xce19431823) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f88e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1c62ac51883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2444688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xb615429813) (leaf 0x129822))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0xf61b435863) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466851)) (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0xf21642a849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e88c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12689c)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1642a845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb956b236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd85a9248)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c6284d)) (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x105145) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xd219c32829) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1722dc5a8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe214427849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x121812)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa33462845)) (.fork (leaf 0x1aa15422815) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b432845) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdb5af24a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631461883)) (.fork (leaf 0xba1642a853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb4561234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe619c32863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1b61742d84b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4d82302)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xee19c23827) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe05b924c)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe214426849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x112a23)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x13a26c4681d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xc21642a819) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1aa1d42a853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb8569236)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x124898)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a23346588d)) (.fork (leaf 0xba16c2681d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ea1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21a433865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1622bc568ab)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe214427811) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1be17c2d84f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ca38c52865)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae31c61847)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x760d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca19422825) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xba15429845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb6565234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xd619431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722d41c835)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1cc32855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13625449883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61b43582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x1021842c851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232462889)) (.fork (leaf 0xf21642a819) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c434851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f23c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1a433847) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1aa1d42c855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba56d236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xca18c22825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x141852))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd95ab248)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xca58d240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a433849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x230449a42a38a96149a150c9191226049a13ac95104e90a7e1f88a4485373244653429799b60b0466e429191c2291a146c7050f4d053e74e814f1d3d050e0a18a3a8503277c58189e484ff37346f0427d9c6a050471b42779d7a09da09eca3b066a04f213cca450aa60fc20a9c1531d8d09de0a98ec484eb16a42d5866b116624e2139c6bb15ba1af2138c849149109be332862484db29142a983f284d728fc2a9821482a73b040a98ec284cb099451d42698f161e2408e40f5916608bc50881010f5a03d409342658d6a2ba435b42638f0e1e1408e421b843628fa130c7b116021ea212fc8070455097606d812684b726e45244259908a27d44cc425591821e1c3388624849729141258abb07e1092e1fa8a44848b1c045244243866a0c0211cc3a707420462119ca3f033a15340cf421f875a087a080c8f5020223ea117ca110f4d08ae1238300842b085451f42299472028c185810a844b259c4b58a56844324144848126843f0ea408c4147828a051c0914217891a124c109c8a31271083e1fd8401024508367708ef0834306846a0420b834234fa104c1a11a79081e0d08d3a840b068469c416382c6314a101c16318a107d60b18c4e83e3058c62641ef82c6312a0bfc17f188907ae0bf8c4283d305fc62041e382fe30fa0f0c17f187906060c08c2683b3060461241d78302308a0e8c181184107360c08c1e8397002c60b41c3832e2efa0dfc197177906ee0cb8bba8373065c5dc41b781622e720c2c185171906d60c28b8a8317062c5bf41a383162df20bbcb6f034605dc5b041b383462d720d8ca370e1506be519863a835b28dc30441ab94620dca0c3ca31030d06a64258a48834f04f451d41a19a6a000469b419f842228fa0c8cb95172e029e31c80a7148d060660d8131183905fe61c8c3b02f31c1c0cf8a3e82e730a454a8c2a82db315462b81cb03ae28f43918a3e82c7311c09d8c48824b301c6028bd9151a2f6a08acbef022a2fc2005c00b18022fbc5f8815d001605f40cb8c01024a2ebc5df8bd10016065c0588c01024a300c5f38be917b22f6c5e68bbd034e2eb20aecbc315162f12092cbf117de2e945408ba6801706a40928197178205f45d98191174606145c9816d02c605cc0bc817f02ba002c7778eed1645002e0058b3082bb057459f417f82fe2d220bcc17916ad05ce0b98b6682c7058c5bb416d83022e12092c19702fa02c40c2818b17aa2f5c5e18bc5177e2ebc5d88ba5174e2e7c5c68b7f024a05dc0b68b5f16c22d6c5a780b3169904965b78b6916d604940d041a9832e05f40588beb17da2f645ed81a517a22efc5d881a7973a2e5453d8b96834b2f6c5ec8bc3150e2f120d1c1a3169604a45a641a382da2d3a0d0c6af1475065e5da8133176d05f60588191174102c60cb81a102fa05dc0b68b7116e62dac5af8b6116b62d3c0588b4c8343062c5c04197830a2e3a0c8c191031606045c14191830a2e420c5cb7900062dea0c2cb87025e2e220c0c16302fa2dd20b1c17302c62d920b9c17902e62d520bcc17f02f22d1a0bfc17f03023bb47758b208303002c597417f82ba2cf20bec16302ee2d8a0b1c17302c62d4a0b9c17902e62d120bcc17902fa3bac7748b1e82fb002c596417982ba2cea0bbc16302da2d420b1c17302c62d0a0b9c17302ee3ba47738b1c82ef002c595417382ba2ce20b6c163168205b40b98ee51dc62c620b9c00b164d05b60ae8b3482c7058c0b68ee71dca2c6a0b6c00b1651058e59b815d946a2cca005ca31164900260048ad5001505560048ad30015054e0048ad10015053e0048acf001505060048ac70015001e0048ab3001500160028a67000d04ee0028a65000d04ce0028a63000d000e0028a61000d00060008a5f000504c60008a5d000504be0008a5b000504a60008a590005049e51b8a3314a5048e51a8a3114a104765198a37149d04665188a351499045e517800a821328ac005410390ca001a080c85b000d03fe418800281fb20b400140fb9056000a07cc81f001503d6389800681df1c4400340eb8dda000a073c6e30005037e331800681b7198400340d58cbe001a067c65b000d032e32c80068193188400140c78c3e000a062c61b000d030e30b80068183185400340bf8c1a001a05ec5e5000502ee2f180028173178400140b78bbe000a05ac5dd000502ce2ed80028163176400140af800e175c00240ad800e175400240ab800e174c00240a9800e17440024099800e173c0024095800e1734002409380061724000408f80061714000408d8006170c000408b8006170400040898b760022043c595001102162c8800881070e7400240818732001203fc397000901f61ca800480f70e4c00240798722001203bc38f000901d61c6800480e70e2c0024071869a0002037c343001101b60da800480c306cc00240598362001202bc1af000901560d4800480a7069c002405181960012021c0c9000900ee06380048073031400240378182001201ac0bf000900c605e8004805f02ec002402d81720012015c081000900a603f8004804f01dc002402580e60012011c071000900860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc565f9820d978e2f720c8cb5b0321070e5ac81908013083400481c31dad00260048ede841b083418a81c31da90c560048edc829f053c74d83151d21053e0a78ea486270c4c74c83151d1d0c4e0a78ea28417082c18c8e32841709f471f420984120c64718420984fa38f2103c207063238b2103c27d1c7107d60fa8207042a3582103c3271add07d618e8d7c83e307c40fa82151abd07d61938d6c83e30c746bd41e983d207c410a8d5c83e30c9c6b541e9863a35e20f1c1e303d208546ad41e9864e35a20f1c31d1aed06860d081e3043234920f1c0071a65074610581d10432348a0e8c0071a6106e610481b9043234820dcc0071a5d06d610381b50432347a0dac0071a5906ce0d981f501ae30c40f441b382da31720d1c1a303e2078c0e88c2e834705b462d419183720c4c0c881b5034606cc19443cb8bf6012c51c42eb9d26069474a412f9c3e38740978e1d08fe387a097c94d148d025e4ba8a3b09262912048c12f012e0242173c2bb02f60bac173416f8262073c0cc816e84df04bc137425f8fe6097a12ac12f04a90f261d28a44878f0c2c11543c5926a2bb449e40cd826603321e1c73f14790ef62258a4687770004419410b821628e21dac6a314710eae3528a388747236c52341b182f206c21acc00106b10e7e001861c873b223c521439b911a290a1ccc13102dd0e5e2248a46872b11345234393889e291a1c8c453148d0e3e0a084a2871b11445234105820a28e2083c107147104360868a3887170f545214389825200ca1c3c005073d08061008a3c83f707ec51e41f783ee28f20fec1fd147907fe0ff8a3c86ff0fbc522437b87ba290a1bcc3db14850dde1eb8a4286eb267452443738e7628f21b8c73714790dbe4d08a4886d7221c521415582aa28b21b4c3f714890d9e1f68a4486c7278c525436193b6292a1aec99714910d5e4f28a4a86ab2784525435393ba292a09cc13914750d4635d8a3a869f04bc312434d8d7e28ea1a1c6b51475075e35e8a3a83771adc51d418b8d7228ea026c4ff0a0a2952025c04d0096290c2ff8a3c81af075c06b8c0f1822301c60281250376035c6078125180a301c60886cb14762fc45fa8bdf03162f0c0768bc4837728e40a68a3b17de2fd45ef818b02bb2f0c3438bc481af0d0c0dd8bf117de05740dd8bef069a0d0c06b818b17c22f1c0dc8313032206d40d1832903662d645368b5a869b06ec5f7834314722f6c5ef80d7031505765ec8bdf02ba062a06bcbc301ae2f12150cdf9054237ea0fcc1f914790d2e4998b0912710d26645875d1919096612c8a48827f04fc51d43478052048a194c32916d906ee0dd8bf88447088c75b434584463ad21a1c1bb17f506460c88b9886270c4c5d443419b52100c6d5433f99b61eec66e433d9bf2242c6fd433992da28ea199c951055624d4437811c8657290c1ea807b07ad091616383b1126908be3b1823f024e001409142199a3605fc68c41cb99d2336c66e8ab0837f0f6452141b79472041c5418104834b1554522419794860f7453583d88307086451f410f9472043c535810a8303193c117417f8672207451d417d8c9e1ad20b9c45d1216291a0b1c3f31489045609485e68227060c1228a3c81e322ac453811c816336a42098daa801705cc195816302fe061461b8181037e06dc00580b102fa065c60b8c0518322f0c0d28113178a2f0c6038c05172a2e5c078868f1471044e5ce8bb1022a2f145e18c07180a2e945d381130d5a28ea08acbbf175a2ef45e98be7022a2ff20dbc1b7179a072c0928be2837f072c09281bf17ce2ffc0058c18865705b4630417398ea31cc1958c6302e63192195c185186607ac10181d982da317a0c2c1d9065606ec5ff8185037e2fa2195cc1503762fe45f78bf11826301c5478c04837706145f28be3034a062e0bb8bc8830b05dc0db8bce82ef06ec1958333030a062c1948176866706445cd432b86262eaa194ca4506560ca451d8b6b0c0e2da2195ca3f16d601ac5b4432996d201a45b540079a4e001c69443279ac600146b2431d9ae20b1c6b943199c5625bc7144315862a292474589bb1d110c56521831514923a244de8e8a862b28f4744853d1d15088e5248eb305e63ac20e1ced102aa3b4a004ced900123b6a0dfc1b717a6070c189817d175d06de0df8223032206da111c313175906465ca8191147202945cb4215948a355c1c28d5480b728fc111805b04290b7666d82dd19b90c4e5d28653174d0c466028c070db61b64093430d9496276c49a886f04c50c1e52589e313ca22fc13143059486254452185f910da221a077ce6d0a0639ba062ca3f0e9e03bc0628126855f090452a40ef947e0abc077874e8607291c45780c913aa236217eca4b13b62c3c4f142f785e6292202eca45041e048c02e824a85eb1ce451e42f393f215dc52542f18d8a049a176c52b0a6a2952175ca7d05110b9e15d817b05150b860a38123008a044216fc57d057e0a1a169ca430a56105c1ee42cd81b2037408c42cb912e228409342c9948e21144a388a913ea0b0a163c3b514890b1610783d68587236452342c19332292215bc2bd02450ad605181068567246c48e812685630ed429342af8e9628fa034c069148909e66e788c91ba1084651f8a4504f2154c13583ed042201d402a8122855b21b408e42ab917e21b449a42a78ce2) (ReplayFast.packedGroup 6 0x9f21bec19107bd0816226820483d311340f4404f8322013c1be8cfa83e311340f843eb889a0faa0d9c191036506160c8818482db013c0c8816c81af064406b4007809e0644226800687ab064402783d4865306440278328836b013c0c8844d036a3712273c04f03220852272c04f03220df467a43e18322013c0f741e18322013c0f041cd8322013c0e641258322013c09242398322013c11c8cd087bb002c1f042eb85d60f720a7c2eb029d0c4e175831286330bac18c44078386101a202c1c3080908260978208841704bc70d820a89c7070c72344e18386392226fc19b0731136e19783c683a719f44608932839f073c0e981188587291c08e84db10720b0a26ecaa50a4d04360868a690215136e45688af02390f0e51e83c315e60bd226cc03f020d135e66d82db19b913565218401008a0de2269ca4b0f0628441b044d18c8e23e2267cc070d963012266c5a90b5624e2112ce6d1cde26944d482248997013c0c881e1053607bc1a48c788993252c33a893487ff0ff41ff8a54898f083c1c08368898b028c05282c2898721bc260c9471269070629b81c10a4d12fe73789851cda39bc4c484af01860dca25ec09d057a0a2a15aca39009211f415a44b5947e0cb40ce818288ff0cb4180445d868236746bf8d8888b336cc6da83411afe0f6a101ca4913ea20f4160400b8322080c22c8c77079612d400544598366002a1e5c47118c5070e72084bb1c85064661481131855013e02781910796070a027ca3d009e06442498a390bfa070a027ca430386013c0c8444d889a1174521412f9c3e387423f812f08b2290a23fc47f147112d60c280d6869f19f4324834e8947034c0e384a2822b1a04302811489670d2463244b18a9613a201ec1c7007912be4d689ab024d12b623c848114a912ae2118475078912a6603814d1809129e06380b30239038e07180e11269129633e86810239128e031803d807a0e2205fc351017e0d0a250cae1052109be324826e893f26ec524449d87060d6223fc49d12ca11fc521449d92c2291a132ca3b0c9e099224dc409024512663aa8126892f284432788f4846b322c11a8c8c8347336c3df8cdc82ef0d2463c81e2824b05dc09281a2892b012c2fc81068927070c0258190892336cc247cd891b39122e64587691919121e73689ad1cdd120e0858027020d11c66458227191911be7298e6288db1f04093446b99161d8c6464467999e11966588cb888c3336c3e08cdc856737e41598dfa81ab0a4406a82c2849f0934127811888bf322c3af8c8c88bb350c1388d4488b338742138e1e88af191c47d80df0f59059e6038c0502c305840b3812288a728ec19a813888a337c4702444f9c0a3852226cd4303523512225c1730245112638e87210239111e65c8cce84bb28ec32788fb020209741a844418c560d3a060c36b01820e721b6ca430bf226e41b5416b8fe605aa0d4c1a906da291a21dca430a6e01241c544358fda05ae38f87e882d305ac0b48a54822b17c408a4421948e211421043bb90760eea217c4bb096a29244fb835285e7158c17940a7814e28e2179c2f306a50ad651c831705690bce1798a48885328f418b817503f1109e241895d148d10964bd897d0239095e12b81750505108e211894d08fe291a211c9531485108652389470585107e2018a42883b394473042079c8a3884103441b9bfa383a20ccdd51bdd105e6ea8de8882b36bc6e24007800e36621edcd851b3108666c28d9e840b081410c43d999c233d21ebcce119f50f5611c8cca87a732d46654327996a33420f7c1ef194d05b60b68c82863b31a4641421582da31f20f1cc6918f906d60da83271b6106d6003831d1b35001e10a81b503c6001c6a54215842a361a0dac3d3036a0f6c68643d386fa0f6467b437d86520f5c671432984720f54666423984720f4c65b423983de0ca465441ef83c207bc64941e182da078463f416d839a05b46354033801e00340948063047200ca117c75f047608ba18aca170e19088e51489c4841b125c1be41eb8b6214620bbc17703d5068e0bb8bf503460c5460641cd82ee07341068bf6829f053c11143dd87ba088a209ce691cf5103e7358e78881739a473c44079c963972202ce4b1cb50fe670c820a87ef37d470543f59bee38221f9cdf51c110fc66e68de287df36946dd43ed9b4e36f21f5c1f51b21068668081a087d3340c0d043e799b233b21f2ccd719d90f8e66c8cee87c332bc660400b8016327a101c00b193907ae5fa81cc82ef07ac0bb8bca83d72f1c5f040099d9200220eccec91d99035e06b8c868367035c642400b81ae002c6444185836631b206bc3e103b2080c0f580d7030a30d21f0c1b318e10f7e0d98c6e80133b2c00441539d7e054a111cead04450d167548344829f3a1c0a743dd9d0a053a189ce8306250c6674083128417389c10542099c4a082213ece2304fa0c64717427d84fa38ea193cd97063b08546c141f59aa207d20f8cd4f03e107a66a681e8843335240f14215800e086418e8d47042a356218ec3271acd086618e8d74834334540d041d19a2207420dccd0f0371081668581b4800f0f6c10280071a12086468e4007800e34aa1edccf307b3337c1ebccc907ab32cc1e9cca50653323c0f7cc7b03c305b463341cd9816068a0b6c31502da07bc0f08c2d181207320b6c16d18b1))) (q (q (ReplayFast.packedGroup 6 0xb6c6e445518a8a32b22a7c5451955010616d8dca8067010401941b58a8a0b6c0768d950369153614b8cc48843147409984ae81e3291c524884501ce047407880c90841039e07380eb058115266738cb107a50f5e294808193ea028c523404387ae06e2014c04300520202036c06d051514e642285388a8f3ae450a8eba85b736fc45b8dc0839733540e542d785b60b5c09145459942094c6514427884e290a023c047080206fa2a1c047058915062768e6489ff11f427f453f87b2081229ec0ed069228f411d81510a25081e0768a3b17e212a40f041cd91f22c4447b415d81da073410340ed97862f140ae80ed147514ee1748da085a3083c16883fe839b073409284cf17e114e652389470521045643781148a67029405183a28a6306e46728cf884570c2411542e38a620d820dcc2e303710816171820483a30b8c0e843e985c60fa20d0c2e30341001e1718006836b0b8c0da453195fa0d5a297c17909d514b617b835688a728ec033845288cb33a40e5833f08c914a617b89f705051476285850d02451446645876d1919124e286849289c314e424f8a4289bf129427e449b9b5236ac058849a8973001409343df94421dec1ef44938a16124a25bc0370a2111fe04e811088c72914107826c85730afc15c8a54889b29141b48a7302c510fe3be877f023910f66d482cb1b5510e6522855700ce0d9a18dca39028a1442119ca3f065a075411942e39a0e0b8c68240d78636035c2038c8081af035c64c44079916323463c8aa918ed101636886d7024d092612484b909bd080651e804b062e08021c6c64f017d01de039807707190fe6041807f0719033609182b7014200b601b803b005a033218acc65028628f464a8c9708e231dc0f141b1867a3802035c60b062a06c2034c06b00d228ea1b6ca4310760db21f3c28914fa0a2a1bbc8a906ed0f8e459896d12650ed617b831c8757336c16b8cdc8723291c1c68a7d07210dde4fa831c863f0f9c1f18cdb19ba334c5588cc4819f0eac06783b4863b292c1a98b0106ad0be60ea847e825f04bc17c420b84160be20f4c20b080906e60dc81e8836706cc64c431b81ae326a17cc4e1080d07d62708e5883e307c422681f51b250bbe0f88d8e85d307c46c642099c2e0822172c0ed0d0e28ea171c31b147a0c7c4038a3884d32c0c134423f8b1208fa08ac7210229095645f83f881df39b473780ef06ed00f606e803c835f02940d741ab835206aa0a1c37d063904fe316864d04a900e64a5866b127100d62d58354806300c421f80970b4a16ac451896d006a0be4174803b05c900d65258035008604fc17782e3007628440a14031914600e421f803100760b92216ca1106a90bf625b84b902310b962d285ab149628440a1c9fb0eee0d52018c463006a010c0a185a505d20b8c5258a11114623ec32780311489050e23181430b4a292c28e41439476193a01cc2e505f2118c21e8439007200d4021842d0a521474327810b05fa28ec177814300c62912294c251149514964fa8a4a86b319dc0b5c8110f0605aa17ec8a304a62ab42d485ab1496140c50882c711fe0bf410a84bb06b2093a291c8451485148670a82088a3f16341ab406580ca0e2228ec8a5142223ea28dc0e10221146618582868427252c109451581ca03a408c4411825e1012206c40d08222952289c1e107c20a6c2388c76889f113c19e8a4680d701ac3038a3e806304fc5398142805b00b401882868a2328e404e810e89c7380413ec4e31c2209f2282c9a51cdd09161d28505048908de6458237191904f651d8067027900ee01c8051050d00de01b803b050d12663ac8498889f37e42318dfa82a3007c00e8c07180a059c0a88a39099e28ea0aaca0102a9106e2278208882336a42088daa881b36ac6d4840d148910462088a448387106c0e142ad90de0ab2250ca3f03aa12820a6c14d0db228e2086c10d1471020604081228a1f331419f8ccf19c9081e51c8bdb040d0bc633c82f08a0b251c5214503927a2bac49942b785760ada1aec3ff06b913c651c80d3045101e6274807909e113e60ee800d075a00fc27c44ff807e0e2a0a4c149029601340a341cb99d6072c6628cce8987251c45484c30556047227ec8b312da0d2a27dc24705bd09ce1398a3a898322a426044f982320b341c444f78346118409343778a1229520dfca43037e2ad41bb44f5884624e2276c4e11cad07e651e81c503f112862a9819e84d30aac49a886f04d10e5605182c886bb14ac176839908f612241c7427182260d720d4c1a904e2290a108ca47072229e41ca41418282295a053c8130f4d00ae51f8211148a28fc02f8553053e00ac13540a5814a029a0fcca3d0a6e07e2249c4af0006048a0fcc04903f10b1652183a5058910d62a58a4487f325ec0d343bb80ce28ea1cec175062e0a0a178c951126908460338210834f21b41dd4139834e00bc09c40c1873a03040818126847f292c2c688b306a908ee6458c8d047608fc09141fb8d860bc20ebc1f900ae07ea0c5ca3b03162b8c0eb405985060164143437b94860d941bd43998292052c52a418f82e2063c1cc43df902a10d2035c06b14890e162d585a506a508561c28a44840f04940e684a917dd07be52384a1074506460c88c771472124c5ed8215147e0a6c25981ee825f04bc1fc41c3838604bc103427d825e) (ReplayFast.packedGroup 6 0xd82064c0eb019101f652380a3077a0e4c02c807d005913ce2798a9d09dd177e6fd844f0895177618480470199016e51f833500b5176e51d848d00ce04e20dfc537037d067e0c18025033d08b61168a4a86ff29142ab806706fe10e2232c4650629176652584d3944222cc116c22d162e134a2e8c4251495172e10a8366850b083c12e80a181420a1220fc24706120b9a165c09501320b2c20f4599937a29222bdc097091a22cc281456b98ee28fc51e8c63069215ea0d1c3d5034614fa1a7c787069d15365218a450b960fec0cb449989ae01fa067c0cf0931150e45480388a5f290c29b80170032150a086c09f0219143e2a983a50381008e0118104893f127c293437f957a0dfa032c1cf00c911961be8a3f18f232042e8441d99723354232429b8b4a00d211cc15d06fa32042c78cbb047215ac021404d809a14ba06ac32901a907f60fe8a3c847728ec5f884a909cd08d64b6859880ff322c646823b147a0d2451f823500fd013e5ed8a3914762fc42548204808705741be8c810b1e078c14d850f19620ca4027854d00850c4e189841d1ce516b61d585968a8f290c4dc85228713251c15683c480eb0a7c03a836681a303441c4440984fe0fca0aac9b702a90b3e156893484bb0fec20082ce817f02fc12e43cf8b4a28945248a4b13ea229411642d5870213aa093c48b0a22049a167c2d5059d02c62c085ad081202c42a2853e836f0f3c1e881b6885b0e04091402d856e00b409142b9949627d42a34259949226e437a897d04b108b652587830859059615b8165057101fe116812280e701fc03945d780be0a7a2eac2cd020d174e29f85951bb501ce03984ea8adf09f42b78e0085ab0b6416a81228ba305dc1e5858e871f052c1c745cf9cfa0c62282c7a90f562bfa16dc5051cd90b46034818a813b0b4416d402d813a00b20bbc1430b1e05dc2a745cd828e01cc03d837e8b9701cc03d844c8b9333940e842d78f7e12e416b45b785d216da2e1c15d0b85081e51c8bdb040d171e6db80408b8b14fc19f820487ab08141ea833f0a7d170e0a1858e8b83138429b85238a460daa2dfc845112116f623085bb89ae124a099c49b026610f22ccc64f11f5055e51d8bf102ad151e212831c89ef0b6c1ed853f02a713dc00185448013054c00440d580860cfa060c0d501820a42104ce010411068e0d1831089970bbc6d043b98b3210f21dbc3b9076e06da0abccc5196231dc6328bd902ba078c51c8157147d07160e2854682af132c1e981568b5b36545228d8b0b5a36746bf83410b01075e0eb812289f3301c2028c0482af14fc0d184d709f2301c602831102ae00142a245b9824a078a2dbcda10b6b36dc2a845b39bca105a2d8c57501460a1a0b4cc0702d2301220ece4d0839143e6588cb9064e143a2d7cdf31c0908f6645823d191916b610c855505a336541ed420599620ca429f854d04090b3e16882cf07fd160e107824a89f3319451e853f040a1184249c58319150fc673684931cdd0fa6008800f09f107c61f481f0834306840f843eb87d20faa0ecc1a107d5054e0a981d8808301041f845638082377a2a8c0411bb906ce0d9855081af035c2a841d199fe07422a7cc970a9d0d7629a835c8ac3158451e44ff8ac6291a023c04714850f7e27f8a428777291404b896d07760a7a1bbc68307bd0bce1bb8a4a838f12ec17941878226061a0d6c069035900ce0e380328b2f301c602859702cd029e32780a689cb38146f28df082ab257c0aa420589ca08122d3cce50085106e6f9841a837337946f6404f809e06e22d1c139041d047633886750239167e14d83268b370f4c2a4829a83ff192c13941fd83fe29a40fe4315862a153a2aacdb50aa915ae19f8ce4892312442b5434d8c060d32074cc0702ae3012019c0e90065166609d849a87b30f641024597800a10122c2c311000d07d60fa8e6487b315cc1ec44cb97b231942c2829b000a132a2cacd81148629146ca83410ab908ae197822a8a1f143c14b8ce48b2733f40e845919cda1474737458f992a153a2c5c46b09ed16165ec8a3918ca28f414d80ed08be0c421bdc3fb06f5160e1178c8c8b0336cc2aa457b83c60a6a2bcc9470789136e06984da850b0a1454882868aef0a6c65d457385360f4a2b8cd8b1b3915be6f6856d9b6615ae2aa8dd8881336a42048daa88b311642aa45598a8a001427b45499916323411d81330ab1143e65d8cc50a1e333c2a445699bda138a2b3ccf90371159624885548ac721144fa80d4884339b42108e6e8ac31d5437e8372800f001c0da82db0abf0d046bf455d87b60b6a268c90909a1156e63b855b147d12466ca8a45148636041a084908ab7139c2ad40c9819204722adc29b096603b222ccd95148a362c6ce845884df18b413745598ebe1d8c093454782ea09222a2ccdb05ae33721a2c133024d0b0e4ad82c284ef0d1413b453d8cd625b449d4513914625b401c44cb8a8a14f2076c54501da144a0c8c0ed0a8a064220ac54501da132a16dc2db0829013e0768545009d0fc616d83f084ff0b6c13f416d81da05b2003c0ed0a8a001a1eac0ed0a8a0f52194c0ed0a8a0ca2273c0ed09cd1396076854509c90f86076854507c1078607681e0824b03b4092429b8a8a0a6a11cc54501da08e21eec54507b9002e2a2800b195e330a0a9c54702a509de2a382768aab)) (q (ReplayFast.packedGroup 6 0xe9a269ce051be2131e1bb84bd9b2a367225ac011023112364a8853c8467164c29d4025947e075425a802504650fe629885648287050c2c7854f080e078a03bc3f900ee13aa015ca3b091a28ec5228a3f0bb600aa250c59f0a620c3c14b83c688cb09f41508e008877061403482b518c62fbc5ec83170bdd10be51d8bef099e139a213c58f0796049220ac57307960b8a01fc03f14850fb651f833509410fae2c985f0839b08840e643d383c615ca1e3ccc50ae50b0e1618a46824b04942c7854f080e16e21d3c0691902153c2f68c650b710df651e8c630692170a1bdc15d0aee31941a4855518c5027e1ee809e82db01a40b643779b7215421bacdb90ac501066dc804086b336dc2b142ef85de0fb2193c2ef1b450ba617483ec862b0ba46d141d199ce0742187cce70acd0bfe6698cea836706cc65e400b8366002a06bc0d719790bee06b8cbe85eb035c00540df81be0c9a171c0df07a5057606f8cba828705740a142b582ba0df2092c12502850a062638a4480cb17dc525404380ca010a13ac37b148509be23b8374837b0cd42ba419184a612f2008c3a7002105de1718a4a82d722bc13740a78d96146a04fc31f05ea0682034c12506f900f601e85a51496134c524405b998a0cfc2f34053828a027c088403d807a061406b8cf103b2029c2b58177024a107c5f7403d948a0e94632805306fa035c005803d0322291463181bd18ca291401e83cf148e318c29182ff00a60df406b84150a1e2894034846500b605aa0dec4151495064651f85ed197e0c7c1f5841d039632c465d81bd14420ddc1ac8190837b169452540a7801632fc18f4069801632fc18f83eb083a32c43c1842e80b70ad4631403d80a60df406b800b18c63194522803d19e207642b5831f197e17b40de8247061e0cb418080d905fa143a029ca45007a04945f780690b4a292c18a8a4500d216945258c630a6e14b40928bef02ba2f6c5f8830f18ca014c510816a80a728fc19a850f0aa6128417d84bb00b605e44b68275142222cc2a680a700a60a0218ac315036631dc0928bef01a6318c19a85a90b5614b40ae8bdb17e225b413a851306ea10ec523835f0ab50c5667881d901a615ac19783c680d30724631403d874e171418a85c5074e109c0068cf1002200f40198a3f00d228ec34185fa862b07641be80d70016003418f8cbf062a00442f645c5824a2fbc03183e88ad7331400583e5063e0cfc6588cbc884f0df406b800b001a318c0bb8cbf063e0fac0e580110ad632ea1b4c40306d10ca619485c4821728e40878427021506c620c81b083af28f41b2853703ad181e327896d11e914e66e884190a7109a63f082688c0339b473789ab0a16322c64685e5068a108451e87630aab11c451f43db8aaa36541ed45ff8a7e17f62f285110ab1060640c8705030117ee51d896d02f909be3c3826e89b328e4051847d061613620ffc1ff14750b7e05182de8bef284413183608beb16ac00444a1947e019c25045f19b2a29141f683ef0abe0ba2048c24f012117be0de824288ff051423f405380a629222f6ca3f18ee0d242d842f5883a164a067c0cf05e90dce05a80bd06e51056566850e854f254415340cd882a0f4a029c2f713ee27d452382b7019a014c144458d8b1a177a0c8cbf1147628e42548190878728f42f683c287db0fb46ca8da083c705740f145eb8a6e149a2d8cc810b1d14b6092815d17e20f7e3358bda875b028c14385b10a5901ee52183ad07bd00a6014814700f60e5a1cac0a5072917a6190833114a90906120875d14790e7e3ac839e8bcf334c67445dd81d215622e9c0df07a6174a0beca3b103205f2138c27114910d162888344843f290c06c82cd043e0d7c21d437588fa291c21188a9127109c60898271162e0dd22ebc45506ca0e5a173ca4305ce14dc297837b024510e6522838308710406327896d0201089e1138769147916fe522820f0aae175c263450787f616fa280ca451b2a126c1f7442f94962884459842e80a301441cb40a78f06029a0a4c1490a02141c1cc4047948614dc1d2804681ff03fc1e245bf86ca0de2151c4bb054510a62148a3c8b67007c0108a45074a083c1c0854b0899086e16385270a96291201fc5f10a8d00ae0158a448023037401f8010830728fc0c18a7504350d16245834500fd0a8615080030bbd148e29185a51166292a291c5a514921f9c116432b948614dc024832a89eb290c4a3852282e705cc1cb44c7898e048a239c47309e915d651d817f0c9e0d0a2adc30b049e0c0229cc5b31c0513e6051828307ae15d41ab44bd85ca1f84180441f954a136a19dc95b0bf226e42df421d8676019c10e40d58b120352086ca39028e0434091441582ba156a076c247061612f206fc41501da28f2065c0df01961ea21d1ca47012a02ac11088a507450f8605680ab095213e451d423f947619ac4b682728473107c2ee41b38366322c06b818518ca318c5538c8c81ab08fc525404381aa010a032c3e1047100460088064816302c452243638a72291a0d2c1a513850d4e525836316260d4a140c2811495172e16385ca869f23041a74155900a055216bc7c105ad177e2ef8df882ef05dc18a45e58036005c03f45e38042007403f4429809210a2220c8c10881178617b89f701020e722c6c13b0541156e2ad856a847f163411f83bd962e) (ReplayFast.packedGroup 6 0x68e52189b910760c120a6cb1706a9037e6f684610372104429085410826119427640a98d8a0b2c1cf4043948a16ac72680df039228e42d28a4b0b52290c29c8a3b12a236545f888b3011638346788d7f17b20ad4658815b03b22924311809310da09541b6838705e2140c72f88e718ca37441a3822b1bf6068c0218cc50152055c6f282e9037237b40a6827f0a42138c20b83f30416150472981c306250e1e52588a901160ae21c2c455070d037e2d28a4b148628e452489f712a222cc1c2897b0b5616a40458425087e19c406f803511e213321c2c5a51472290c5248a4b116627dc2d485ab070a022c0bb877d0efe10fc156825511de140a245cbf1019911b629081b98372163a230cde507ed0b8e3df846c840b32c46318cc505c628f42ff8204885b2f645f7842f082902b65ec83d302a232c45ec8c63028632e451e84a1085a02b4245442d99622f646318143197228f451c83d30ace12821d0c15100210dfe00b80190b7d058e52283830742058a11ac8b3142208d209cca451476019c1bf813908590f4e6588c63028632e451e801103c20ca629884d7196212842988461091507462e2860c834732c45f88125197233146678bd9056a035c20e8a3b147217240e881a305c503a66588bf1024a32e46678a3b17b20ca4298830f000a151407482e2868f0c242f74329824a32e45ec8a39199e14c4187843d0c3d01d61dd8075068d056e06b831e816300dc09140ab947e32c415a80d70a4610746628cb9199e28f463b8c6503c602ac6ca853b096636246ce815b0979010e6ca8043198a319451e8bf1147629146588bd902ae02c40a68dda81532fc451d8cc50b1a365429d832907a502365f880a91475022e046808b0cea0cca1e9c0b10bed0ca66588bd90a4632e46628ccf065102be3228272815302a46588bd9147215740da80af02760eac2c24329861e0ca418840b19b1236546ce80b083031e140c041b59962157404c85c5093615140da414d98ee053451f43778b6a0ddc04c85c50a8a14c2188cc7707a628fa058ccb117b228e42c080b1015e03341888151098d06d60a881b4885f2f642178a38896732c42918cb918ee28fc51e8c6503c616f20adc0b10a9a1602054ccb117b2078c2b980a9147105362ae80990b8a02bc2a48545000e301c6028151029a0ee2021ca3f19622fc451e8cc518ee2f6463281e3096628ec2918cb9199e28e42d3804308c2176c2dd4043947e32c46328a3d18ee2f640f1815b0a4632e466785a709ae010a259c5730966056a194ccb117b2148c65c8cc5199e31dc51f8329147116366588bd90a4632e466782b501ae107451c85c903a2068c066454d813202bc2cd43d3947a318c1a483d2865316f427385310347176c2ee40a9834602a4194415b97b228e4312857282b3301c602858d02b2056c22885210c2102ae2e484d70c4d010e6588bd90a4632e46678a39008602ac05684610c15010e65885231972333c63b81e3147e124c2a680428c170c443054043808617742d346278b92074423084930ae50c4e72f84131cc639dc0a78009062609da312c45f05c6153405683108b7732c463b8a3f0b4e16ec02141c58612091c19781c50a2a14f2311ca23116601941318b170c35163607485db0b1918762de861d0b3e12cc00846219cbe104a30fc31105c518762a785bc865332c429f85dd065116f66628ccf0a6216f42504523856a148a30dca4b1166284401a46199496284430c46119cbe03bc3084619914a0d522fac2770be913be1c184ee8c2f12941f144ed85d613b21c6c96d07191856069824287970f2c0a140bf817e184e407881b14ad1436252834a88b70854303445588aa116c52a44659cbe39d473b8e6d1cde121c731850d08c90f966f283e483d30fd42d781e90c251846205861089db13b400443cb879616c20b6c125079605b2307ce530c1d0f961fb8ded08220f94309c40b0a4218461758541001239d4276c31904ed103e276840e8c1f13b4733458f9be6381a1fbcdf107ed0f966f88e0685eb0bd41f243dd87ba0f9218fc2f5063d002e005831e88830f7418f42eb9d4e0baa0a7cea7029d09de753827681bf19c4220401182ba037a006c00d002115ae2b58a4482bb050c0ae43f987f237620b6c16d0b1d166613f83f482830b6c296814101dd149e2cc85268c1b02542c6460b85c6169a304cbdb047512e67368e6f090e14342cb43d9998a0f62245c48b0a2212e22fbcd89097b12f41ba45db980e1b6c602443d99ba1efc66d40998042007c24d4095812a026421e40af815a02bc21e45c5802e006424d44b9897201fa2e1c5e30b2d16de10a837e8a1f28f4631848b0a1d167e2cf854e8aef0f6c6ec44279902109a2bacdd10b690ec62c08374805729141d8802a8ad7132c1bb456789160c42193cd89064d158e2bb859e898f04ec24d4327864e131a2aac3410b6d134e6c48521064e134a2a8c42308ea24f20dfc1bf1485119e662877708cd11962328e5286ef16d422e83768a9f0a5c298427d996212820d8c1b104f9016e02d8cb108390c566c483148a7319ac27e42199b1608620d8c1b10a71141e2838a428a9b0b8c2b98151092514f655283008a5b39b44d48e6e887b10f452183411489126e24d8a448a47050c2f68c6486cf04d41b3451b8692143e2dc857281430af405043a798ee)))) (q (q (ReplayFast.packedGroup 6 0x53e2a0840f029d0a2611c853e829f07140a785f4850b07d420981a7001209dc13fc1cb1c9a11ba13ec5310bfa092a12fc5210a820712005c1b3001509562d1829e8497158c2a783c7061d08e604c85c50a8907ee22881b9067a07ea115c53109a5010e0218a3a844b11146e8421d843215da0acc33d02b1085e362834c806716940194213874a17aa0fdcdd10ad907a66f2804081cb32c407283d280eb025c03a40a98be602a20e7c2b50796148a0e6c3a700d2109a0e5ce770b9d053e73a814e838b39d42e741a79cfa0baa0cfc5c707ed010602083f6832709fc1fb417d8b8e0fca0aec04107e5056e2e383f482b301041fa415782ba072a0aac3db06e904fe1ed8dda817f14b405f4007800e2912072c0e50c39017e02f8a4482730394115412b871a28ea074c415019903960b6837a81bf046c12540cf84ba0a140bd8288815b322c646823d055d017e51f85570802017c0cf8163039d026e22a8396810713ac0418396811b0ffc12540338066176452440338b5600ca021c60502f900ce52280331496010c52489f51c9a152c1d28e7d068228e42d4851317e228ec4a58e0d114a33c4508861905b60c7409f8785097625ec15c8387023a137426480b5017a084c10b853709c228f40aa809b0ac2033c0468cc50f4602b2046c5a9006628e44a580431492292c4fa88a5063a25ec30c8785023a04fc15c84c9016a02f410983a50a9612ec26e853709c228f40aa85131476085c04d80cf06920d046ca8cf117b20ad416d8cb102b60e1c6c081d907de035c6318143083a164c29d85c71c9a39f4706833d1cbe03a42b28d89097a07a46ed808d0b5238340218e4d00660cf41a08a39149236546788bd9056a292c45282db1962056c09f83871b0207641f780d7074a152c4fa831d0976137429b8c63028610742c9853b0b8e144c0748d890aca12f41fa84110a6a252c51d897b0c321e1408e82170b6639f45f88e5f06fe37942a285a101be05642e9408d98ee0232056cd9517b20ad4658815b1b0207641f780d718c6050c20e85930a76171c19e8e5f008628e46f283f30822102c175800904ee0c6473a85410a4211441ac8565015a0f4c0f185db18ee16dc0e640cf947a28e47368e6f044a26ac3ff80ce81370e9451d8a3f07da0cd41bf84390326066407240338086026c0ab81c51bca37446ca8a45068232c45ec82b501ae33c409c83a500660df404f83ef04fe10742c98cb9147a0d2463185a10a9639f414b832f1c9a292452585a91166383472f8a39142205343c3812b149622cc508814d0f0e069c51c412b9b0214ec2da84610822037c6ec85650a62167c0f18c77033a0754033821d0eba16740ac801117e219ac30383e30b9603ec09586230892097c1e141c59492292c45982da82af37446ca8043148a0d046788a39149616a451d85391b022f6415a8bef099e05b417d831f03b20fbc13f866b07c60b1c4b688b3148e11cc09c8e4d1492026c7068e5f1cfa055c5258a4911660b6a0abccb1083a164c29d85b502ae0f4c2b28dd907ca39b47378487135607ec327823e82af091c29b81c9054609d41da82388067152c01981c9038a17ac00a82fc8273026c51f819d148a0fb451f8a4500860d046ca8bd9056a31e41e582fb063e292c2d48e0d1ba233c472f8a3914762fbc21784cf0a720dec6c081cb03b2164c1f7853b04fe16d473e81391496292445982da827339345248cf1045615946ec8de501bd039628a81388137292c50885a9116638346e88cf11cbe010c5ec82b51472292472682db029a32c412980d7148a36541a0827d059639f40728a39149616a450888b3149205343c38a450a9633c46e88e4d04fa0b2c02185b3074a39f41a08d9517b20ad416d8cb101ae38340ab8a39149616a450888b3029a29142a58043074a094c16d8a47061214dc0e4859d0b420a8c178835701360bdc143852904ba07cc22681bf042a022c12a806482af0df402d8467013e164c1f7827f034e318c0218a450682365452588b305b6284472f8d810a7616d40ab8de50202037c0a983f882af331472f80e90aca37646f280de81cb28f463280e5028612cc02d809f0b260fbc6f2856b04fe037c6ec856508b214e40ab41a78116109451c8a4b142222cc0a687850f0e2914021808b137217e4156895100ca15ec0d3883b042a0da444842cb9472292c50888b3029a1e1c51d866b0bf60f8c302842500ca03ec303427d8086292c2d48a11116629240a68a45068236545ec82b505b632c406b82531c9a33146e88cf1147e31e41e5805b08ce32e404f859307de09fc13e8e7d0b3a16840728c6303c60b2c1948a3c8597379451c8a4b116629246ca82db1c9a383472f8bd90ad6118406f84111bb205642b284590a722fc4102427d9472292c6ca8043148a0d045ec82b501ae28fc63c83cb013e0fbc13f8e0d1cbe28ec13e8539061e0b2c2b28dd91cfa379406f40e583aa0d1c07282f085b7292c5088777029902a630180a8817f28ec16d8487017d0c1602f846282db05b429142f1874a152c01982fd0bd50b2e6ca856a84fb31e451f8a391476133c216422b84fa11c41e9414d949605341b040438086094c52482510387292c4598a110b560ef430d40439492169402185d882b337940ac40438b52169452588b3147229240218a3d0346290c2d5808b0c45) (q (ReplayFast.packedGroup 6 0x8c411b85e30bca1694525802b012e25b451d8a45066a034c2a98453027a0fb40338653005e052c0bc8a1100ea0ebc1d9824f0ab616742d08a550afa13ec14380b6805716945258a110066169418581d500d60cd40158191149622cc0a68a48816f0b5c282402b88e228f428883490066040c2d28a4b00d602dc069833511660754015834a816f0cd445981d51422032c18586830d62064420f80b6819716a41a5406b991a322c1138471147a14440648a470066169452588b301d61544081830b0ede0d2451d811705ca1a0c34082f9142208d41978127122a24342d4893d129e184c05b80cb03761e1403581ac822f22cc2d4834a820716942f180331486046c5248601149622cc075840705d632c40d98e5f0b5203d470689330a062f6c0e7841d0386393452588b3148600cc6c0803d01d617942f185df1bca03246e881d508e228f4288840702061f841968cc50ab2045a08dc09712da28ec522833501a6019c2a983a504a9040e18581d5032216a449940eb806603ac5248a430205045e1758cb119e2031c2c98bef05d20734204844704560bea081c5a501ea292c45982c703aa11c451e8a11038617643c280c714762914080896d046a181c093834501b6085407d83fb04da129416840f584a6070a075c0f5149221b443788b301d62c5c2d280c481d721b443780ea81eb169452540eb8b4a0192071c5a10731032601980e30b4a0322071c5a51495032606489f51491032652288a905d6075407180c90b5228441aa8785018e28ec3c383891b0233c4658840703662fbc0e6841d0b2611c46468c8b044e178c2cb80eb0a862f6c1e9809f05de290c7068341149239343008e5f1b2a0df2075c0e303aa25b451d80c7079d031650880c481c722a41298a11029a2922064c78314220d52063c30b0c2903161318354817f28e4051830b032e09d41af83a0817725b4301864f0d8102de459864f01e9029e18580e1014e041a059cc7718ca16e41d38a3f196212cc14b8134811b0c14091408981d60a32042ca45023605142c1406f8236173202ec06f010a022452a404385ca1a0c29e400f85b60ca2003ca451496291c13288a913ea152c0218a470b52001c4a38a4b115204c42d5800f14760f1443684de808708a4521894705920d8c27f804303b60bac12685a91486251c42288a902620c2c25d897b054616ac158821b048a038c08e893d1476031c25382430a7a10940d784f5073605fc05b80bb0c7a26bc08180c50446045c0d240438b560bca007c5ab14960e541648a47128e211427088a913ea0c2c50882f3006a25ec18180c909860ab404580b3036e13d2003c4e11496291c0ed82eb049a09942d488a91c1a33c40078013061632c45218d8100da0e9429b85350a5600f46318e4d030a035c72f82fd031e16ac2d0800701a6107c121853d198a17b419282f3088e10742c982e900860d8429882dd0119010e18a80d306820e945258a4713ea0c2c6ca85b3091e0dec73780ef130e11ec24483fd071e017448581ef0635001e0ed854b074a16842d582eb049a004c00782fd031e397c6588c63030a035c726803d00da292c52382650b5222a47068cf11b9e04c451d8bef024a10742c982e9000e09240cd81131bca080c19e896d0a26129420484cd17b610444a4894100860f4c0b381690b0e01e2021cde505d632c40c280d717de049420e85931476292c19384510a42053c508864f017d001e01e82eb1962061406b8bef024a10742c982e9147616ac1a08a4b148e22a470689f51b9e331450882f3088e00d44bd84a504c6365429d8377000e2fbc0928a3b19620d8413e85310b72337426b8c790f3e1e742df8605012e0d0a003c48f02b215b41bd841105e239b47378601097214844d5850b050a054c19e896d0a26138c0218bdb083231e400342659496291c452826514961e0a132ca4b144205345084229874a076c1518a4713ea22942d28a1114460d5a036ca3d0a6e10a202bc05700d906ee51d864f0376099411443c7948636041a0803d07dd0d860928a3f18ee0d241b043c392a2042a1dec0d308fd0ed606b841d0bce12642d843a189b2120c12784b702450e7e2818551020d0e361668110867f052c23c811085f3091c17c431f97de28ec658824b0a62139c17ac43d0b59080617a831f067e32c406b41f7809628f418b81f7040104d6632813514790e1e0bf88110a7905562b883b10abe05520aec17d08ba05721b4cc7706d228fa0fbcaa103ed00262d5800886ff08742af856c81eb115c07a4203949225ec1014229880a08a21bec53b091e07a2187c681008507a66f283b103f607a4187437b9b9e16d452381590ada0bec19e841a86eb16bc187421b84360b2a1b6c06307d10da651e8c630a3504d629883a1026a14c21a3c489071d04d61258347002102365f88bef026e04d419b83250119072e0e58e5f08dd0d862dc824a86b30b9427e8a3a869b25b4286434787c2124a199ca3b0bf606042524329843208740f48328865f2844080432988da0bea18cc41f14750a762918313074d0a6614e829909610c4e5ed848d17e10c3e29082fb8822053a178c33d0b5d0bae52485a514961ddc0e142a797de318c2dc850f054d0b6e10c8154859722a42bc42b590da1292153cbef147615cc2e180e8823b04741538332855f07a4208856d08da) (ReplayFast.packedGroup 6 0x21a0fcc0a308fa04420f2c8c511a20d520e2c009090e07120cfc3b103f505f60be819f067a15d20f1cdd11bca064a0a1cc63147a050c0f181e483df32c42a282b707b104ce09982a10add014652380a302fe0c741d682f700a101f6082807c83db169c01485728107291c1b283810105058651e831702ea07e2082c1610d3604120f3c5d7148d077e20581de83cb111c13e41df84be00220d3c5b50b4a0aba046ca45074a0232048c0d9002a0242004c0090b4a069a0ebc951059d074e17583a082ef05dc27c8a4a810b047c04241cf839e0c7a08ec11d149502ee40c80ba807705fc01d8a4a8377137c52540f5955a03d20dbc30b0779032607080c9149505760ae8a44835f0b2c5254139842e28ea072c13901c906b62c4851e834b0bac28c416f849a05ba0cbc37f148905560aa8a4481db0bac076412197e204845f7419185d632c406b81b3087631da04fc41d013e0faa0c0cc6306c1039663b8a3f09ce0392004c0090b4a09da035c06b149503160628a4a82ff28445254179846a292a0b5c539149505a60c08a4a82cf185c525415f8586292a0adc16b149505661ca8a4a829709c4525414984de292a0a2c543149504d62f08a4a82630e8c5254127869e292a091c259149502060408a4a82370f5c525411787c6292a086c4c11495040e27e8a4a81d7074c52540e9892e292a071c2ab1495032e1318a4a818325ec52540bf93b2292a05bc785149502be3c38a4a815b22a452540ab92fa292a050cb171495026e4848a49044212bc09d8516810f15b403fcde5067a15a2036ca4308fa0c5c036407d947625b40574075948e0e8405f83650a56026a039c6890cfa0c62038c6770cd60c62037ca3d147e0d2463181850bda31dc1b0824b17e20f7c0f1406d81420b9a016c017003a007c016405d94860e9426a402b82fe204c2ad40298b5600cc52280290056094452588a5009a2922015c5a5149201b402e8029005628fc1a48a3d0392292c4fa83570976152c1098a430b5203242f2802b147e0d24014805d00da322c51e85a90b3a16841758a4b039227d41ab84bb0a96084c5218395061211ac22f82b3080e32c40d98601029a397c2f181331afe002c4a3826919e20764726806f0546079c1458283010e02b40f6849f108a25ec038886f018901c652189470596030419f8a3a80df290c525894704d233c46bf897d12f638341758cb118ca0b1c165811d14762fc41038bdb0952107c0ab80b3198a164c17783150ab203a429f8d95015608642ae815b027e0dd2036c8a30051017650885a51495013612880b7149500ee21283068053291c01980a305d600ac51f8349147a0c2411e8c8d191609042358075007601b42d2802908ea11f424084790862290c0648a45149202dc143854b009a00cc051830905d60a1c16c85a10959013603f822f000a0e04171804d05be01ca026c1c9016e0c2411683870c8e0c04130805d0b420132014ca49005628fc523803b00da169403a8033069228f42f180b700de16a40158a3f00ea291c03685a5016e00a41a48a3d00661674175830905be01cc05180c900e200cc03680c9005628fc03a8a470b4a02dc0148349147a07241758309191607941f3822d052a0c02038c107067e14e451d406f948614dc024806f0066290c024853701460bac184807107920e2a037c2c5148900a6523807500da00ac51f8349147a00cc2ce81c905d6169405b8e4d0c02101c65881b30016028c72f83091ba23234645824108d617946628559142208b42f3814d19e216a43c387850b26383406482ad03e20c0414e85a1088e14c41778029009207946bf828309f20c542be897b001e05a408e86170a7e2f6c2454029855a291c01980a3047a178c1cf811100fa025c4b680ad1476291421a857d028e0524014838100de0e12064c0d306b101f619f8339073d01c62198071073a00dc1c6406d8b4a292a01dc0e30b4a01b45248075142205343c28787045a00cc05b82eb005628fc1a48a3d0612291c01d82df0bca107c51d896d00fa00ac51f8349147a291c2ce823d191a322c120897b084a0324065407d863a0eb417b829500fa010c21184cc81c716945254073869228f42d080ac80db292403a8a11029a1e1c116803b016e00cc175802b147e0d2451e8309148e322c15e80ed075a077c21284db147625b4187403b80ea29245238033014600ac51f8349147a0c2411e8c8d19160904508814d0f0e1e1401d82f70afe15f418e897b084a07242d480c90196007c036802b147e0d2451e85e30bca0d340458a3b01a60432036ca43009201b410f81110b42057c056403b949201d411680b7005628fc1a48a3d191a322c0398a470066028c0158a3f069228f418482eb050e08f46468c8b048200ec16c83930b4212b2039c07f045e191c0158a3f069228f4645830900660bac52380a30506077c23585e5050e0b5c1ce823d191a09042ce80730b421152039c03305d60a1c5238393042211e41ad82cd148a0c041c3854b00ba09840bc8072819700ac51f8349147a08f46468c8b0482179403f85a9148e032c5238a3d03920c2402481d70722168422a40cb94860d340458a3b01c613c2064c5a1095902de1298a11029901d645985a5149501ae1108234805f22cc525402b85d60324523803301460c2c0ea8471147a0d242888c8d1916))) (q (q (ReplayFast.packedGroup 6 0xc2c014817f198a12ec72f854b0422137422684110a6a08541c184d10c0e093c5f8853d0b720d841b48325066e0554247852103d200241f880ef010e00c423d8346807f00cc005800501a600bc185804f10f216a45248159148a00fc0258403016e021406080bf023a043c1db811f01bd021652485ab046d01fe1d281c90a6e16ac03dc2a3046d013e019804b007e002c52283a5000a034c0428a49006602dc05782ad074a00bc185823302b2043c19d8a3d039214dc2d582a30479012e002802f02fe2924119829a807f2a9401981d101a601bc524400b8b5207446788d7f05d632c40258c77001607640d98029007e31940c285b100b6164c1748005067a379451f8a43128e38340178cc51cbe16ac0318d9517e214ec2dc857303da0554247852114920574105803d0012022c03f8bdb009e06d409f403f948600fc437886d0b56032c017817f029a292201fca43000a251c2d58a49007e00f2031c02f078a040c0b482b480a728fc4a3802f02fe0e9c2918bf117b620640ad81450cd60e24359808901c5012e01980d303aa074419a806f149100f6119802f0482024c062401f806629141b683b3094628f40ee806301a2012c0948005003e070c524401f9486251c05b80af01960ab441c825b06d5001601980d30616291c051803d000a051c1e1803d003e21bc43680cb0386292200fc033007a16a42d58a45000a051c069802f127a025c1e2813d1b2a014c6bf8a4900f6007c247407b806600f42d485ab148a00140a380d3005e24f404b83c5027a33141758cb117e20e9c2238dd11b2a074467880531afe31dc03483b50b2614ec1bb80d7013e37941138e0d03f614841058e5f0265012601782eb196233141b483130621007e63b802f02fe053405b822d19e20bac6588029053a0f141258bf10b7207d463281a30239001600d85df1bca37440298d7f013216a405d81c9147a318c0ea8c7703a233c400282eb196206cc0c282210b2601ec228801f0016076428084091c1a14841058cc50bda111c0248d95091e15b46f684e31c9a072a05dc033007a014c00d85df0b5616a40e88cf11c1a379404c8d7f05d63744069802f196205fc6628a491c9a01340a68191018e02dc0578441055a076414e844700b6164c17481931b2a14ec2da84510a42007c00d85911cbe094203dc5b51b2a14ea029c5b300662924029803d079a16a4523847d05d6028c069802f061605fc0a382e1021e16ac026814d00f60142029c033148e11f4051830b01a6014c2d982e080f7022c06080ca807b16a401e406f806600bc18583010b56013201ec033007a291c521847d0616028c06985b305c1012651f81d119e20bac6588cc5030214c40a1806f17e2156405d8bda807b00cc5218d81007a07446788cc505d632c4024844700f606cc17f859305d2374422784d70a62084c1938e0d1c9a10442278dd1038b38346f28451024312440e2407b806607440178c7703aa16ac063804d1491012601981d1005e012463b81d50b56031c0268a48809300cc5218a4701a60c2c01485b103f200cc5238a4306ca11f4051830b005216c40e6818518c6072402485370656044403d83a90242156a0fcc185028e318c02481f88343074467882eb1962002c0d085f0848b00cc1758cb1030a035c662841d0bce049466d8bef04ce031a0e2c5211bda07120efc0330a7e0bd41ea408f811e28ec302825483a3292412241c589c6072a099ce4d149237940fd8521039615040998413038902c602c80b081cb03941bb8227091e10440e881de83cb16940f240518b4a0142035c5a500d500ee2d2803a8193169406440078b4a001a062c5a5018905fe2d2817e840716941018a4a801f169400741e98b4a07a212ac5a50666292a128c5a505f5053e2d2814e823b169408e41af8b4a06ba0ddc5a5037505362d2814c838716940e141798b4a05e2045c5a50116292a0b5c5a502d505a62d281688493169430c41678b4a059a0afc5a502bd056e2d2815a80cb169403241598b4a05620a5c5a5029505262d28148828b16940a242458b4a17620bbc5a502ed08b62d2822c826b169409a41318b4a04c2121c5a506a5049e2d281268483169415c41238b4a048a040c5a50101046e2d2811a822f169408b40358b4a00d211ec5a5063908de2d282f2821b169408641038b4a040a075c5a501d503a62d280e8838f16940e38a4a846b16942e840e38b4a038c0bf830c8197169406540c18b4a0302017c5a5005d02fe2d280be816f169405b40af8b4a02ba056c5a5015902ae2d280aa8143169405042338b4a14920aac48f0a7637940aa81fa845f16540d84087810e291a0fdcde503a107d63048a38837f29146ca822881771b1405d40cf94860e9418b8049019e06fa0e8c1fb03a21142004c1f5082609fc00441938812064c2ef8327075614c2115c4f7036107b6658844703da092c66d8cdd0bca11ac16b4229948636042aa422786ee064a0cfc23306ed0556658824b091e0554144819e8397183c31081cb0011089603480d7083a179c17a816c82870bac6588142840b331465882a70409088e1128dce8303060451e4221998a31dc51f805b0bce162c2d8420597de28ec29f82f5040904de09b8366843f291410783ba84370ee42da4217867a1392109c3270b3108466f2817c840f0cf42cc40879b9e) (ReplayFast.packedGroup 6 0x35fc174803b01020f1408582f70466291c576839f004e00dc02c8dd11c9a38346f285df08120074228804a804300cc2d482e50616007c2d5800514761a0433e8a4900760204335802f00020f1408582eb05ee08cc5238aed073e009c01a80b0800300cc004830b000a28ec00f8a4900860c8c340802f05ca16ac0bf814d0196000433e803b05ee0bac0408059034a08cc523859d0b4219ac163886d1486291423e825d00e9007e01785ab009a2922004c5ab147e007c0198a45001229241d2802f02fe053405780b7198a0bac658800517de0e9c2238a3b147e206463b85a903a233c401481810a62073c66e8bdb0f3e19ac0eb81390ab2072429b804700f6291a00fc0211b9e007c6e84021806600bc0bf8a49029a02bc02680090b5231dc1758cb1000a2fbc1d381d119e201a406b805b0b26068451f8e0d061600845ed808f007a00ec0658a4705ee0204000847d00b200d40e980c9059a06fc248825703c606e472682050a42082c11781ca806b00cc523847d000a28ec1b2817302f1008651f8033000a28ec2d4866b005e193c4b6823f0d3624e200fc5a9000a28ec017817f0c9e05a44b6808f003e240401085a9000a28ec01780fb01fa0f14468823c8043032c25281e51271007e2d48005147600bc46688c9047a03fc06240098b52001451f8a3b148600244a385ab00c500260028bef074e28fc1758cc50b5207446788c77003e31942dc81ed1afe36542478cb100d2035c02d8593062a00a42b981a11c1a3744524802103c6397c7268411006a15b40d381b91cda39bc290850b135608ac00440358b5207446788e0d0b8a025411c8421001f14fc007401f8b56007a010cd7f03a233c40028bef074e002a00fc033000a28ec52185a9147e04546bf8c77198a0bac6588bef074e111c0e88cf100d2035c02d8593034200bc014804904a602dc05780cb07120ab40008a471ba20f14255895117b6073c19381e30042318c1b4801f0372292401985a9000a28ec01783c512a2291c25582eb01460c2c0bf823502ee0eb413d8035019200ca01ac3c3090600dc01a4049805e05fc0a68a48806b16a47068e4d0095008601980a3005e0c2c0bf8a49046a05dc0f981750ba9007e019800517de28ec1758029198a073c0ef821c803b00cc1758cb1198a00145f78a3b044a3654522800b0b2605b429d815107c2086a005cd95148a0bac658800517de01a406b8cc5088e016c0cf4005800a16a470640058b52007c521800b05ee00bc0bf800510de21b4065829a800b00cc00f8a430042291c6e78d7f198a0bac658800507560f740e88cf103b2034c03381910bce164c174830b0a7a0cd400582f7003a0064254802f02fe16ac01a81af00a602dc0578bf1088e14c4193820700922f6c066853f0432065c0dc806a809300cc523810d09921a540af402180660744069830b00ce14f419a8c77003e290c67882eb000a0eac0178cb1198a01fc05b80af055a008429884470a4607345ed8bf112a216ac1e240218066034c002800b003e0bac033830b0146015c521807f016e02bc15680851ba215f40e8853d064a0cdc2bf840d1c9a35fc6628cb107560f7467881d90322179c2c982e9066a0c9c0f18411009200cc0e88cf105d600141d58cc501a6019c0c885e70b26007c6bf800b0616028c02b8a4300fe02dc05782ad010a374418a8019003a29242c88e4d19620f740ec82e90a7a0cd463b82f7004200bc014817b0b560f9c11e803b1cbe0304045800f17b6059c11d81ee8093013c2b681b90a42072c0d880490a7e0272042c0331492028c521830b128e110c0428a3d02f607240fb85c103f902160198a43092a151a03fc00b05ee00bc0bf829a80d73934025ce5f0095019e0bf802f00160bdc129829a80ab373c6e88223086e1272027ccc505d632c451e8c63030a17b422385311b2a123a020cde51cbe01040fd804b8a421644128401f949200cc005801f148e15fc2be800503a229141d2836d05ee034c017830b0a96012c00582f7005e05fc129829a809714f4192833707fe11341c1803f009600cc192857d0afe291419b83ff074a0db4176835d091210ac14f812d0121012e26e84bb0b5608f201fc2fd007e046200fc03303a2012c52283a506da001400f8cf105d60eac09d80d319620c2c662807f147a013c29f831106d22f6c5f8854b00aa14f41278383089a02a40354055948a152c1d2802f02fe116c09b404f800a29140e88cf105d60eac6628cb100fe28f40258c63030a17b422385311b2a31dc0d985e70b26132c2b883dd03e217c400c801d0b22393472f834103d216a4706403f849a076c0c7400b8016292200fca3f07da0cd40ea806700aa09aa005c03300160cf46f28a4503a233c466282eb196200141d583dd003a0064014804b0b2231dc0d985e70b2607c42f8801f014605646e78a43037e102403f821718c606142d884470a6212446f68209041600c672f8e4d029d007e019800505d60c2c07a8058801700cc1758005005e0c2c52380a300b229242d5804c800b16a45528033149207440258d95007e29141e3800b074a360400f8005009e00c415183c1041e0efc0db404f8b5608da025c03301a6075419a806e806300cc6ca81d119e20bac6588a45149201fc631818501ae28f42f6805b0b2614ec63b8e0d06820e9472680d3005e)) (q (ReplayFast.packedGroup 6 0x74420f8a3b12da00040198005148e074420f8a3b000602b4499868101d6001c11a8a48800f00145238a49046d001601980010006074420f8a3b000a0b940708116800b00bc019800103a20bac123830b149214f414a82f9147e107c51d817f075a053405580c1094a032c30285fa800700bc001854b1489000e0018a4310da21bc52480c501420192001c033000237946ca8a4503a20bac6588247061633c420f8a3b17de25b403480d7000611dc242847b08fa05247068a471b9e0b94039807100860cf417c8bdb06420cc41d3809f083a10242c9800508a208a42b583890166048a002c521025e03bc01840038006000401981d1083e292401980010102028c52380a5147625b411e864f024e092405580c104821e8425280b90685000e01980010006397c0e8841f147625b45228341058e091c1858a491c9a001c0028009001614f4154823d01d20a9425d82150961002e019800103a20bac123830b05160a1c5228e4d083e28ec4b6834101ba036417e84dd0a6e002c2ef800d000200cc0708e0d148a36541e38de51b0233c41758cb1083e2fbc03480d718c6049420e85930a7605f420880dd01b20bf40ce819b03020b342478055076207ec090400d801a0854074400d800200cc0e882eb048e0c2c06e80d905fa2914145800b0bbe39340708e0d1b2a37946788cb1083e2fbc03480d709ba14dc6318125083a164c51d896d05ca24e452484e901aa00342908451045209e40bc400d800200cc5228d95078e37941a08d8103a233c41758cb1083e2fbc03480d7083a164c29d817d082200c421080010f4204aa005c0330002037406c82fd032a00fc03084ee801300cc0008a451b2a0f1c15b83810012037406c82fd0531002600080331b0233c41758cb1083e2fbc03480d7056e0cac6318125083a164c29d82bd06160be40c0848f076201042d48e0c800b00cc0008a451b2a0f1c6c082eb048e0c2c17b8233005a06945238dd10b3a164415f82b700da0d94169850703ce0012003c001006629140e88a49083e28ec1638247061621bc436887b10fa032429e8007000200cc0e8830b01920be451f841f147625b425d80ab046a137425281bb03fe0f440534007800e0bdc11981a50002291415d82bd056e0a4c147828100ee020c03c846905ee071c073834c800f00cc00082eb048e0c2c16081ad04860dbc08980f101da0f9c28e82b7051e0b52002c005000200cc63182eb1962107c5f7806901ae37946ca8a45052e33c40708e0d01e603dc6028bdb002207841e981570b92132c07240058bd214f2001c0010066291400280450032005c72f81d105d632c420f8bef00d2035c51d896d1bca3654123830b19e200945248e4d0006000401981d1008a107c51d830b0192056408385a902d5000e1e3852f058a00340058001006629140e880050012052c089841f1476000c2008a49004a011400d8019002e0b1c18583790a5e0b14295800d148e001c1198203030e0b040c68189097602ac10681eb094a06ac1c184f30a12026c25782910a6601f2005cc630a5614d45238dcf000e046c092833d083a10242c98229042e002c05284c50262247c1f88e0d0a420942005c0010066291420080450036107c51d824706160bac145800b01c20b3401c802302c500360008033008a006c00c830b014616a400682e500e2041a006c00100660744051841f147625b41858939020a09cc327400b80660004123830b022214f41988164801300cc0228019002e21f427082c4800b00cc16381a910f61352000c0331b2a00746c085a903a233c41758cb1000a2fbc03480d7148629141d280090aa6002c25d81c118c6049402d85930a76292472f802f0b5605fc0a680af046a39341a083c70002383451d802902f225b408b808f017202d405e8c79031616e406d824b097e123c0f4400b806616ac0178a49009a003c522801d148600240028a3b06160bac11e823705ee0204523805908fa004c01985a1148a0bac00e8a430b3a16ac0178a49009a0c2c11e82f701020a1c12e8237148e11f402c83a5001200342a981d5000207440028a3b002a0364037802b064601d400f8033003a16841758a450b3a16ac0178a49009a08f417b85a9046e291c0e88e0d1c9a36541e38cf11ba236040028bef019e318c092800b03c610446628cb1088e113c26b85310389007e10f84cd0d36193c1a84013896a0d7c02e8051072e112c0bc400f949200cc003800f1ba200040028a3b005e25b426688c902f1003e0198d95003a36042d481d119e200240ea801f097605bc5218a45074a154c0e08c63048a164c29d8113000a2fbc09281991cbe0bac0b08527005e16ac0bf814d015e08d472680130b3a16841e380011c1a32c451d8029198a193c4b68117011e13341b980b9016a02f463c81bd03160d0c1b885b900be060c07c80c3103604242b9824b046205042ac800e803f00cc17580070146393400e8a43005e16ac0bf824d148a00246ca83c71b0216a40e88cf11c1a32c40028bef14760c2c662823d046e05dc17b81351ba205c46318125088e002c0f180350822181c080821502a60234298844f038900762d48005147600042d58102800300cc2d4800514761a0433e8a49000200bc0e882e50616007c2d58021148633c41758cb1198a2fbc3358bdb044a164c034820103e2) (ReplayFast.packedGroup 0 0x16ac2d480010066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008804000008000000000000008000890004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008804000008000000000000008000890004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008804000008000000000000008000890004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 100, 103, 107, 123, 183, 206, 215, 219, 230, 234] 0x44008804000008000000000000008000890004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
