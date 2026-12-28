import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c63867)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644a889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18628c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a453889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb355f2bc)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45a899) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x73066)) (.fork (leaf 0x1622b448831) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda19416825)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb155b2b4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x4e01c)) (.fork (leaf 0x1822c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x10d1e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d45689d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb5563234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1a228448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19626c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45288d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x6a054)) (.fork (leaf 0x1822c456891) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da3446688d)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc738e3)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd219c32863)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44888d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b837) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45a8ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3446784f)) (.fork (leaf 0x10616f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4778e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1da2f45682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2844f897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14624c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004)) (.fork (leaf 0x1101b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1822844e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb255d2b8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1622bc48831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023c440871)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1d239c728e3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61b43582b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xe618c29833) (leaf 0x12781e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d45683d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce38c63867)) (.fork (leaf 0x17626c4581b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb6565234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c53867)) (.fork (leaf 0x10f19b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1de3ac738e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x85)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a626c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5783f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c63897)) (.fork (leaf 0x13224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a839) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d639c71863)) (.fork (leaf 0x1722644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x18622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x79072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1101a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227448821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1e22c457891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x10f1e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224447889) (leaf 0x132834))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb5d64234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744d88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec35863) (leaf 0x120810))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x14227c4d88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x6b056)) (.fork (leaf 0x1e22c456891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744c895) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc35867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x87)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45a89d) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43b869) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb4d62234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20238460881)) (.fork (leaf 0x1622bc56831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x10a16f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778d1)) (.fork (leaf 0x10e1a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1111f5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc29833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb2d5e2ba)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5a034)) (.fork (leaf 0x1e22c457831) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10218428821) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235464859)) (.fork (leaf 0x11218d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac728e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xda19426845)) (.fork (leaf 0x1722dc5a839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6d66234)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3fa065c64501961902157c4d707561332156c147047900de2048b6f080500d601a8037163a2c6459187b10bc21e62153c24715490a9649c8b26854727244e380fc8543356c6b7429f934a2c9a14ec5b50edd0a6e40b8a83046d09a61d28268853310b459a42898d3e281208ecf83023a3e12143ce971d5909fe787811b1e2109de53e8a4a84df3e941374275934a2c9a139c773164109c61d584c284ab09547d7426f84aa3eb2136c9ab164d09ae56d8ad1166d09a626b84ca84cf0c7c5c0832084cb29f452142639ea210547a942619f32137c7cd425f915e2ebc456425792a62cda12acfa9023e3eaa123c8ef048d094e3e785e10c81092e40880fc84932ca44e28180848f23b407e4241916a22dc59b423f95a62b7459b423d87d62e041f64239964e24f45ed8936846f229c5e988a4846b2974118ca7d045f20cc521422d898a2caa115c1010412202c456422987ce0fbc033841101fd087e5908ae30ed508560ab83fe84271a7c37d4211963e22d445b87430e962adc5598b370f121e1c104420b939a273c07e4209917222cc0804203928a080a103c37506b6081617a82f701f5080e4a4810084031a7c4e7867683ff13ac276876e83f3043c08880fe83eb0bb417480fa83e7022407241f18d3a1a7c59084eb165107be16982d501fd07b67e58fda82f705ec70641eb82f6382a0f2c17b1c1107860bd8e06827304e469041df8272347a0edc1391a39076609c8d1a83af04e468c414b8296344a0e6c14b1a21072e0a58d0e8393052c68641c38296342a0acc15919e906f60ac8cf2836f056467841b382b233ba0d1c15919d906860058ce4833b0584646419b82c2322a0ccc1611911062e0b08c86830f04fc635415582aa316a0c2c15518b1056e0ad8c4c82c7056c625413b987a058c09d8c2e8307058c615418196522b7c0bfc817140905f632d865d166d05ee70080011c0505e667b868b19f105de4e889d301f905d66318c6502e716b458f415d8b862c9a0accce9020e33aa0a5cd071a12050e35286a716420564594413d99ee2dac67c41399a2a042c68b41378bde2c8a091ccd519a6329c5b28ca881e732f4079400b8016333c65e81250016057c0b08ccf024631f46468c9f0016058409f8ccf0246334465a8cb7194e32a464d8c8b02e631ea092cc9116c6324a091ccbd18e62d6463a400b82ea04dc0b08c8f02be32040ae8c7102aa31840a58125027204f40a1812300163f647eb8bf08017002c5ff4123824630320a1c143182d04f609e8c24827304e461a4125824a31120a5c14b18a504de0b0815f027e05540ad8ca3194a324c6468c7d18fe31d46368c5b189a05dc09d8137185a30bc6148c1d0142306a0bbcc3d187218ba0bac16102be04fc65c8cbb194e32a40b28c9f191a31fc0b9cc6b18c62d5463241659952329c6488b5f1925058e0b18c190206306a0b1c1371839058664181091909057e09f815d18dd04fe0af8161027e04ec09b8c3f188230e46168c2f1852307404f8c1a82c3056c627415f82aa31720aec15d02b6052c628415d82aa317a0adcc47000631220aacc55020a315a0a5c125027e310a092c139024a30ca09cc13d0272308a09ec143027a30520a1c14302963f5c7ea8bee8297002c5fe41438246302a09fc125027630c2092c139024a308209cc13d0272304a09ec13d027e3f547e98bec827f002c5fd413d8246302209dc125026e307a092c139024a304209cc13902763f4c7e88bea8277002c5fc41398246301a09bc125181e04dc09c8fcf1f9a2f9a09cc00b17e904de0918c02824b049409b8fd11f9e2fa209bc00b17ed04966028123962a3002005cb1117e500260048ba3001504860048ba10015047e0048b9f001504760048b9d0015046e0048b930015001e0048b7d001500160028b47000d042e0028b45000d04260028b43000d000e0028b41000d00060008b3f0005041e0008b3d000504160008b3b0005040e0008b390005040658b8b13166503fe58a8b11166103f65898b17165d03ee5888b15165903de413800681eb208c00340f19036001a071c7eb0005038635a800681bf1acc00340dd8d62001a06dc6af000d036633a800281af19c400140d58bae001a069c5d5000d03462e78006819f173400340cd8b96001a065c5c9000d03262c98002818f164400140c58b0e001a057c583000d02b62be8006815715ec00340a98af2001a053c577000d02962ba80068147150c00140a18a82000a04fc53f00050276003853b0009026e00385390009026600385370009025600385350009024600185310001022e001852b0001021e0018529000102060018527000101fe28f800880fb14040044079872e002203bc275000901d6139800480e709bc002407184da0012037c26b000901b6134800480d70994002406982c60012033c161000901960af800480c704fc00040618276000202ac0ab0009013e0548004809b029c002403f8146001201dc09d000900e603f8000806301f4000402f80ee0012016c075000900ae0398004805301c4002402780de0012012c0310001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf166d28db88787368c6dc43c19b4a36ea1dccd771b19002e0058d688763002c6b343299986070a09dc32902763262194cc95195d06767d9819c83bf3ec40ce41cd9f663eda0decfb11f6d02de05b8d5082eb02dc6a7400b816e002c6a9415582ea34e205bc329037a077c0e680b702aa340a194c1751a790be60ba8d3a833b3ed40ce42559f4e0952130cf9504c10bc67c88328823b3dbc08e42e79eda04720f0cf6b03c109fe7b481e083b73bfc0ed41d99dfa0762136cefb04fe09b4784427f84fe3c5a0e5ce1f0395072670e81c8836738640d9417b9c2a05ea0accde302b1062e6f0818a830b37740c241839bb2060a172cd9505c335fc16fcd6d05bb3564156cd4503af068c69941c399b2058a0d1c1ed055a075c0e18cfb19ae068a156cd231a4907b666081eb992a32aa0aecc2902b90796613815c833b07940ce82df1f8106760ce8fc883cb07b40f282df1f7d07960ce8fc6823b04747c082e11ef1047608e8f8a83c307847bf82e11eed078608e8f8883b7076c1368f0c83b709fc78d41d983b209b478541d984fe3c620e5c1cb03b20b7471641d985ce38ea0e5c2e51c9107260e481cb05ba38aa0e5c2e71c7107261728e46836706cc0e482dd1c5107261738e3683670b94722417b82f606cc16e8e2683670b9c71a417b85ca390a0acc17b036605646f841b385e237fa0c5c1eb031605646f7418b85e237f20c2c1e5030a05646f6418585e237ea0c1c1e1030605646f5418385e237e20bac17503b602dc67f81ca82eb348c694416382c607640e481b319f9058e6918d2682bb062c0ae8175030a058c0c182f88283269c593410596461f3c17e40b195762b0412783ee812f041c1d481450281020e08280b1012e020a121c413055908ee0008243074e08ea004c009160508060838200875f1c540dc8cd519a61964329831102562c621d0c47b00120e24287852282cf042c209814d035a051c0b3439f965613245c884c4873b132c595439b87fe2ca21ccc77116410e5e3a28b1e872b1dbc590439380021fca1c8ca0f1651047e08f8af6871b2814594412182421462074c0e916310e1e3ce8b2286f71e645914377927a2c9a1b9c937164d0dbe49f8b2686d3000411d411b823626c21b3c10702810d5e082808281db03b458c40e581ca2c62073c0e7163103ae0758b188067040c019435588022ca21a9c40916510d462038b28869f10145944197832e2c720c8c191163901ee001807a831b063458e419383262c720cac195163908ce083867683fb07f45904007800e08ca1a5c12115fd0d2649d8b26868f24d45934345955a2caa1a1c00916050d065528b2a867f1e7c591433d95562caa19dcaa716550ce62618b2a864f04142ca41b78f422c8a0ccc7971645056e0048522824b105c20e8b348097012c2ad8b1c816f06dc05b8cdd19be33546698123024a02dc66e8cd319aa194a092cb19022e32f46618cad02b6324405e8c92816f0c9c0cc8cbd024a066465e8339064e02dc0ad8caf192a062c0ae8175030a058c17c8183184e2d2c6144339833232f41938b19195232b405b815a824b329c656812502b502de64880b719250cde3cc8b22831f063c58e428d851a0a4c07d40bf818202fc07d43359aaa1c3c6ab4333875e03ea198ca77065b291c5ea8a3e85f30be461d41998332331a130c2611f3d0ca61308f9c864f0664664417582ea319a0aec15d18ed0c9651f8a43054621942a343159b4e1dfc6d443139d8e252c76443118e3a0704080830b800a03fa0accde702b23792183cdb51b6e369c6d48d9b16f6364a181ce73117639d2180c76b16410bfe3e7879685fb17dc3cb42fb950a11e4594421f840a13320d0cab715662cda0cdc35f170a0d620c3ca7d056a28fa0b2c94712862cda0b0cb210b82087a0afc47f02da114a0acc7d31645052e1c5838d027f1704320413d8d461bea09cca77042503ce2018b288187040c2a3400b827a0bec09c814b02aa34140ac819b030e002c09f815f02c233946698ce7192205940798c93192233546698c6318ca030c3028b1881e731ac63f80f31926335463a862481e7323463d8c8b194232d40798cca830f061c64d81a1024632c20cdc1a10246066c65a8ccd0016339a17dcd231a5904f66a08d3f05f634bc09e8d3085f7055468081cd03be06f66918d2a82ab06f417d8199199a05540cd8cb685f7338c0cc8cc7197a338466a8b6719a506660aa8cb3196205940adc13b192d055609d8187193904ee0cc82fb05fa05540ad82f902750bf60ba8c6885f7057463c42f9986e15cc61c42f19be6001c6fa42e79c5e001471842e59c7a20dc71f426d9e0209b478142e19ee2297c7b942df9f7604847de419d9f8600247e2419b830e32840ce815d02be31f20c3c19b05be05d40c342df82ba31ea0bacc6318ca05d40478b1885bb2c9c71088191c4507ee0fd8b2085b30e8c114415d98e6057463a42d78ef61de410442d5948e2f5c52042d39ea2109c7a942cf96520e9420a8402859729f410982cf10260b2a167c2b511490b2e10980fc818b1bf406d80c50201035606780d50c85036e37d80db0df90b263eb869d0df50b1e2638b2a85871f3c32042c196562b7c4e28aa4857f26f44df80fc857b191406582b98ca2040215bc7ab0f521ebc58c8b1d0092039a15ac843109203f2158c4110826) (ReplayFast.packedGroup 6 0x136e5908d91062a0c1e6cd8db0822f2c64654811680131f6c0044115873601bc1a841138226045409281f885a736dc1838d911b350a667a88f5305a60a620dfcda709b636a20ddc1bb037e2cd20a4c1490d162c72280c4e51e6d13fe5948477073513f6594847706a113ee126831c89f32b8c557431d86462d4c18e41738f960c02047c08f02e510162028b2289ef2af45574393902a0e4a27aca5d14950606541818089df13bc59144058f921012277c7c9080d13b658c87a90f5e2c7402180e689d31ea43d7819083830dc4177846e807f039401f80e6837335546ab81b9038203fa15cc64f057101960c78065032113160a186a301e512ae2b88644891701dc07f42719656135c13843e39e820fac17382551e923d6c13f82f104de131208bc1230386045c65e43cd83ea11ea1c0c5e1036d07960f2848a837b07940de42f987020f8a136c38104d905e60bc82f882f709440bd41b384a206ca0e4c25103910b7612883cc82eb05e40ba415582f2055205bc179016d05760bc815d05b9068e0ae817903450b7e0ae817905be370a130c17902ba09820ebc17902ba075a0e1c17902ba070a091c17902ba048a1dcc00b07710b9e0f282e6823b079408e41e183ca078213fc1e504fd0f9625583e483b30e040ec41db87023bbc0ed44e789563c9a272c4ab1e5111ce2f285e901f9089e4c7834a82b713c4239838f044e143c0ad44e38bca17a40bb40eb8f5603aa270cb2303d61f3c07e85f1033100a60c7802903290bfe17f8b2289bb0c1c6bd8d84857b02642b282bc89b71e4c3c7810089b311447b140eb8f9e1e8a074c0eb169203a226ac07101fd13462b88a831149133e140828501f513365958ae30681132e66a865319a513260ae817903ae0cd415044c384aa0bc413784c4876320bc41a80fc801705e41d884c91a86131c261800a899305d400544c7894a34ba255cf1d077e3c7a0bcccf719f212ac0bc8b1e8957052458e41e594fa3dea0aec15d09562c642ac81e487033bcc778838113222c62262cfb90339130e0aa80b6898311d42294051866a34c201ac051006a00ca243c48708ee290a212c1ad0849045e66a811719a5115e22b8b20897f016c05444b995c62bbc1ce44b794fa2292054c03d0065028605480af0c85027e050809f0c8112d632380a70c8112c65958ae30679118659085b508c112be0808567057912b623b845288ff091423f449594fa15c4452448181fa1a44240447f84ba0da2049c4eb099902160498084819b0334069864286df2b7424a40cf868e11fc1b780cf02010a767a28f5682c71374090413b9642082416b829c824704ec091816289570794025815c894f394c733402781d2009c07244a59aaa06d46ab44a1963a03fc20d8043032d11a645c8468890305dc240449f965203cc5c18350893b3ccc7a2449b9aaa1c746ab44999afa361224bc12d01fd03761ca80dd0601125653c800889270a4414580fa892322a45e688aa891f159c454448d9aaa1c546ab448b96523d0413183eb1e923d6c0de42519c1e094470843819de20e04779440d881e10320b0cda70f1e36a2098cae30b82058406e839482573354669812b026203fa244c23301f9120607e867b0465109e75f8ed4810b02141ab40ad9daa3ba202ec05d084d029605680a50c8511fe593880b06de03dc457420384060d2223ec2090202202c457447b86e20d6a195ca770279077e19580fe837b0b9c13f825505e206f413781de881b103459a44798ef60402238c1430735117622e8b2888df0d7c5c3835a88db36146cd446988d22f342b48a7d115511ae43d8bc910f911a62b48a7d1151119e2b8829a88c31dec1ca445d881a11bc1a844578ef616e41ca44558a92030a0beca5902f9112e59086970ef20e6221fc64f0b6e191a0afc45b02bd10f62de8326886f2c8435185c115d60c0221ac0b9017603ea219c1c7038a1022218ca79068510be58c80430262039a0cbcb1d03222da40cb42fb85f611d4452442d8b6a193c326442b8a9a030a078c16f01f5031645288a901e20312214c3a9074e03ea1dfc9d516560efc4e58b28875b29f451f417382e62c62199c3ad0665087610e82251669109e01e80bb02d600ca134c269165510960a381948847071c0e280fa884309141b4441f84360e1a0a8c15106cd0ef61de83bb01f510760c68b73031d106e0d681b101fd106626b84cc806f00dc5944417963a011c0d88192882b17c41934409852a0a5c07d440796461ea419f4405964617ec0cc4403963203b45a980e688032c6409583ff811a03a21fecea11d790fee7508eb687f339e474743f79c9e398a0c1ce4f1cd105ee0c1817a87eb36b46e143299b02365a188cd811b3909861308d6e85cb34d46a641a38346351a170cd351a8d0b7e16e82e51b5d0b7616e82e11b310b7616e82df1b050b7613082dd1ae10ab60008813115e21643f9426183ae0ab46ae41d78346075c6a441a38386068c69b41ed8e2a06e418841eb96461f3c2fa8796827704ec19441638276330c0b181ed19b5070e09d81c303d6331208ec11d04c10b9e173826087e73d3c7af43eb9e9a3d7a1f2cf2b1e750f8e77681da87c33b1476d43df9d863b6a1eecec51db10f6e7618ed887b33a5c75743d79cde3a121eace711d090f467388e86879b072c72d41599b9e05621e3cdd102b1))) (q (q (ReplayFast.packedGroup 6 0x118c2698379043204822fec04908ca0dd426782a8878b15041e245fb8f5606da196c2a3065917ce18a8d92875f34c41d78b1c8bdf001419044cb994e2c646988b1d197a132c130415182d2054217ecd931b6215742f781be835f1f2c17e4191835e06420e5c1cb1e9117be24d82a08bdb399c2ec413599aa04d466945eb8f9617a605e81988bcf02f40cc412d825a140a1d7c2a104c20ebc6aa45e39b96062a1c3c7ab070d177e6af85b08bbb290c5ef8a3e8bb707b46ab45d99cfa16da085c10b0641175e17082a08bab0a846c345d38f9e14ba2e8c2a10651173e73e85b71d4917363e48512830b371c0c245cb8542361c6cd4191842e06422e4c54101fa030e2b680c2892f049c24b4151838a05422e3c7a9163d171610283588b7b150417f44158b7a10522e1c9c515be13da2dfc14703f10fe61fb83f887271fe41c945bb96562af419d45a9856a16a2138cb2b05d609c2107cda7041e36a227ac83309e908ce34e82328a5322f445340519a8601420d1c69d0a51016640b805880a3068c02843e587d614041f2459f83c2130a2b2ca551066292a028c2a100a209821f2cf491e663d6c7a283e5098510fe38a871d02010af63e7843e85730ae415e8565176a192a057cda71b61029e05380af0df9167602c8b288b1322ac5d688ae85e32c9c40b8b27134a1704575853e84df0bc413742619ad6162413043e38b3e0f8a264cd6b0b1213220f2c59f03c906f62cf81bc87f316741fc43d98b3a0f62143c59d050d05762c48d6b02b9068e2c481a285bf16246b582de83af16240eb41238b12048a150cd6b05410ee66b583b8801735ac0058d771b1d09562cf825484df167c13745b78b3a3a4a2d9cd6b1ae916c66b58d728b5f167474a427794aa26ec41982768b5b26942b3847c8b57082424845a9934a15b445245a78ae612421cecb2b073a2de419c45a595da14fa23cc35b16c20d8a1c6c77908f10d9e0a2836680b32bac1c64041808201622d1c9a5092912be05f8358887f17844d2843f095d130e2cf811d0985063e58e8049163a0514232818e8b430efc151839a8a37146c72f459f964e167c5948fa115da3e8a2cfcfa109e63e8a2cece8905de3a2a169cda105a5166e59589c50689083e3bf820f164105460a2815089bb2c846c98d9f09b9166659584d705d60ce2016c02d01fd0df62808f48808b0df4022459782e203c21fac3f502f5165612784d707dd164e0a2823c808b0114154420d9b4e08346d44591841e35ec6d48d85060d163e58c808d06fa03a22c6c36117120d7a2c5c38b016a0d720e1c38b016a0d8208bc5890386045a2c4cc91017a324a2c3cd871b3615722c2c571134a22c22c1c4f91cd509c626b83ab04e22de41ce458186e202d41af457f907620fc07e41c38386132a11cc14104721704593457d87060dac1ae416f82e205bc102443796421f5c21b457b81fe09341144579963204442b0457796461eac19b4575830a36c46e344c585621312128c14507cd013618d804d06450616128818482f709440bd418b84a2062a1e3c251078d056612881588ac703ec0a28429056208f2060c7cf0df9016606080590065158658c80430805102e0ab840a8abf17843d587a28a5326fc29444999b6a0b4c18a849882c3058458f40db8ae21f3c06d455d9b6635ec194455b8fae1a8c3ba414982922c7a033c06707dd15660a184fe8aaf1e943e2833e8aab293c5368a4a853b3ccc14e45539652121410a4551965613941a0454f89be135c1a242519baa086c6e940b784a202dc2a68d4a816f02dc6b1454d9aaa355c5bb8d42885717a4215454b8a221526175847a896b1f2459143218cb2197c080406d8b8212d2035c06b00da0c822a3c07700e60c820f9cb1901f610d40f945458a7209744524215965213ac10a454382e202ca2a0c5f10bea03f229fcb27068e2f641b9453d9a620b9458e8d5f1ac212946a182e0827b15c409e453b94fa292a12bc94d04ad14e640c8b26871b2ca43518a77071913964788b26827b1f5c09e43e59eae07821e2c7cb03310f061e283c11b4e36a46cf8d9316f636420edc5f10bea05da0d9c1db07c906160c281b282eb05d46b14251816e35920e5c4e51e7107260e482510396397229bc1c91cb113e60e48e5689e72c9c57784f31641086e27c8b1f0f82086c58c44f9963a1ef458f40eb8bc203aa23fc28b05d211fa276c8d709f105fe0bf8b28801329ec00444bf8f5613b21c0cb230f9e0e02212c42516390af604a82bc816702cc25f413182622c8229ac3a708fd0b5622c8a5f05a910562d084148a47016429143278b3216c4193436f93460dba172c17905c90ffe1ff8b188a672b8c19e453186d203ea0eccee903b114be2b886fa896312c4595452d8f920312258c8d7157a12c2292c8d70a4914ae46b8b2a8a531a0c1194527938a2caa1a5cac7069514960bb84f9957a13e21b2c3b3076a03ea09bc38b06c902f605e813716310be617c83e48a4702cc0b580a884c3075c13082a1094a350a273ced104db139c772826c8a431f2c3d1432f9d8e0cbc764451f8042007c0958b19099502b675f80ad03b114761518b288a3739cc5c58e748a331f2419f45178ae222a228ac9c9147d144e591819917760cfa285cb290826053c24f45058b6e2c9a0bfca7502fd03a60748b188a071034094812f0561) (ReplayFast.packedGroup 6 0x1f2419f405584ee015458c8601164501567b184d908b608e449789270a7223a446b88ef17b61394476837109aa163402a8f630a72110c224844d102e202c0358f630892116c594824308860e3c03884ef163d01c658f8b2300e23d8c2268163051e20dc1b8845b0822044c03c814507a60f3c3114079805203fc08483ff018611a42d54071869e0d4c0a181f70f920c02035cb1f1652058c1b8869316461f2c2af8695024e01fc1cd8143025a1dd202ac35b0a96143c28484470882108458f806b1ec6116c58f837100aa2c8c021807107a60f3c18e807900fa06ec0cb866880e313bc014405580e2140c02a808d16460dc42e680e880e3099c046850280d708f40a4814500d601c404480fb0206091c0bb823280e3009c1c3406b9ec6116c11e8147028a2c8c1b886350d362c8c1b88f6308b601c41f784df061e19840358353028607dc3e483008d3703fc04680550b9a03a234cc30d061e0fba31ac2670112023407d80ff020613ec0bb854e8a070ac440b8b28825b1de431a41278a0604b409382b08d2b15841ff82b08d270d3c1a9814303ee05cc59146238d2210222d5c4810201136658e84ef163d13567b1844f09b211ea18fc37101121a44074831f00aa135221dcf63087610e423d42398b5613944748b2311da180458c85eb1ec60dc42c687c903322f6c14782390a96246431181db0d3a08cc1a287750e6e2c7a2d5c8330b45151e53e85aa80d7151c035834e8d230dc4044831a8b5308242c4442b907e10aa256c56f14fa08da110ca750b5104662568b22800f088408c800684b7096c594468f86e2070a345c68b16551a3659588e90d1713c45f084cc81070224041423b84ba08ea12dc25b0aa51a2676083e105f20fac173819d04de09fc343cf5b1e9214040ec82b91dad1a1659185e10aed175e6a18b1d1a5e0cd42eb4289939229dc144453b950616121f3cb2907ce03fa27ec17714ba14ea037c06f09f91a0e04680e88d0305b43404679811203a21bfc6791655058e1bf81628933361426e8da109311a0622d84248323064458e44c384fe130a09bc371026d04c659087cb026119fe6c982de8327064c58e467d849a106a1b5ce4b06d513fe1db84fe837306e419a8b1c80cb065c032802c88c720cc53a84628b4b2c9c40b85a488c7205c4d288a482c7118c0b1467b85d6154208fc1a1023d080e59380dd040519e6275822c87cf0ac412d835280cf019c1f346778cce1ea458f46758f961e8a339c28707b5192621a835a8a6719245de864289e314cc595412f9652055c27e4129825204bc07f43a1886a0d82112c4f1044a0e8208fc11f166d19c63d4833e86bb0e241ae45598a721562337c4eb081519b66c28307030904fe3e5813e8cd72ca40a68413093d12be1c584ae8cd31ea433342fd9af6361417e8b1e8ccf0dec5de833e831736c40c54665877e28fa30dcb2115d6186a31ec4f90c7912b62f084ac8cc701241ba80e68cc32cac570859a8cbb006c00c801d0941196e74083d887f30fd418a8b1e86d7397c18183f886bf0dac1c2835e8cb315c4164862288e7361426d43af88e615da1a4c7ad067d073665e83ae833b07340ce42a586922f3415246418c822c8a329cb210f92192a233c9a508cd134640b89a509a1194622f859180921642061c56f0855026640b8b26812b025404c409f813e030a09bc0b5026d193e29b8e6a8c9b205c30e4083838e020a325cb210d2e1de43254569841211f42b484908b0f2edc13942fd8622161a15ec0db057902be17e80ae814f029c080464b84e62edc225464789b60612190ccd50642334a322cb990671190608b8ca907031eac1c0463f82460b8231ece6b0c773a042d943fb9d620fea31ac321071a159c32146319c9618aa317cec11da918b63e785a30ae2204437d80d90b7914c629185308c57060c18185d889c7138c2bb45db8c4618dc16445af870a10322aecae908610fa610b840c85fb364c59082fd07d2157221fc5db1aa90f1e6aa843f1aad066e102819a83930f1c0e4415982b2072216ec3c705b909560ac82dc839b09540e643d98b5e0f62313c5af1d5516ce2d78ea882eb05d42d940b7816e16ca0c5cdcd031516c66b085b08c470f145914621878a2c8a2dec5bd1645180e2f98b228bf7180c59141af835e2c8a256c5fb164511fe1d1816d08b612b21c3c387164505461da81508243141c09043a7874e11fa306c043022206c4029807a82f718340bd461f8ade1f24195461d934a15c42c280db019608222c0c2eb0b01186e35081728bdf335466985ef02551866175837108dd0dde3e581b6850b2b541bb4173964217040b94041850a01021bbcb37132a0dda30bc16b02d203ea16fc2df02f518565c8858a808305ac02043659b7a061217bc2f7040a0d940a8405980b22ca22f9c7c90331161e2f9858684931a7c12442b99d623aea04cc099057116a640b85a88c1720cc305461386ca0e72307c2a1062118366bd82de8c17205c2d14195963a0f241e78193832a2d240c9453d8a7a16c2303c33f177a0dea2dbce7f0b6d0e1e2f087cb070d181615b833e8c07178417f46018f92144a2ffcb2b02ee16ea0f2c50103c917ce2f98db08b230dd415444d386da0d82113ca590f7e089a1f4c2a1000a16440dc43af85420ebc6ab410b99aa334c085812a86f30fbc5b483e88243)) (q (ReplayFast.packedGroup 6 0x124c45488a505ae14e40908167073603cc134845d0822120c0d4819f000e07e410b85af0219001e20780b50cba0ac40878007166a0e1408640738a46108c10280010a821a7438281b500e614e412e823680e72c742988b270766102c01b848508c5017e28181fd1b52083c3c980530006121402f8493071606ac33782d100ea106a001cb2702c22c6400185710a4620dc2a34003963e083c0e28423040a2c9c4d282590132202c07981bf000601cc1b48837073109664d28571046d014e58f820f041a058429c83cb0846097412c8b27000607e420d80ff134a15c402180530a5201ea1e5c523052220dc2d443b387960f4c0c9439b9402156a134c4eb03ce0e6a0fbc09d03ed018e1758268802300441d28b28802304141d98011001a12f4259806308920bf429e8123197a12bc41b849309a22c9a257c4af08ce2c9a224c833089214f43208b1e889336f40c283b31a622c7458f8641057a2c64224805d09a22c9a224cd4305c20a840f684488a07364c6bd8dbd0cd902be057818487670ecc27fc365163e190429e436586ca108c20a43079a96177a0e7cb211b26073c18344fd99520c8227ac4cf06ea1922279cdbd0bc507460f481d11b260c1e6d3830689b7071c26d836485fb0bf46de818489c7124c34744d981120d5a26ac0210046007426b835289932714198406581ce00fc03244bf9b3e36d225ace5f060617b2247ca7d0a5d0e061c08b2a83ef050c0fb8172815702ac457447382020e342dc877481bb2c843e585c101b90fbe1f78b2a88d308342f7430b841a0c2c0df443d93a605dc123843c889b137c26b823a814f036c05343b181fa0ec406141ed9aae35546d38da9041e1e4c0f644499af636145418db11b36364c09e444396322c7400c801d008601942b04441848601fc21dc0210675058e28481628857269409f40d58ae2035220cc3a5081a0fb2122c2eb0831000e18a81bf1642000c10680fe80d3271c122402d80d200b2212cb230f9619c2210cb230b8e0842027c03b009e07f220ec571134a1f5c2e0864286bb09ec1ae4415963e35ec23943ef93760fba1fdcb27101614fa152c2a5164d0afe53e82be87df2aec11d43e988ae11f215fc2bf0ac90f861b8833a80ff090c03f43af89be135c278436782ee2caa199c0fb06660d9a1ccc8b9091d0e5e59584d7074a0dfa1c9cb2909d60e9428541bd9d4a3b041f082f907d61a1c0de438f94ea28fa1c4c9c514ea28fa1c0cadf06810dde13683fb1da50a6e2b7829a86df1444147813686b72cac32282c686a70e9403fc0ff056201fa09bc2eb026d084e2b88a8304250d2622d824286772c640fc868301fd06b658e8147035a064a197cb2b048e0b02146c1c5038e0a32028c11700a10c862648261163902762798b2915da2c9a04dc09d01360c820bac1751aaa02dc0aa8d311a5e2dd46ab431f8c5a2c8a0efc41303bd0c7618f8b18861f0ebc5914301817a0dda110c08104410bee27f8b2885e719a459142c38cc62c6215ec38116450a9e141865084f30d24591426789c62c8a129c5f3164509262e68b22848b23541c9423d91ae170a11dcb2b068a2f6c19d408385e6020a10cc2790475058e10c8162844f2c842c3839880bb0a4402e42118cce2c8a0f2c2930a85070655b82268293236420a407d80fa3b1a09cc08b01222cac56f82a681af007400c81b881a7008c00f81b881a32c8c3d586668183219c72540a19e5a0792013c21b0f56009a047c557164501c61988b2880d7107458e405180a2175a004c009163d015653e84f48013002458e840716461f3a004c8ed11de015459088e917b613947b18a7d106601c404389d3001202840ad8b1f0902023c0358512811f2c641b88b23016a10ec2c689a504ee0a241c583850ad204242a783a30486077c2bd823d0af204440a4821b01d2122419f808f0dd2084424840a194fa092459440799eae3e342cf406b8f9e2c8a004c571134a0024035892f04a62c8a035c009106629f4035858511660af4591400997b62694004857100e2274c4198a7d00d6015459088e909ca3d8c58c837116461f3c06d80c10aaa17a409c86fb0b1a2c7c59480d7074601e44d2892f1016190c050810101a6034432a865703420e5a03cc2370b0a0bec14781c1058a01e410482390a120cfc08482b1024e12fa038c83314fa01ac47688ef00aa2c8447484e501fa01c42b78f63164610ac13b8b1906e2269405a843b0b1a0e2c1c2838f095a0a6c29c8b290746090c0ef82390886110423d4071934a2c8c3e7854100e224bc30e423996520d4c5b8834e83bf2c6420881f90d2a08641f4406b964601ac28987ce837710242a5406b91da23a447788d71ec62c642728bdb03762c8c1b8816d0f9e17a421d81eb048e041c0358b190f9e17a47b1816d106e0a3c22484090c1609dc27e8b29067e090c10d854f0cba0c7a035c54b06b60cfc1a2850f0a12111c10d84df03be2c7c39e87a90402099c58c8421048a14e41f7823900d5099e32e868116520b0c133857a8587137c10d8b190bd20dc407d81f300862c7c18f87a908490a263e8836e84cf00f401f4239824e1a520efcabb163d06ee4e984e0832f0a3c34741138756057a03fc24d06f101f6764832f03bd01e6287838906c501c62b585f5058501ae1448b2880ab015405e84b50331015659180550436) (ReplayFast.packedGroup 6 0x189a001c5370005064e29b8e6c831313e4001418789f239b20c2cdb3030905d60ba8d88830305d46c5400b82ea002a05bc0b71b1505e605b800a82d70c84188416186420ca20afc3211b0d045e08b82e48247045c0bc40b382460b9204ccb890165008e13e8022802b005404c40cf939e033a04bc169012d01a641d80688197021c11040c3906a030a053c0cb014d05760ed852082b30bcc6de8d3102aa02dc0058d7b1b120f040ac85e30932190429e40178782005a0a9c833075904f62f18158802f005c0ac4135824605e2099cb211b220c5425f40ef821e023407741258f960462086c3a70869042e46b8b2681fb086c10840ad8f9e084a04bc153012d01160ae804481433cb41ee82f9015a0282070c28f0b15033e34f8180816710cc04940a38f92144a006c00d16321782006c00d164e02cc59380a3134902ce476854081470034593881701660d1c06382b5164e205c0598347018e03842fb8a75001a271400780a30a2202f430c40a3914a028c15680fc801b041c070800d017a06ec2fb4095812a033a070ca75138a20cc51f404587f219fa006c00d0026038459380bd02160e242fb80450799042e07080bd106e20f42a440e18a2220cc1c440d7963a05140b482510cfa064a05fc597066502ce56f8b2681570fd416f816108d1026658c84350cf1025605588a480eb139459540738bb216dc28d83f680df2ca412e855280c30a0c288845280a3082c5954045906e0a3c2684023849e11641d18067045207bc022401d817a066200dcd43066a0c1a00bc4990bc500460288328801f29dc525400596560d6c19c8b29077e0eac1c7400387a20f5428d8e6a80032c7c0008cbd024614f417e84cb1a62001459180030f9e0662002cb210a06058410682bd0bde13f2001c00f000232f40918d310a7a0bf458e80111646132c0018005195207341708d430be217d402e83651b7a2c9c0c28415002e154c1518330802f14e412e851d0b39003e0008cbd024634c429e82fd163a004459184cb000a32a40e682e11a860984129883314fa15c466a8cd3026604d404d87cf0be218942fa8629046e145c459820905ae048408586970eea1c1413980e103ce003c04e853913f21684594803709060492007c48910222c9a002c7cf0231000e0008cbd024614f417e8d31002e14440078001197a048c29e82fd16461f3c2658d310006000465e81230a7a2c7417e8b230f9e132c0088d3100362c9c2e08b230f9e3354669865f003a008c00285ef071a1a5c329877516f2079c575806f05f50076593810b003a066c0af401d8ae229f44d2807280370c8408c8ca880072c842818161041a083c2f78003064232a42f08095164d005e6a182e1039a32a415e400f800232f4091853d05fa132c698801b003a04ac1908ca9164617843e787ab036d001e6bd849880072c8418585028003000c5948b1d000e2c6465481170a7a003c58f8d7b1b0a136c0308105016a0e2c00b805d00ea0d942888001066227242704017800e32a408b853d1632018458f82fd00062ca46988d43002e0b8415080d3091a126c59386a3071602d459187cf086e2bac0f181e908e600140fc810d0ae60caa048c8170a7501860018b2908ce2c9a02dc5f10545014e541813c800f001c58f4017963e34c458e853d05c2140c0f682a0800f2c8c3d582108007001c5908dbd030a35ec58f8017002234c458e86410a7a0bf42818d8503da073c15082e11a8629f458f8da91b4e1e4c27582bd0006014c58c4007800e2c7402d817100c1016e00b8007163a2c8c53e87c900c205ac02d4081822e0b82030c0811952045c29e8b230f9236f40c28061002e004427f81990c721054419857114fa12542a2809904d1020658f8b230f921eac19f40619516005c0038d31163a11140308007034a2c8c58e8a8b1a62350c58f86410a7a0b8417e82a103da0204281406189fe05ac6a18b230f9e2c7c320853d05c20bf415081ed0a06016e02d88430311005e58f80170c8214f200bc105000e36f40c28415038e005c03082eb09c5005e58f8b190579001e58f8007022e32a459187ab0bc20cda003c53d16460bf469880071a860b841508b1d163e07b42818a7d0022005c29e82fd1a62001c6a182e105422c7458f81ed035e140a00bc017106e024441b829101ad02461b2828b01ad005e5918017163e07b428187c901020d940cc805b01d618dc2f8863901222c640598187108602fa06bc0d7033e2694593419f8f92123c2b88517092a14b416b8539021216d40ff84c48313066402d8a3f0c72038c24a40bf81c62292040c7c90002016e2ed81988067141c2868b34802f2c7c0f685031646066c0198b270a22000400b87c9016a046458c401781020bd428883590716005a019c19b0a222c7c0f685031aaa003c5918365017e040c59380170982016c0c480328103020404383b11632152200bc7c90ae209d411b880b10220f1c164854101fa10b41938b1905de11ea007c00f002e0d92003c53d000e36f420a818483370a5414b8364808301040cd4075892601742e24073964e202c41988a480bf20cc2b44007963e0af46de81850a7a35ec6c281d1163e088c0ab81c5038e13ac58e8b2314fa004458c805f16321f3c0e281c709d62c7430186370c6618e403981d5016a2c7c1118157038a071c2758b1d106e)))) (q (q (ReplayFast.packedGroup 6 0x1832020c0b500c2119402483750422086c15b806b01f205140204099884a2c82030cb1d084a2c8202dcb29090a0b5a027c1d5049232a2002c005009e2c74030811300b50186002804f163a01741b88b29074a0e9c03084eb02a2108c122814b021a06f40448027042101860708005009e2c7459087cb164e17041c385eb007203f459483a50226135c5908b2906e2026201cc3711066008401c404f8f520842002cb2708ce00142f087ab06f5001600282bb00c20384594815709d613541d2883306e22c9c21085a305fe14e405e821501e6069c0d280fd009e1282002c0e10576001428880d716520e9426b8371164e17ac07e809881af2c9c4d28b2901c20e9441984d706e202d453e8517045e22ec306844080c301840028b21164e144407082bb16520e9426b83710bd603f404cc41d14fa1004217822f00fd01865908b270b821f2c07082bb10660dc405a80210071012e1cc827280732ca426a83a509ae03f42bc833b08820ac40a6816714be1dfc24381ff06a1001606882bb16520e9426b82eb000a2c8401c809908fd00e60028b2110662ca41d284d705d60e74003c2ff03b60eb2002c0e116520e9415d84d509ae0bac59384b909de001423f809900c211441a480070f96115c06e85c106e2269422d88330bd6092c07e85670b5a01940808a35112e012c07a8372800b2ca41758005074a135c1ce88330f960c1c0cc85f103f9001e22d8371004207e406b801508110016654812309de34c408b80b702663d8c0708b270bd6152400287cb1066066418385f103f900160bc80b707822ca441984d705d63b7400280390002001c72581c90312065215dcb1d0f520842135c7a9042109763d48210846f18540e1422b850e0f72113c217058507a616282bb06c10386070883305f901be59483bb00dd06f659484eb090a01741758151072606f41d2814b07ce12ec04241bf88ca09aa08ccd31022e1f2408c8ca8827f150433a40e1964e038428883ee826f0e6423e40e181c22c9c1d583ee81c304dc0f480e1164e205c53a813f0ae1038659383ef165204dc07084eb08fe068e2198244829701740df413f934a08da09bcb1d0ced024e17b809281c32c9c070851107dd03865908b27034603840a5899d027e15c2070c28f06e2038409b868c83472c9c0d18571102e269453a82368347068c11385f10bea0afa113cb27164210ac2b841a38ae22c9c1f7825d164e2c841b880b5034608ac41b8b29076e2694329854714fa1dec2dc8237044e07fc2ac428195120d0a12ec7c9164108ae23c854905de1a2a0d1c57116422c9c11581990bf2068a115c7c91641052e59383ef06e21f2c1478b2705d615241b180bd0ae2052a052cb210b822694230813b04560294235424b964210ac2f880bd134a170429987cb08c204ec11588ad014a197c40885c901d2041c04481ba8407394c25a8ea4837f2ca41de806f01f5068e4cc81a3080a092c0df413f8bee04fa0f4cb2702260fba0a7c27b09a500e61408b1d08ca093c1b68b2b05d62c7426b83a50b32053c1648039099e185c0a2820307e1062e5908d91062a062a0decb2b074e108c1cb41958606397c2c1865b1e82098c7968f8f1ca612d40d481bd06263ac405040bf96560bac12e404f809e0ffa049c3a3163a05b40ab8423012602fc0f481948617392c72f83030c79082e3e5841e83ab075c0ea41a98336082c0d44307810e022c31040218042007c00c8b19016a0f8202dc33105fe07ac02d42fd94fa1772154c9d313a20f12069cd9b02be034c2ea4203882e0ac208acb29067a0e8c04e811482172c840858ae3040509f67258631030606a2003c0b7000e13ca139c0dd07d107be6548b1903ae192c2f741e9810a106a069c0d30bdd018623b83b702da0182039c0731d4907366a581e882ff364c13940df9652205c53a839101be05fa0d5c05d05ed044e14785110225019e0c981aa808f135c232824f06da09f4164827b00ce07bc0e6804705510bee53a832c85eb17640d442e5886a1862170cb2b09ae184a16fc2ef05da07d41d7842904a10b5e33583e685a335ec24c42c9849e135c026420d9ca60832139c5d504e50ad62ea860e841b064c10641bd9d3a06f2156ca750a290a861da825084fb093c26b8322829f093c26b831a81e72ca420983a5029e13ac079422f94be08ba13ac6850f9e32a42038d31022d09c6288827084e7366c0c2426b849e0aa2134cb230bee0bfa0d6cb1d08b606b2130c1331afa12620c3ce53030d097626b839c84b320bc59388110b45088e72a818284432ca41aa8b99069d01b63e5806c82c305842e8851f087d029e2b880a70955018622f80608427196c105819e841f02e41e6401b822e006c69841ab830618ac0d58ea5041d06de6a181b6841f3d04344420d8c7606ac105c51b1ccd07f60bb83ac822f045c2ef85b10a9a02020c2cd7b163e15d40c283151b2617420f4c5df098e02ca0f3c2470701078e0d0826b068907562e884c702c103de5948475047103d607a80f710f9074659389a50a7d073e04085d0839b1654033848a8317366c0c541bf908a12da059c0b30bbe16c42a6863e836f04d46a585b1003634c431f41b58246049465440178772005a09ec179016e0f04099813c835f05e405b83c109ba04f20d5ce830b6506a67418626833f3a0c1ec419b9d02) (q (ReplayFast.packedGroup 6 0xc61d6816d08b608940b181ad0af602342b887cf051229f404785e9048203a445881270a7203da004c009000a2cac59388d70b76076c17f4009800a2cac00481db05fd00260268009008620cc0d883ad02da116c2748210801303440028b2b0012076c17f40099d3a00c41818e5f1c9636f4654812302f2001459582f300c602dc1e0825507ae0a1c698804d01c220cc2528b2904c63d040038f8d1dba3cb4593844d075a05b422d83a3035a00cc2bd807d197a147c758815f03ae0f6c16982f90bc60c2c75f8ed503b214041f283e304da002476884cd00723aea018c0d1000a2ca40268031000a2cac41983ad03b60bfa018c0e1049e20cc5938283054e11fc45d8031147615c424840318a1e0e8c0b1824f08ca0dc4226804b00620b64093834d0b1d01361358b1c80972cac11d82d5016100e60bf820280672ca41d1834906e2116c23b8157016a2cac010844106760ac426f844d022a08e44e98539048e26942564031849e113416a804d0451001e0028b2b164e2c8457187cb0b820e54003859b138a04e430d8733027d001e593800516422cac57185c10f960e540038b2b00121334278873302b9001e593800516422cac57185c10f960e546bd8307009604c43bf80e116520bcc58e81670bde34c4092803304c605cc0a184b11d3a3e3476e8f2d0062017459380e1074e093c13d846500d616441598006806300c401080b500ba2ca42428371038607a4155860d01fe0ac41268039069d00c67258cbd0061012e5958ae305de19ec27881db0e7210f201cc3bf085211343484033800a20cc5938b2116562b8c3e589a502e61bc4025403196420c546c8813502f20f0c05980b709320b746c2818b03120a1c6de804f0c8e0fd47298066800f093c23282df029d00160198005000e14440188b270292097458e805d1066269453a881705f617d42b68325116100ce01c800708422c7401981ab00ba05440028b27047a015c01c8421163a00cc0a8828b05c9015e10782e0806f26942d24033800e119c5934031964e05240658a750659001e01c8b2902ae0e94275845d000a001c24f806f04b6103c1798b1d024205440d5805d029610d4211808500b6106c02b8043006213ac1d28b27013e0e7c1e483cf031a086c1084031806e1434093807b05b600cc10e821703f617ec018403788462c740a884eb074a087c1e483cf01fa0632018c03101d9001e00380bd05fd001e72f8eb100722ca427580e104c60e947a08b27000a0c4c01b80610a223d8c6de826b1a620554003826b00c203841ba8b1d08ca14342838b29074a165409382b70421001e419830300c602dc26e81af0bc60f5c003806c80c734c408b85fb19510186210803900c620cc003806080c72c7459484eb074a04bc23f8297052a1044049406196520e9405f40379d6200e459484eb01c2098c1d28f41164e001418980610a22109413a8f631b7a06d404f80b705a205e41e085e30392018c419837500c200e45948b270a1a141c4d284eb074a181c15b8127006e14e424a40639c9606240364061964e2ca41d28039000a027c05f4039964200e4178800480831eb452c834a807729f42c2403996421f2c2f3803b01c22ca41d28b27000a0c4c7a0826300823ac45908063084a14447b1809f1b7a06d413a80b70266178c09e8e4b031201b433580611f1e34c41c385c10f960c546c88edd1e5a135c26a839f025600046bd8e530326084c1ed82f907d6130c7ad8f490a02076476a8ebf04fa0fd40278039197901b67c78e4b1dba3cb472f83030b06196c1ed82f907d6130c7ad8f490a02076476a8ebf033612d426b8e5300020e7a01dcb2100c62c9c1c380e1165201842e087cb03fe12a43bf809702ce01b402e8b9116520dc41d384d501f600540448357007603fc013833e80db2c845948b270b821f2c0ff877d013a115c06e8005070e01040708061134a20cc0e883fb0862012c0808a6b112e01b401c40638082392c0708b2900c22c845938005013202d405e83011b7a04940da87a9023202dc09e81330bc6062404f8f8f00c61ea46988cbd1d62392c59484a5164e2c842e087cb062a36441898edd013a07fc052877f0226059c6bd8f6303de36142e8864707ea394c31881830326067c0d480a0814b2c842e087cb134a20cc0e8842b112e012a04cc0990c31027e15484ec81332ca45938005013220cc59389a516421f2c04e8a7d009502660318833134a2c842e087cb0292149408585f50ada1152036c833134a2c842e080a502fa190a035c0b9060210d430b821b0f52063a020cb2900c22c8459380e1008201ac590842480d701ac5c8850d070e086403680b9017a10d430b820b031d01b6594848504f60dd41d2812106c20e0c04f82c5006e07dc110406b80ba09ec232804906ea0484036805d08ca012405c8301043601ac0a28205043213d2036c35d08de081c2be8169028a025c0c884a308310106594806101c211941ba83a502422c9c59089a5008214341c384d7049e20cc2ca82a1024e00542fe88bb14fa145a020cb21000a2c9c0a487cb0b82269402080990a4a2ca41ba80d7134a2c842e087cb013a07fc1fd812d071a01b405e860481af2ca4031409f824e089c20640998bea212404f404181c20264594806108ca0dd41d28b21016a0494020850d09ae165422081df05c6) (ReplayFast.packedGroup 6 0x405380e1017600f408182691dba350c286809f1e5a36f41b88e9d002e000407080bb007a023404e8b1f00e2135c1758371106603bc132823514be006c072840300ee16fc0164017997a0bfc2fd85f1036e028465480e5080602fc6bd8b291e82005c24c826309d6049c2f18b211b220de418a84ef08da093c18685751a62392c76380030022083407a80d2803709240688b21021a2ca2000cb1f057a03f40468dbd013a2c7c00280611af632a400d84990bc6005c11a80010006038405d803d00e2135c175837101ca00fc201802514be08c2012c02d05fe038401e80bb08060dc40728d311952040c046809d16462c7c002807104d23b746a1850d09ae027c7968dbd05d63a740a38b69060601dc03281b9025607e407f8129092e009465e802b053217c402281bf017e03ac7258f4104460032016c3ed031a01dc016409d811a135c1758833013a2c8408583bf0759017e08584b90896115c02f409d9066023426b82eb164603841b887cb013a001458f409d80a603cc53e857116520e94593810b097226940828b1f08ae04ec296803b08de202c05e80b50139023659182ff0202054a02ec1b300b901ce00280dc80c70384002807280b7001418f4041930e010202bc05700b6018a033c0cb16310036033800d011903de07d8b18816f03dc07040b3822e02ca008c011016d008e01180e0812b0a5c04a4035852600d2057c0af01c104861b780e0823f099c595411d83822caa04fc12101c101761be83eb00ba027c02bc057033901866bd8b1f000a350c0ba405780c2003402b402f805e2caa069c00d01a5016e006805a80bb003402e411989922caa019c00d006500260048b2a822b00341cb411385122caa087c20116550436006837e821700341ce410784ee2caa080c1db1655039e0d08b2a81bf00341cf40d7801a0b1a06ac247165503364e88b2a81532acc59540a7801a08b2018c9d316550036018800d02a500c659181db05fd00360068b2101c2144405480bd00621864134403181c200c458f409d8f9e029a006c09d16522c8c00682fe81532c8c3e48198813b144404e828f076e02a422d84c102de05c406f40a9963a0bcc58f409d81c200c458f403582e200d203bc4fb00ee1a6204ac171017602a2041cb2b005e0d0202ccb2b005e0d12002c00501c100be5718b26805700ac0178402800f34c40038b1c800b001459140319646001453e8833164e0964144808f013a2c8c13b83ab164e02d40188269016a2c9c0418095020100c659087c900b200c4277833f163a086c22d80e6813b1f3c18f84e1091e168c23389a50ae2036c051851704f215540a181f10a72033406a88b5047e0b3c08f4095813a13ac06b408384d202d44198b270a2216040418101028206ec2758107012a2ca2080c3ab0a22068c2a440fb816a039e2bc824309ae039a07cc177011e08fc27b40e780420d4a06fc4eb055e0a3429a842281a708ac31782f903b20fac1be805d013e015c0ce40af964600146a18d31197a18fc0db8b1d1b7a364c0574029963a03ec0a280290ac5032e07280e706320c5c0938378815729f416682c508e2174a04ac81715be2a0c14d82470129019e31d8066800f15d406580070ae901ce6c980111642350c06f80aa800f01cc069800680cf01ac2e7806d00cd03de088810f00fd03766a1801101b902be05980ae81a7026c21f40119a8618fc008809b02c102ce059848d0b9502ce65e80b301a503d61fa806e81330a7404c400b8302002a050c0ed030101ce15a818480cf0be40ec806680df088c039406786fa01bc033809f014103ce53e80da811b0bd42e7806b00da0232035ceb100d5023617c81d906fa01bc02d809f011903b60db81350399018e7ad806280b73d6c02d409f9eb6027a075ce55032501767b1805c80cf3d8c033406b833e01aa00fc5d91d4d006600c801e80f7072403d40979346025a061c0c3165620cc0e08267051203ac11d808f0aaa204455981a10482265412f40eb8f560cdc2f2848081c32c6458f82bc81bf07b41fa40dd87ea07b40bd40d79652271406f40d190660eb415689c7061d033e1fe837680db0ae403640cb8a3e001a038c3bf17360e9403840bf85460cc205bcd43016d02e641982fc816f2c746978335039d01e67ad807880b32ca44e280588037048c00d40b18302137203cc06f00f102965958ae3048e0d02051c9a5026d0286030819c813f3d8c13f40999eb6078204bc7cd0ab9024e53e805e800b0014134401f803e10ea046c05703390216184830504a101ee72f830307ad01be28083f280db3b0476b406b9d7e0f7a005c00b0781019e7c682e680c73e3408e40619f1a09ba02ecf8f05cd016e7c7811c80af3e3c137404f83c62caa026c1e7165500de01b8b26809709d4591401588b608ba009c013002900e608c8b22806709c4595403181462c8a003c00702d500260678b28800f045c0af4005964e00145958007138a04e456f859b04221cf410085bc800f03ac004800716520e9c1358b1d00ba010c01880fd0cb900c61b8816901fa07ca003c0d1000a2cac593800711ae16ec0ed82fe800f0014595800703b60bfa003c00516562c9c11d8ab3156e038422682f300122c741b88b29000e2694419803106e20174594848502ae2e541d48429021a07d418e81e902ce0d540ee81d309b1))) (q (q (ReplayFast.packedGroup 5 0x4659380db012200dc2828208801f038408c8b1f001208dc1b8400d800a2c7a005c00b000a2c7a005cb230c3e2c7c5938097000201041298231017e293c59388170192031c0478165050a0a92004c0090036144a004c017005a054c654800b001a2c9c1d18008801b20cc591801714fa00b45258a5902a600ac59081070022005404780e1020a0dc40078b2702260024226823b016e02a400982410b4e0082005c29f1cbe36f40028d43002e2c8c025802b0162178c0168055015e193c17f85f103d61f3c2b88cbd106629f45258a591a621554005807b1b26041c79681051dba004418185170596031445a80c110ce2ca47a0809b094e098c01282f500d60dac17c801f00da07640068b27019e3a7429580f9165500b600b8031019a1382010c021016a0dc40ad8095005a0ba40fa8563010a0444074402d816a0dc423d835f0812077c2c9402b802e2c8c12981011646005c28c87c904f2041407085eb005e29f4047883306e2054c04180590aa202a439e858d04660504140824111522c9c2b780d4800f32f40028d431a6202046de80af062a001a012cdbd1af601ca007c01714fa20cc016800f002e2c8c012819900560402007cb27001320cc5918b290a4e003c52c8555011e044c0048817009e0cbc4ca84ac805b111c332402b8022005c0128b23000a179c19f821b080e144c53e8107002a090c4198153089e110c593844d0af6042407980a2804b2c8c3e7401b96461f4400b808f106603842bb811f023a18243088555164e08ec00d80c31645006e05480e70482265408d82570125005e00b883300360eb200bc01700662c840028052802f2c9c5918b29076e29f40198b210f92144417589a509ae017a008c2f3163900361f581cb020e015c79680988003000411a8b1c800302e4008808d164602740008b210a32086c124800d00e203dc52f823080232ca419889c7139216f2006cdbd163e000459084ef007234c40aa813d000a350c0c082610bc60924654808104a60c545918d9104d23b7479680e11d3a02cc0f585f10aea02fc0018b291e82098c0068b1f000a02740468b2300022c840f582530be202fc59482631e8236f46a184ef0072060413085e31a62055409e83151b2203841248ca9010202cc2ba8003197a01c41348edd1e5a0bac74e80471c96061c106801707ea35ec008400d9cbe20cc181826514fa0eb432c864f001a038c25380c10b11005e74e806f044601b403581d900b90006000808d16460bac00b802505fe17c405f8b29022a0e9c2114025963e20cc1d6801b94fa016c5934017810e022c2de400181fa023426b82eb013a2c8c58f800500e2) (ReplayFast.packedGroup 4 0x12401f80228027392c106842703b20df4012849d09ce3aec037806304660082008cb1f003e2c9a005cb23163e2c9c3e781990bea17c400882110036002c39e80168017002c0264005800a2c7a000c10501c202d4593802f00020dc40cb82ed05d20a3c2c58013089e10e40188b1f05e61a140158b1d1652079407e8019005100c600f8b1e805f2c9c58f800d801a05240f5800b0bfd00b676e8104801f002c007402b80160b02012c00b00f1008600580a4803f002c1f7401b801608ea00bc00b021d005600581008027002c03a401180160142006c52b0017002c05e82fe8017004c58f80051646002c59483a500120414006800105d603841b8846f0a1a141c11a80b904622c7452f84d7074e01fc02180151642045400884eb038a02ac1d0401596461464124821b00cd004e13480130242002458f40138a2203845918b1f001218642b880bd164e10ac0198b20802307140e38b1f09260022007c0010a5616ec0a481eb06cd00365938109163e00143e7883301e6123c1d6820901b200ec40885bc80172c7c591800100162c9c0a48069001a1f3c53b800f0a8215fc326400f96460034056400b96460414007811900162c8458f800905220a2c2118013020a003c41b800d14ee0004008401380260ed45cb8071040a035a009c0df09ad)) (q (ReplayFast.packedGroup 2 0x84458e821b08b60d2403e8027006a110c04480f080032c7c5918b270002003474e4001805a2c7c6de8d7b00c200146a18b23000232f407684990bc62c9c007800b16520af465487cf02b23ac41318f4100223cb417982ff003a07ac1088b1d1a62001c10d80030ce60be400a801b089a1cf400980e106e2) (ReplayFast.packedGroup 1 0xb1f001203840058b29164e2c7c59187cf001e0e8c15e800106e20e9c0018b27003e2c7a001c2f3003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000a000000484008000000000000020086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000a000000484008000000000000020086000000410000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000a000000484008000000000000020086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 101, 159, 170, 175, 178, 205, 207, 235, 250] 0x40008000000a000000484008000000000000020086000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
