import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x85)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8569236)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc758e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1161a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c668cb)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e18d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5d03a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x116a2b)) (.fork (leaf 0x11518f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10d19b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a433829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb255d2b8)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10614b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6565234)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1111a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x87)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1111f5)) (.fork (leaf 0x15629451883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11218d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc56831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d80a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f88e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1161ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16a2744a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1141dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc3d802fe)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc05792f0)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13225c4a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11b806)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758730c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e434859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235462855)) (.fork (leaf 0xe618c29833) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374668cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x111195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d639c71863)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10f18d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4d62234)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f80e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x10815f) (leaf 0xb2d5e2ba)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758723e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722844c889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba344668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x114a27)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x110a1f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11318d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11d88a)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23344684d)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5d64234)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc658523e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11a804)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11218f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc4581300)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xee19c23827) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1762744d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422644b889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x106a0b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9a62188b210855099e2e989208407080c56a426595a21e6437a877884c7244c48780ee84c32c7c0de425f83fa28da12ec8f715ad096e4c8898f01d5094668b8d2c849f258c490424b8b561ce2121cb5d0c8108e656b8a73115a1fa447e8b6511ed07d63f68a2303e908c61dc8218845f23f45b388fa845b2b2c0e08b21037508ae79280fd1e4d082e56b87ed14e6082a114c36d168a0da2113ce4f1cc903ee75d80fb1d7908867a38220844b2d1c2694223877e133207fc0ff1ea1088607f8f4e8413082456a421d92da2b5a10dca6f14ce2b9210cc4e109a9083e5498a6f0f422aca106c5cf0b09082e0fe88f284130c8459b8322840b3bcc21e8ef484073cec2758f3c81ff3d2c07f8f4c83fb22bc0fe41ff8df21bdc07541f983f22b1a0fec8ad01d507060e08aca83f721c44398ae483f318345b4860a816b02d407741f787f62cdc1fe41c382ba11fc0e141f590ca2e4443141f381fe141a0f8c5bb15ad07be2678ad883db03bc0da87df10d507960428ad483bb0fdc1ff8059087203b20d7c287035d033647980cd11f1076e53b873283ab057421341d395ae1fa447941bb83762b2a0e8c867171a21aa0e7ca55063906de4ca899701d506d643a886f01dd06ce1c2836b03630c2c18680e8835f09fc07441ad89ea13dc39c41ab86060bfc074419d958e0e3c04080d682530a04094419b958e0e3c04280d683330c2418380e8832f0b7417180ec83233db47be4127824e37120c7c1271b8506360938dc08317049c6df4189824e36f2082c10519b9061e0828cda830b041466c4183820a335a0c0c10519a904360868cce82ff04346664173821a332a0b8c10d199105be0868cc682230444658416d822232ba0b5c111195905a60888caa82cf04446544165801632820b1c11b1891058608d8c4682bf046c622414f8236310a0a6c095184d045608a8c16828b045460a4117822e302208fc117180d042e5fc811f02162faa0a0c11f17cd04fe562868a827b2b042d0412b9582153a094c37d06d5049e6dc80011b7504960db8aca8247020403d411d9332266c075402f95a60abc01782b68233307c61081138b3a2b32088cca501ea329a086ccc3198a0426344815f1595041e6598b1d1969041666880f919a5040e2ef8ad0812f32446478c63162e3192005c00b191631e2005c123012e046c625810f187a04646168115183a041c0828109021a0444081800b1ef63de45d6400b80162eea081c103179104460888bd2821b04345f0410982122fc2082c1051801041e0898c0e812f046c0878095022a045c62f8c61189e312461c8c3b186230a460b8c09023a042c0838be917d62f945ec809717ad04765fc8bf50239048e08d810f012a31d463b8c6318ca048462d8c491876309c60f8b07184104866328c63189a2c44627411f823e2f540788bd6823f041c5ec411d8c462b2208dcc3f01ee3102087c095023230aa04ac11b023a043c085810717f62ff45fa8be917d62f945ec809517ad047608b8c0a8237045460c41198232045c0898c0c8233045460d41179806000c6024115982203cc6094113820a043c5ff4105821204145f74109821a04245ef410d822204345e841118222044c7bc8f771755044e0058bb88223040c5e3410f820a042c5f64105821204145ee4109821a04245e7410d821a043c7bb8f751751043e0058bb6821b040c5e2410b820a041c5ed4105821204145e641098212042c7ba8f73174d042e0058bb48213040c5e14107820a2f2c08381091ee23dbc5d1410980162ec2083c103177d041608281071ee63dc45d2410780162eca082cbc102072b0c5de400b957e2eba004c00916b2002a080c00916ae002a07fc00916aa002a07ec00916a6002a07dc0091696002a003c0091662002a002c00515ea001a07cc00515e6001a07bc00515e2001a001c00515de001a000c00115da000a07ac00115d6000a079c00115d2000a078c00115ce000a077cac515822b82076cac3157e2b7a075cac1158a2b72074cabf15862b6a073caab00150396515800a81c725d400540d392e6002a068c7fb000d033e3fb8006819b1fcc00340cb8f62002a064c69f000d031e34c8006818b1a5c00340c38d2a001a05bc667000502d62e48006815b171c00340ab8b86001a054c5bf000d029e2de80068147160c00140a18af6001a04fc575000d02762b98006813714fc00140998a7a000a04bc5390005025629b80028127001c29880048123001c2958004811f000c2948000811b000c29380008117000c2928000810f000c291800080ff000c290800080f3000c28f800080ef146c004407584ea0012039c273000901c6138800480df09bc002406d84da0012035c26b000901a6134800480cf099c002406584ca0012031c26300090186114800880bf089c004405d82e6001202dc171000901660b6800480af059c0024055827e0002028c13d0001013e050800480970274002404981320012023c077000101160398000808701c4000403980d60012019c069000900be032800480570184002402980be0012013c05d0009009602d8004804700ac00040218052000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0x49a1bbcd8b024d0dd66b08d7486db357c6ba43699ac235da1afcd351a91002e0058d2486b3002c691435598fe05ba085c355021631521aacc5118d5058e7aa8162830f3d4c0b1417f9eaa3d620b6cf531eb1045608a8d0c82830454685400b822a002c6874117828233ca08ac35502da061c0bf8117022a32fa1aac14119ed0d4e0a08cf482c73d5c0b140ff9e9203fa101cf3704050b9679982e483e33c3c0f843519e1a07c20c7cf0b031d0876784818e831b3ab40c6418b9d56062a07dcea901f6087475a40fb81f63b0216cce1905870aa470241859baa06120c1cdd3030505ce6e88172858337340b842a983120b041618dcb0552376a161c2c31bd10b061608df6824f366c09341699b3205a20a7cd97029d0b166c9814483130d3c0c482c51b220b646d042c5858a36ba1a7cd7b0617359c164cd51057f34ec15dcd2b05573454150cd010303059c676416f992a047a0b3c29d054206040b78cb71926059a150c2ab19c10a7663e822b98a2319a08ccbe5023106465f1811882c706440b182bb1ec5058e0b18f6a8323064411582bb1ec108ae0b18f6883e307c479182bf1e3107c61158f2c831f063c79082bf1e2d063e1158f2a831b063410e8eb8831b03ec762418b8316087475b418b81f63b0a0c2c18503160aa46f1418b858637c20c2c2c11bfd060e0c18185055237820c2c2c31bdd060e1608dfc82e705cc0c182a91bbd060e1618dec82e70b046fd417182e205cc1548ddc82e70b0c6f54171858237e2093c12702e20b646d44171858a36da0b4c18f02d20b646d34169858a36d20a7c18d029e0b646d2414f858a36ca0a2c18b028a0b646d14145858a36c20a0c141030a045c65d817282830aac672411f823e060c0b881691971047e1558ce28233053c0f88119028a047c0a082c8853725a456b42978e821d143a38743053a1f84077855d10ce0a5c15041db949e29540ed83fe828703d41de8147028508f6185829a83ef10ec0fb4233800208f41dd8232841f259c56440098012083a1a6c48100120e74287851c82eb03e421d8153038a05240ba40f795b2134c5a484ce819b033456b40a581ee02921a5c4cb15b10d2626a8ad8868f1c4c566431d863a2b521a2c0010f750d0e07e8a2c868300143ff41018202145a06dc0db158d0cfe3078ac6867b1de4568433b91ea2b5a09fc109027d0ce600082328663211c569432581ea050a18dc31b15a90c7e18f8ad486430c8456a4323864a2b52157c32315a901ee079807a81ab035456340df81be2b1a06bc0d7158d036606c8ac681bb037456340f1855e2b4a016c0f1005906f60de8aca855b0ab456941b983722b2a15bc2b715a50ad615a8ad285630ac4569432782022ab218cc84315a50c5e47c8ad6862b23cc56b4313947e2b62188c00915650c3e51b8ad886131c4456642fd94822b6217dca3d15b10be651c8ad885eb133456c42f38c7a2b22178c0f30b090bbe31b8ac885db18fc56442eb8c722b220b5c0090a39057e21f844315c5045e0b5815f1932326c04b82eb02be326404b8c8f1922326c3268c7b18fe31a408b8c4d0206313a175cac718f231fc6348117189a02cc627415f82be31e2174ce7f04c63a02173cacb02a207140e041c392c6200c4354039807200a40e142c985922fda0afc15f1905080e1018f4085cb080c79f41198232308a0f8c1f118650b8e6b187491ac90b6e4af8ac880d72b4c157806b05610b666cf81111b390b5e6b88d631aca2cba16ace2b10ee38b2159c2b315a50b3e0ae842e83b7091c56a41bf8aca2b220b2c1bf159505865258a4715c905362c9858d15aa2b1c1c080d6824316dc0ed411b890a05ec22e411195a21e8c564410f87422b24086c5b70c6d041e1988ad4820b1aec35e80ea812b2b3438c8b710e29002e08382cf020a043408a8cc1022205840a6800b012a043c08d8ca1194604840b28c4f189a32446478c1f184202e42f98ac682cb309c61d8165189e32446188619159105966248c37188e31746388c79190d05360a68c5702ca025c636416182ca025c0b08c711912002c65142cf855633a2083ccfb19f20b3c0838cea859f045465e817f030e05b61558ce6822b05b4167815f191204540b08c72859f327c0af8c8318f1057e08a8c6f18da048408bc10b18a50456085814d18b1042e0af82cf05aa045408b82c902150b5608c8c24859f07c461a42c995922fcc2b28bf4858b36ac0038dac858737940028de6858337cc1608df3050a37d2160cad3101237d210ecac91d5e087475842bf9e2209ac78942bb9eba04047af41639eca00247b34161829a31740b181f1021e30e20a6c161057604640a642bb83e230da08ccc1f184204640f28ac68557337c35f8ad085532b5c6eb87ef1bb10a9e1db81dc83e330bc0f88c30854b138c51784d485471d143a181b48543220c572429d90c621b42ae829701de21ec572429b8b1a164c5638ad509c20e0411f831c852f21e414b42998e2e2b3214bc87f01dd0a463878acc85170bf417a80ec850f2df44fa427f89a22b6213dcad914e6263451b4275930a261c0754273900a0e1456942718f021e14563803d01b109be3098ac684db205440d80ea81cf10e421d80ec8197038c06580e715c902a61ea83d301d10176564863b015218da02bc05700ba10b2135c471140a2b4a0fbc14903ed)) (q (ReplayFast.packedGroup 6 0xc8c582831e83cb1e64399411383ca044a274c46909d113ae3748acc89d300f40d044e580b210aa271c7e9068913665278a428493092418e44d58bce2b22269c97f14e6290a266c97f099913463bf87850345133e0a4843b080104a62888128899b29cc0fe8a428997385c71a8e3705aa380c18540d98bc61082024c0d7009203620e7c247039d128e03a80ec84472b64270822289073b8c1d1835101fe04647758efb043a0b941108a9d0945119e04b8c7888932b2c0a981c503790e7607c80ee829709342418344822f052c67f8acb19d6073408b8d071a35046608c846687230464224435387220e7207dc39101f50b060a58352828b116c16040418296116c02081451c4105ce22d81728307116c0c1437988b60de20a0c14b02810e860a58116822b052c08a41718296116c0208170869f01040a5845b069d0b0e0a5804105850a860a5804105410626020814b08b60624723416f829601040b74167829601040b340978296010404b4181829601040c08d5886bf002c1af435182320d420f8c11903e1063e08c818e843b046410e419183220e821cfc191073d062e1c8818a831b0e44750818c8993064476644c783223b3a262c947064d09361268ad482b7056c19240dd81ba2bdc06d406d80da03b2261c27d050603a225ecad90dea29dc18744b995aa0e0410444b79922193464744b595a22ddc13244b385be0b8457144ad92b62482255c15d02c902ae08c8eed01560e9c0f8821d095303fc17282210945129e39a8b810e65120e400880701d511862898ad915362b42225c9fd13e90d663bf8acc8017052c1ac800b039a33f2005c1410015064676383d11d91052e659814b1969046678e844b09290106020811909062b1c2a5819080832b4c0c880410231116e2308ad487233a94751845b07222b1a251cf5b02c5122e245847f13e9127e4b18ac8893b2a644c18a42893729dc5418348805b00c40164499958e0e3409d80da813f0bcc04f82ee867f2d7c19f44418b56110224bc47f08b9125650f8aca827b2b343a1813c85332b343a186710531124e4f889ed061d123e2478acb02ba21ac43681bf09160492248c23f0919123e50f856310c5123612c833887232b544a4839115a500d601a802c889f2b4c0da844f01dd121653a8410811313d426b407b811201ea125cad714ee16dc18a40ab840a3bea053c0ab014e0baa0f9c44709ce07ca08fc4e90201042e0da82a30495025e0858097023d120e0c8803f023100ae06d802b01ad073668881cd1a25120607683d3006e100a23ec42b167210ba23dcd391a810d0e1a18ae4818b1ce4062873288ef122c5654475851e0a24074447390ce2e2c43444718aba219a233cee3040a0e8c7758efb089111866e3824d1b91117e073842c88b73a8c1ca8ea4888f10dc223412194ee16dc09080c50e71115e3a0845688231d0c20844599922323c098813701d905ae243816a88af1d1c572407d9cee3a2a03dc07d00f511567458e9a8143014c1f0409d814202741754453836a03bc3ef886c88a30e041b5444f8f960c62226c7ed143221b2083c10701d9112e78d848b1e3911261a8821d01fe0b940b68221030d111e21a8ae2888b1f943e289850689110e3a280ee83eb0dbc59f836a819b158c0fa40b595ae2b242db8317019a02d417944418e8a1ce221fc43508f210ba21ec7450b5e1ce2214c0c9018e1cea211c465023510862d982f0883f13ac56a441b83ce07a40924419815e02c4074424984922b5220bca1113ee27d220ac0af01620f52209c1d903ae0a4a208c6810e75103650e831088132844203c9f913e910165638037026e0362201c1a3163606a2035c06b07fb0f4c0d143fb827604e457143bd877a0eec07443d1933a0f4456c434781de06d43f0886c827b19c41a3408595aa021409e43f38f8a0d121f8c5ab0e8a0fbe39e8b750e710216042811382262b1a1f5c11106790986565826103750fa610b821f15c50f8e11d833887c300c40588179005908c61188ad887bf07640eb80e887b708fc19c43d98f2a1dec19e43d7842a0cf20abc15706490f561e783cd01d1067e0cf8b2503410f4e0e281c901d90f2e569824708de03c21e1c4e109ad0f0601d81c903490ed62f082f0872b0e5456a429385260a5407443b39312262c07543b18d422b4206fcac701be2c1406c43af958e04c41d6c08301b50eae72c8e748753396473743559c62391a1a7c1451c350c2e7038e1a858b381c71042c1858a0b0216ccd691af90b266b48d82858706046a942bf9a7a354a15dcd3d1ab105be0b78d2c855733bc68442a999de340a0c4c17105b238ca0b8c145058638720a2c2a9028a05c40c48dce85530aa47044145855605141a78d9485570aac1858d7e85570a841648d6a8543060415f8d548303060415d8d3e830305bc1558d2e82df059c1508d1882cf059c0c08d04824703cc00781990245059e0b7816719e10836457858d01e61bbc2d9820c853b289c2ab422b950a168a101caa70d19042e0858354823f042c63f811f053a325a0b7c10b02de08ac64041f183e2080a1a8c35104050e9e7788f00874b3bc477f43a39dde3bfa1d0ced11dc10e7e7688ede873b3a7c0c6439b9cfa3a421ccce7d1d1d0e2e73d8e8e870f393c73343839c4e38f21bfce291c790dee7148e3e86f3061470941279b12) (q (ReplayFast.packedGroup 6 0x2b62293c57d15a114764028578893f1474568414b811a023c0a543bb876e05ec2328496845316445684157878e055a080c5090201008e2938ad08043008414d8023093e08a2144c3bb0511169e34281e48a033244647850108b11416180838103e90ce6282852683cb16dc0f2425384a60ce22d1c1d703b2130a2d0c17902ee03a20d0cd6d0341167e18084dc8b3b39a4739459b89c2066419244438fda110a2ccc2850649099e54c880f12be099a2cbca7f0b6e1e9434384a68b2726fc4de84a6834b069c57b81a4822f045c2b2437586ea15922c0c9fd0d761af429d85808b2317443cc857c8b1f382c2c3458d85c635b22c5c385057105c65658cff039a05c226ec37d06e1131607d818d02310ffe5458a010f1e131201ac4c300690fe61ff8b1b07f10e261b48482820311b426e8389042604022b4c03d08de0e1426182b88a4f2dfc19e451d96fe15f2280c0050a39055e0bb8156838f011406b40ab886a13e405541a3838e068a172ce2b1c5a149c172425199d62b2c67f81cd04a1132e2b485010995161e70f85768b0b324409d8c8e8b072a6c17f8983100a112a2c0c2750ae904ce099812e8aff36140b4457d8dba1e0419e457b9a3615922bcc1350aa115de71a856884a30aa4128457596fe27d2298cb7f0ae10846402821086ab09446a142bf84a20afa185c30b0a620d5210dc21b1485053e6c0814e8ae708740d442b7856e2b4a2b8c97d08950ade15b8afd056915be13589f4842325f450c8b7f0895068e10881a282af075c0ab456d80a20fda2b5c6711375156e18583548aa32b4c1c280f0888709b4221422395b20c04111454f9592259c2db82f2831f0e8c27c818e862325ac188454b837e07020c7ceeb1dae3bec773818f035114fe2ad80ee869f0d3c1aa448390d22d7443642e590fa03ba110c2e5044104662a881850231059e2a5853f02cd116e2a884828157154405543918aa20e421aac54f06a901062a5853f08b601021c3c54f070d089e2a78226869f14fc2a5834e858714fc2a582c2854314fc2a582a082df14fc2a5816e812f14fc04b42518a9609420c0c54b0a7e06021afc54b06bd002e2a5800b1a6a352a07fc55101fd08862a882208ad3153c72545678a9634ca2b2c54b1a61157e2a78e4c8ab71f841a38b5d10d1090e12182f28953259c2ae84528887259c2b08862864b2b641a48b2d05e90b263a184428313051c19241718a96153c29f817106aa155c0c441a98aa207c425441a18592053a02dc03d028e11bc0d04033809e00cc038405980b601640d4455995a611bc15645578a02385a2a8cf4308ee3d122a7ce4115aa0c1472142d79aba0b5a2a6c6b902fa2b2a0abc14702ad152e69384c71a51152656c84e106020bd22a3c4f91dd50b66409881901d5051616c81448a8b091c27083fe8a872b1c041838f01b91506075848d0689119e233853f989a02cc62744c7898e2b4229ec4911c45088e27083bf04462cb41a4453b901a204407545398dca1b9c07545378b6e23fa15ecad3048e0f2c15e82ac8a6b38ac1458e2c8a67053c6b68d808a6338ac1ce8e2c85fb0bf418743f5829210ec1fa452f828e0fda025c31d00960c8a0a7c45b029d051622d814482d3116c0b4437788b60dda093c45b024d05c622d8170869f116c1a7418988b6062217ecb8305f914b64c68a1913e914ae26d84df0395037e563803701bd10ce0ae84328a53229c187447b9ae20b5c171847a8a4f38ac4438e2c89cb01641ff41d585fe28640ea415582aa1392292c48903a9116e6c782151b19045622d81150a46341a08ac1151a3d148e6888d1319fe2cac67e45218a22147e18084508a3b194432b80ee8a37174456440678b6e027a031c06300ce0aba037c07500de0aba12ac2550671075627a81d4898f1bac566439f8bc2179407541cb8396071c571402f95a60df4123802e86eb33ac1558d1b1a3a073467e82a883a72b5c45681d286d31fbc56b418f9df2063a0c8c37506d2358c6b28d5b165e35320c6c18d032105ce0c6839e829f053c0b941418282347a22dc1151a4106462638190830b131c76e41838306116c0c28e148a33060c70844918306383a0c5ce9d031511de56b8a8285ff289423b4215959a1e4410a8ac685130a2417f8490888b203422243d987b22b4210cc98d15b2264c10c42cf89ea0b3a091c00d024509de1e6827681b322a406c439d90fa0a2c443839c8a2f1b842c485a705e1145637385a50b120ed2155c2c105550eb61d68ac68a0f208440f80ea85f729dc17d44c981520ce2117c22f15ad10d674d818a878b11ac21a83fe850b0f141e380e882072b341428308816702cc0818ac686a70d4c1cf416782ce05bc12881cd19f912de25b8ad481f7132474b80fa896f39fc19b8e808033006c00c8459158e12dc56445058f322b2222ac4550315140e16a8ad28a0338ac5a18e2c89ff201413589f4888f1ce45b98736852310ec0aa847c81bb0374563428597020a4209ac28510122b4a097c447025e04d4073407180e203b2213cd4d05c6355c6b64069884e01a421744fd813e031405a448d914a22a40754307915216d41784277860e08ec13b848c85af35cc16b8d4d1aad0ace11d82b885632b4c1598b33056113e62638eda864f1e0c503832689ef2b54122831e89e3256c18a44ef8dea29dc521431f95aa) (ReplayFast.packedGroup 6 0x169c24645bd95920e7c2de80ea8c6b130c319c38506d518c66bc857e8c5f061c6bc814e8c5b1e6c22b46078036007400b84e10c0d18ae2708ad9159a1b8c4c685288c532b443cc80228c4f356c6b8462193a2274c572461d94da29f406545879c2e0b542c345d59432205c2ba4571901e15c22e9c151038a18720e8c55d03a10ad612682b4815b2b242db8799015910c654d85d2815b185c4af80ad086103163cc85b70189094e45485d4846f08dc129461f84d617fc078431194f61e8450b83108c27184c56c45f38be63a020a5c9950fce052a2a5c16105f104764cd811d03fa1082294c41f09c20be2098c13101060352273cad3071e00f41e5431b95aa139c199831a8a1711bc5694185886a03ec0c68184874b34dc15d846704a101261b3804882db3bac1d2816c896b33fc0a0836f1a8e0b5c6a184b504a110be56c842f15ae11dc294444f8ca2195c227411f8a16047a29fcac912ce043202ecac90bce258c02e43c386020f0a030c13900c2152c147410b87e21044085853e8c3b2b2c0b28b030381186e3558ad08c33263c40f89f48c2f2b242db895f0f32179c179461581d61f942a046139306184a12ec25d15ad000e1748003020d0ece1d98ad889df07f4277422588ee29dc11243b38766184e52782f88c2310f4229460f83ee04ba306c41f09c20bea0d7c469035e177a0e8c87503a111c643a84708c17153417f8b7d009917d656c84e1077207ba0ffcad703fe29dc27e43a989ea0ee414843919cba39e41cd8353074617d41c842f587523a2213fcad905ea09fa303c3b9025f03b4073812e818304240ae8732817702ec060831c8c0b1ba43c083ea89c72664271811c8013288400445a5837e158c2244021837e0084431400992de0022255cacb08fe12aa2c4c149038a0692178c5890b4a0bc22efc17b092d16ee3c08ad0828305046888115074233ac5948d1288872b1c56a8381129504ae563803f025501b60368ac683032614082416f82de06020dbc08d036d0dde4538376867302cc19c407980f2110a271c079020901360268aca8193260427140c7818e0322086c10d159116be14085ba86971acc56843138d662b420adc3cf03ae056a112cad9044a0d2a17ccad906262e6417c411f8426047a176c5af0e750a3e1768ac881430a3c05043ff94960ffa24ec7a70939041e0838e7e84bf021c0478ad914e6097a203ca0f080d00ae10a87810055135626a83ea8437058410d42a58bbe0a922b9c57315a5180e07c82e88863027c077442d88622c8c21645218526148206fc12d01bd0eb61df8422832b2b4445788ad020904ce4b38ac8825f09141fc41079d0212dc083412d825e04cc09680e681bf037c1d680e6832706540c980d680db2b541c080810c020374190804f00d901be03780630859180656a838101020c7212ac23704a9110e50c84428b931724568402782ca009c09245d98bb206e659281b88bf717ec56c45ff93fa00f456945fd95b22a7c45385fb85f62e7425e44c9899203a22fcc2570a4917de73c839b06a60e8c1a880ff044208742facefb1dd613e421a859d8b3a3a322f9c90d12222b92271c7c509c5139627280ec846b08d412a41818302053a1acc11306b20c2226cc6e909b117c63598ad08bdf119429745cf810203722c6c06901d90e4e527839289a705845214393914e134a19ecad10ef61e4c19e41ef83de2b6208fc393023d0dbe1608acb19fe341c2eb429b9a82357423d41a78536257c1b7406b84d6280c0d34049958e2b4c01e804900d5060623382c11a0e15ec6a181810b1a2b320b6cefb043a05b22adcacb02ca01a41e941218f3204820f8c24507a506a6700855a82db07c40d482210b9e05b218bcad712be0c5a2f6cad91532229c13d45eb900a28642f442679262229c133404d8392013413045e98fda259c43145e388de178c569411f88da047a2f1c80504d6119429641859dc606120f7c4f503dd1396073825708610fde27283f68bb304442ec45df95062b5a214ca7b0621032606485af08510dae20c836a85db0bb45b682ea85f72b6437a82fa8bb70da4125434d89f6087c1a645d982121b2c09245d7839a15ea2eac5b3062910ee0df82ee886713d4219410d8f3204320dbc1b709c5054e0a9843b08f9174e4c184ee830f34dc6a081871599173e2898a9b15b105a66b681688b4f29fc2d345cd933204122d4c4910b51172e4fe88050ae917262e8849e8b8f0da43c185c583f6120a2e1c0150026005c24045c19c720e1a2d5c14505c62b32161cacd058616aa2dfc2d51c0516ae17181448ab7385c16a855a862f16dc18b41638b561cf207fc0ff02c5097618b8b8b04b9029604180a48b7b16c417740cd92ce03322ddc4690b1700f42c5424f8bce093a1a3c1b5068e15740e8418b9d0e062a2dcc5191c4516be5b3873c830f0aec2c6416d82da061a213c427029d0bd65a882f483670f840d945ad812e0aa22d4ce230b3738e42b343a99cd20ea22c8cc9107f6323a2b9ce010819157e73c8e8a893b29f4188440d858a0b542bb43a794fa10321bbca77093906160c28eeb040a3bec1d3857283070ddc0c14127824e060a1bcc37706f105fe093837881ff03fc0bf416d81fe05b21c3c55f070d15f62af8e628acf157c73041418282159a08ac1150acd05a66c381688acb34742b245798b36)))) (q (q (ReplayFast.packedGroup 6 0x2040f843ab9c160d121cacad5048e13840fc804b01c10e4652784cc868b115c25042ad9a6e0afa125ce5507210926213858e84830f1c297422387c20f7a0fccad5048e138419141f195aa091c270831c837310742128124836f3cc40038f2e82db2b2c0be822c829711a41be82b2826f0ec4675809a8253144411140f19cee0e647458353086a05b2077c4f309da2b8a055c247057101ce76982f5075603ec7468ed7015501966bc8acb039a045c1aa83a5070d007623285888037006c00e85cb0aea2b4c13585ff04820e3c156828b00e60194436842b0fda2b5a06dc64d026e2b1a047c4e10649021e089860901b5008609680dc803f2b5c4b3824a8013111c0048ad3077e0a04231851102f6125a004cad506022004564801f077e111c3f38511010e023c50c84830012008456a84e106020efc00080ef010e023c0fe8ad681df052c2f78394804300840fe8ad680432b1c437887515aa138440089950fce00041a2814b104e20ac1fc8acd0b7607e42ca80ef0042103c26b4021898e0f7c568879909090026439887114322b5440089950fce144414a802107c22b440788345104e20ac00440f1810e023c0fe8ad680132a6c0048007158e265456686e907fe06e4324821a808724c40f8401f836e12d412687c515a62b54140830106fa04a423480f1003e12ec3e28ad3094a02a402182488977111c3e28ad308d2144414085de836f20540db8ad6896b12d42758ad0896b2b5c54c83931599111e56886b31595107e564895f0bce019e3cc8066867f107c19f400f8e72111c007873684df11a413744ad8a6a140a248cad30502139a206c2c5081a124472e84a288ab13e4083845489473b8c2fb44a18b36124424ac5571c3d0cc642b88510661026e04d857b0aca148c154442f8d662b42092c12515950e1e566853305c50ca6261828303620d7a070c32907a5035e56480d701c21744326824286df130c14181b106bf2b5412384e10c010b6e4a989231241034616d843a819f033c068831884cb2b442f38264863f15141fb84a282d3355c0b441c782ba0b3c2174047808e071a030c0610af6159429185ac85770dbc6bc8387063e0aec69b832d86be0cb218fc3a119d60c7c67f438780160aac0c88386866b002c155819104720cd2248ce3b0acd11ee71d857c88cf38e42be437b8a320dea22bc5191c490b06248837a828305046a242bb8282351a08ac1151a890aae08a8d4680170454005416782ce0aea04dc4670555025e23382c080c3025c155405f9682026a029c05f00c1004600885248043014c01042d985b218520e7c1cf15a1108e2e78ad6871b0e34568440793fa187a193ca5b064d050e0bb814286eb1aac568424384862b220dbc087036d0bf617e8ad8837306e456343118b621bcc1da425395ae257c129407f952a0c4203cc07f00f10dbe233836f0d420dd2105c95f091a2482064c80b114a03220f8c8030959073e54f84671592179c67f814106de082c6bc84b50669049e6bc8cff028235340e78467024e0dbc0f843958c0203a2196c19106590e1e0938d370c050cd62bf8126865b180c09341f183e215fa18fc6a115a109b604b82c08473353417186268417002c6a3819083e3351c6ad847a83ab2b440e9c7990b91073e6a6800b06da06441718d391a8906a61448418828705640a141a7854216aa0ccc1a915a5058670b8e1f0995036e563839501b5001e0038ac70ba22b22051c1fb15ca284c436409b88260222007cacb022204242ec400d84f2167a003c6bb15ae003456b800712ce2b22006c8ad073e2b22003c6bb15ae1fb40ea8315014609b456b87ed03aa0c5400383bf14321444006800f051a108a007c387159100363598aca800f2b242f285e10d7603ac006800715a609e41c2803d07962b52006cad70fd220544b3820b14320e1a003c5e50bc21aec075823900022b5c0fe85e715360c444c6800d03aa02cc29d86b308ae2b543558407036e2b2c1808381049a138418f804b065a243419a8acd0dd2290c0b08007001e141405084bb08a603a423581f0801f2b5c2f589670c46082a006cad5034e2a6c4c68081001a003c0cc809b01e62b5c0ea80b3026a147c453880f0a0e2b4c37d838f1486073c56641a7801a003c0cc809b01e62b5c0ea80b31592179c2828381034e286408287e7070e074a04dc4a1097e2b5c56a8601048e2b4c402809b0c02093407981b702090e1e312862310c507c60a381770a5e07c40d24251828e06920eaca7315ad061e0ea8494829f33fc0a0800b022e351c0c8846704a2350c16b857f03060e0c1c38e391c4614640c3814e836f023c0fe81b68b9f16dc4af831485eb39541d582f48a4b2b1c20c85ce87e31b743cc83f08997132c2bb425984b2149229bcad9115e17ea22eca7f0a6d0cfe527827e86530cbc19481ca84df0a04288845c83730cfc137412583720492214ca210f422a5c214416d89f205b2301c29b0afd115e40680c885332b3452d8298874f115c31683a68ba7174c56545418fd215022f9c603020d13c62f98e7e885b2b5c3f684f086ff095c21c842c86f70dec1bf85571c450aa623382a88a4f119c1ba8ad10c5e1acc12844538a12143457142a5854a0a621f2c80508a50f761ee83e503490e362ee8526855f2b54041832b071a0aba31dc301046118e635d848c8c6f) (q (ReplayFast.packedGroup 6 0x17d20ebc2d51c2e14f42e08ee3040a3b4c7988e0b0b0e075c125408f95b20c04047410b8f32042a0e5c17b07d2072c25541e99c022b4c70b82d50b510156547805483b31b743cc83d6826f04dc08b41d788ce125423d41c587da1622078c37b0196089c07841b398ca2b1c0e68ceb034e11640ef817483630e7c31440cb9c2e16e406541af8a3618120cec135100a139a0a8ce0d1c3e132a098c151038a162409881bc82d703a4126860082c70bfc56a848b003609ac1fe414b8782039a009c013002a12b2098c2ff0add03f605e840281ab00240498ad68197166c2df83aa817300242fe8ad6815300240498ad681332b6437485370765024e56c86e90839003e1d68e0c801300241ca800e80e32b540e5852b07a6020c1998320801f003c1088009158e0f3456a4055925e0c9a020c5e70c5100260078225098e2b1c0df809303b2075c564856100122b2404c82250126075c0ec800f14322b1c0df803d00aa0dbc0208419019611a40548ad50476052c03880b90aa1032e1128093158e075c007836f0422139c56a400995a608440ce80a915aa2b5c00485788173147443b838881330894049800f01322b4c56a8aa3143215c40ec84c7158e06fc180819d15ae0e4c1f1409995aa205c112809303ae07640078a1912fa2b1c0df803d08de0e3c564836f00820f841ef823b0566101c2a885d510ee0e242644093801e286411284c715aa02645638ad507020c040078225098e2b242ae8b5d0f322b5c3f68a7f0b6e104404981f881332b4c4028ac90aba2d743cc83f1068e042c24284770c75024e131833a812339cc73b859d0736061474385c3020d01560eb85a30365010618681b109860f82007c2250d762b5c56a8301013201440078b2d0461003e11286ab0d8e045c04b82ab039a33ac67f82a906aa0b5c31885270d762b2456b8e55008238041d5800b0322060c1bd8227001e2b4c7058e69013201447988799100a2b541808b5d0aba05f45bf84c700aa3c0c4f3839500de11dc11840559a9a2b4c16a83010aba3a4c0e68c65158e024472e85730aee387c1dc8e17091216946bc8c790586116428082570872015406240919cee0e6c2ce8e73030a0ee42708e8709360314174406f818a184202ac47704d1010600786bb15922b5c69b826f1e0608943558527012e1b1c08b82ab039a33ac67f82a906aa0b5c00581910c62060c1bd8e55044e2b1c56a8381060205f45bf8099037e0b8c0288f31012638341a280911cd201040f48b2d03b2075c0f3841b0b460ca41a486350382121c11a823b0a560abc1e9404185aa149c70682e3158e2b541808d791a6e09bc78183811caa31946758e93039a131c6a680cb1cba15dc0b0848904ee14141dc8c790b4a103c0208055191e116405c806e81233cc401e8ad507023a4c7348e770736380c56a82c50996024470b846f0579032e73b839b0b3a39cc0c283b908de13847438589093603140014093958e35e46328cff0552051415f8d4d03b2075c0f385a3065218d4173823518f211640d34051949e07f421840478e8a058a007cac90ac2011c56982251546179c2638799101e27f456a86bb001e0bfc244847f0916160c2c089850b622b5c14a84a90e8606b431d400f9592158c2f3817d037e089420d86bb0ac2011c5698ad5098e18a456b8377091a1114082800f08ee18ea023cac715aa0e3c01e8aa3044a131c56485e70d5605f404983c90f320f5c023805109d1024e1128ad5102e2b242b085630d7605f41808aa30bce2b1c1c7803d098e06fc3cc803507ae032c4c182750b62090c0988ad704160364089814d01aa0d5c045813b0e0206b41a484df09b605ac06d879916ba131c0f3809305da03f408483fb090e06ba0b5c22d02d614aa065c225098e2b1c5518ac90bce1e640df8ad5006a205c2b086bb06022d7420b8ad70b6e082c30b848d0446131c53e8a6d019618a2111c42309fa0da42d18071044506be2d2858c826304c4563409381c616dc3cc84c703ce18a43c183a70c3a1ce2048ce551cba39cc2ce818506163a1c049809105d1014602881ae80cf019c56443cd95a600f41c7824709ce2cec2ac4329879a0f3c194426f88fe0f24137442590b221844fa408b8dba0ce2004ca9b0012022c1c84295891a1092007c5b5060e1c04007422587722b5c56a8549044a2a6c4c184d9115e22b4082426f82f609ba0cec29507c100d6563803d0f321b7420a83cf02fa0f5c0ce8034885700c40a64035806a0f521b5c3b10f020dac1fb85d115910dae1dc84f507862b52092c1bf05fe1b4c092432986520daa149c2930ba22b22149c3b10dba1e0401140a981520a4c1f044258a2e03aa208ca7f0821002610880090209107654d861287f3131c374854887ef131c01143ad855a05121cac28d0a220eb2191c45708190c7e56a837d072900ee56a84e108de091c1be81f9078e09e41fb8197063e00ec15c407580ea0fe2070c46d07da012c070832282370a3408d440f883214121ffc931101e082a1f1cad909c21662182c305060606ac30683bd0a5d013e027820882a7054c27242498492397215bcd37053501c613e83e2805f2b4c1be8247078e07e40178071056d0c2e7018ad31caa39742ce8e73086a063408c80fb1d0e0bd425b830a86ef293c1bb43c7848e138402543b18f322b22040cad5071e) (ReplayFast.packedGroup 6 0x7ec241836904d2039c1f3804a8103073470682ad0289014e16982cd06e1011656b809315aa01142828b7f005e261c4c283d115920e7c35e822903b205f413a80f30a1a14240508381051203a40ac8189095e014a002c5b70f321b744b3853f0a9e027c2d28405075e03b400282c9014d014e06f847c80670f444c18ad515ae024c180838102ae26a44d184e103e211bc04081f9048e17d408984cf0ad2131c01982710611011602986dd005e2b5c04980450a1a14245698ad506020e044d489a303e20d6405f404595ae024c569802f15aa0c04022845080a70b8c70b8b7f012a00bc4c18f3107a23a4c56b809315aa0c0472a81cd1e060b543598cff010a13d40ae8d79012e34dc68381410af60a6c6a0832d0afe0e0c11380911c0207a456485b712ce08a4355817d18ca33ac1d283871c16161c72e8e790b3a0e6c0c282f50332051404e85090a1a31e41508c8f0b0a17d421f805308a6077c0d9832f03e502760478ad4812300bc56a8ad716fe201436e8987130a0e0401e8ac9073e1e644b38229036207644ef8271033611c42a7865107ca268c09e4085812a2dfc40286b319fe0b5436e8e17005e260c7988987130a3a4c72a81cd15ae3c0c0428e011af2025c0938d07070615ec11382ab047215fc0f48ac9073e1e644b3861b0d7a0f640d881d902fa33ac13a89df0f060aa424e847100de0d54536842703f6382c241858711d639741788e69012203e41f24085900a1b745bf802f130e261456a8ad7007a2b241cf87990b6e259c35e822907b206c40ec827513be1e0c0cd83b5093a11c40378a6d11d61712022c98307a22b5c04989a91346031c022407185a201c4130405188de16240d18196808f13d424480a10602055c1d48223077203d427284c100f500be01780a9012a1aac56b8ac912ce12240498ad506020e0436e87990b6e036c284850d008e00bc56a83cd005e2b5c04a809315aa02a413c803d070227f4212853f0166003416380aa808f2b4c35e81d3069627f4402844b084a1aec428885d0a7e043c0be85bd00a217843b487c507e60cc418c80e3013a04ac2a98555053a080c115894d0886296c14c813f014a1e6436e81e505da011c46e82c9010a0d044d68102815711bc05540db95ae024c1808381029607d2054cad701262b54180838108c207d40a5402f95ae024c01786ab0a12143405f8ad7012a024c0178513100a27f414386bd02fa1aec24580a90a1a142456a830107020144052c15d09ea2b542fa83b903ce077c0f582cf00d2156c0b2812d00e20cac05240a995ae024c01785090a1a1aac05480bf95a62b5418084e708de020418f827d0986168412840a995ae0254049802f0a261aac4fe8805050e1aec35e80511e622b5c04a80931af233ac1d08119055608e42bf8e55039a33fc1548355084e032c19a8e1705aa0e0c11382e31a9a144c7498f03159231e40e98c651a6e0afc0a28e0d02c2397473c859d0736061417a834f1922323c32b80db0be63a1c7348e72805f02a43558ad7017e00bc21888af115a0412017cad3005e2b5208ccceb013502fe5698ad5149e00ba054c0a902322b5c04984f515aa02fc31d411981521aac04a85cb143e052c08c418d855a06820a5c1ed15ad046656b809501262b5418080bf0a4e395467583a1022e0aac11c86310196002c0c8818306f6089c7498f0308a201147008e0b0b0e052c56440bf88621aec35e81fc81532b5c0498ad5149e02a427a863a81531aac04a85cb1422287450f85271caa045c67583a1055608e431880cb001606440c1837b044e2b5c0498ad506020cfc2938a4f1e62296c74983810c7639a473b839b023207c40228451016602fc054411995ae025404984c71caa3c0c7008e0b0b0e39742ce8e73086a063408c80fb1d0e13c43a08793035a16dc56441ed8166022c29f878101a902a6054853e821f2b242db828e82132b54180827d010218d204acad7012a14440494095812a2b5c1df8092812b2b5c0498ad5012a13d41dd8413078503d60508256818f2b54180838507f20d640f840b786d602a204acad7012a144404940a785da06b408480688133031c3cd8620812b2b5c56a809515921e64087895f0bce043424f80a8812b27c456b8ac901322b5c5648ad504de2b4c40280a70bce02cc2e885e501521da456489670f3216dc17583c907021b7404a85bd01ea02dc29082ed008e00443a1865703d9029e56b8ac913e214fc11480a8813302642b085e50a7d02561808ac912ce1e6436e87e510d60a8c1498095014e06d2087cad701260e043cc828d15ae0c0428f83730166074c054810e85270a9406240098526002213bc6bd04b1098e2c38e5c832f2b541c782470572065c259808306350966246844501d506ee0de81bb02120444253425787aa0964074410d9592179c086424d9cd203c2125c9e713e6218c3f2810484772014204854a846309e426e414b9caa3cc472e8e790b3a0e6c21a84c50f322b5c2db86dd15b208c47348477035a39cc06287491d0e05d4001402f95b200bc022c27d15aa11bc123837d15b20c0427083b90a9207c41e38045098616840a3814b080105a66a682e302d1010e56985dd008622944548104846b12240be804c845b1af44f2820a805f0c0423784e1048e0ee4267802e844b11cc4358369030d088e56c828907be))) (q (ReplayFast.packedGroup 6 0x3834131402b812e00346bc85111e06002477182d51c2e2dfc72a8ad71a9a0b8c56486ab12ce1af409b82ab066a08e41c1857f044e1aec359802b005e07f43f2801e806311c4037402b99d633fc1548d79040a39547498ed31e620194065808104c617da006c3b915aa0fe440284e106022b5c24d800d0776017c0998ac90f32031421e89e700610036355800907722b542708ad70602126c3038b7f070200340ab83250112077c0ba817d159200ac059841903b208fc025848080572b5c2db89670d7a1aec0fe8b7f005604141cf831103b210ac012403188e20f92006cf03012e002c3558ceb01360aac0c8800907722b542708ad70602126c17181cd05aa385c6a682390d761acc35e8cff05520d546ab816903060e0c00681fd1592259c2db802f0fca0c52017cad70b6e1e6435e86bb03fa0e7c0ff402b8fca0c52006cad509c20c04749863b04fe06340068e0103ad008612084c28037201456a84e1060211bc1af82470482083c2b48877089900361dc8ad509c20c042378247001a1514120840b046618ca006cad509c2091c14f856d02110026004800d159208a2004c00915ae024c56a8301070200343c08461154607d4045400995aa067404a801b0d56084456b8a1901262b242f480090a12143405f400d812a006c1088ad315aa003409a803d04e60f2a006c02100362b54564802b014200341e68ad70126032435e81050a720364012c0f302ae08f4074400d8056006c04a8ad7012600840068ad30a621aac0be802d15ae024c010801b1436182c0be82ff004900b605780a115aa0c041c0815709c20a1420c8475046e08fc05d804b063a0f4c07e402595aa1414286850901420c041c0815709c2009403681c50c010096142847501d208dc1b883db072e01c2006cad70126008400d802f0d560034015827915aa028435d817d0d7a009401885090a1a00b2018c0af06020f8a017c00d015e00ac56b809300422b54050830108c22a6c1f1400d95ae024c56a802b0a0a003403b85090d5609e40be802d807a0142015c01b012a2b5c564809312fa084450c85e90aea00244ff85090a1a02fa012c6e90721008656a819d15ae006c564809515aa1b742db879907de00841e6801b012a0842010c07f12fa28644b3857513f60a5a00dc01b03a62b2200dc02107a200bc55186b31592179c00d848915aa0e0456b80930f3216dc0ec817d01a2112429f861701aa0d9c20283af000a17e40764021805e2b2400d8ad50702025455186ab0bce2b5c29f81d902fa109406a826b13fa0d8c024401b95ae024c56a8301005a00844c1801b098e17d200dc021130e26141e88ad7005e205c551801b00862b4c56485e7012600b427a895b15aa0c041c080250222085c10f84d507ae1af44ef8105091a03642d9851502260bbc17984a9016e03e4284836700560ebc24c80ed02be018c134402580362b5c016802f1546010c0108ac915ae024c359895b15aa0e0435e817d04ea03cc06c8113021a06fc05b816d06c60d9c0c983e102b608f4074402180362b4c56b802f15462b242f38093008a03cc37380d9004210541ea8031029a0762010c095005e2a8c40b841700362b4c56b89fd0d762b242f385cb045a248c50e8055012600b402286e707b22b9452b80d9022622a428a817d0916010c4ad8ad50702061c0e3836913aa0084413856b036900860e1848f016e087c28483670041006e016802f15aa006c4c183d1004a0d9c0474025805a00cc00dcad701260ee456a838115ae024c18083c715ae024c0168ad50602006c26386e90be9006e01e802f1592179c0168095102e2b5c4ad8ad50702024c012836506ce02dc112805d0a9a006a012c095005e2a8c355803d1592179c016815d15ae024c27a86b3102e256c56a8381006a044426a817d07ae09c40b181c700d201641e9802501d900d656b8095012600b40178aa30d662b243558ad507020574033803d0bce2a8c01a8045022203642d983d70226035a033c817007a13d44ad8067090e05f40b18213017d019e2a6855a80bb179c4ad811100ba0bbc35d86bd073a16cc02282b505b1006e4ad8817044a2a8c355803d02ba13d43598ad5006a156c17f848b0036218c13583d306d20ac40d281550515009601281bc806b172c0228125011a205c4ad8aa3044a20c449088a9020900b656481d3005e2a8c56485e702fa076456b85b70f321b7440b895b15aa0e0404980410d7a0cf43c186bb0416043430b81bf0172038c1b18367005a019c56a8381005e2b5c5648617012a2a8c2f381d902fa256c08680b906ce0ebc0498509037e1b7402086ab102e00f41388035033604ec09c800501b211e4590818101de058a033cad313fa0964079830707aa05343808087000a00fc39c82ed05fe113c53e8a6d018602640fd8342808b1aec13b402f808a2b240598067015210bc3558ad7012600bc4f4817d03b216dc3cc8b9b15aa259c06d853f08761434429848915aa0c041c089a709c206a40ac805b028e06f418c80e1007e067a033c06715ae024c022802f13060f4456a83010702055c270808f08320d84355823f04aa02ec18e804b07a602f42a6840280cf2b5c0228ac90126052c289802f0dba02cc3cc89df093a27a40be83610c521e0c3bd877f042a259c03383d115aa0c041c084e709c2170c037847714da) (q (ReplayFast.packedGroup 6 0xac0bd846508fe13443598027037a0fac0df85e10495004e007803703922b540ce8381000e0574564800315b22a6c56b8247002606bc359820d02fa009c0e082ff037e00a42398559106a138c245401380062b6400e80091a6e319404b81151caa003c0098e1705760e0c1138015002e11640e6820515363cbc7498ed31af20dd400f842f19d60a6c67f82a90afe01940658c79034e054472e84a313da3c0a00ece55001e004c70b82bb0706089c56a8009002e00540e68007040a3b8c0018ad915363cbc769801d15b21ba40048ad70a52091c0bd811f076e16bc01183c500720bdc010401d9a6e025c08a86b319fe341c2bd829b153635e41ba857f19d635e46328d3708b2385c7498f030d6633fc1548065019617dc72e8151034e31e2007c0970016003c56982d51c0239540e68e1700120814771800315b22a6c7978e931da635e41ba801f19d60aac0c8817f0706089c2178cff05520d5416b857f03d200bc70585871cba39e4251859d07363c0c21a817302f600740c7810701f63a1c7348e7280770ebc121402f885e0dd4032402b95b22a6c56982d51c2e38046bc809700160dd400f82ab032205fc1c1822719d63cbc78186b319fe0aa41aa82d70afe07a42fb8e5d0b0e0194705400f9592074c001800f15aa0024123846f1a6e000c3558ceb0742045404d829b1af215fc6a08ad715b21ba454d82bb1caa08147718f2f1d263b4c781802b07a207dc2178107074a0e1c73480f080573c0c56a8d3719d60e8408a809b053635e42bf8d411caa08147718e931da614a435983f5074a041c1c3824c801f002456c8a9b15ae0a041dd89ed0a1e0edc56a811f048e11bc1c08ad90dd214a4011800f054e04b41ad854280472b6437482f908de076a00dcad507a20ef429483030c01003e56a82470a5211bc02581dc800f000c56c8a9b0dd22b5c003898d04f6097c4578104800f003c56b8003000e2b6453b86e91e060654249400795aa0f340018ad91a6e2a6c0048375039a33ac00782051caa3cbc7498ed3000e028456b800315aa00241448ad91536091c13c846f0036162c1638022800f380463c8006801f2b5c0018ad91592025c70b8009040a3b8c53b86e90f32048422082e51caa2b5454d8f2f1d263b4c6bc837502320aac19a819d04720e0c2bf822700562b5c72a8ad90dd2048453b879908820b9470b80971af20dd408c83350706089c15582390afe0734675896703ca0b8c6a68a9b1e5e00c43678cff05520d5421380cb001e161c72e84a31e0606544f084bc8057380c248853d1e0634dc2cd85f71a820922003c2e31a9a09b4005836d00c20aac14d83791a8205a416082271af2001c21381451c160c8a011c24708de0c141184021886e0fa200fc6b3022d006e36e80af067210642d082150efe016a008c48902a5001e15f85ad062633fa001c00315a6002456a830106be2b4c12384e109ce11bc0104003800e2b5400180110012055c050810109c20c041c083b909120a240d483df081e03a4286807b02461acc11a812f01ce183c0ba8207040210cc23581e115c606e41cb82cb06e1000e72a8ad5000e35e40048b7f15921aac67583a102320aac11c857f15ae00442cb8127039a33fc1548355084e0dec11386dd0f3216dc1f787490452319420885a70d7a0b8c6a683951e060c047498ed30772181c2c98175010200ec22c8003068a380463c82c3073215cc1a98e5d1cf234dc0b880731e6206dc27787030c5100460038ad50d560284270830107721224144801109ea055c1ef82cf078603d40d480470c0207240be83dc8023001c0048ad516fe2b243558301077200ec7008607040a0e547818ceb074207346bc8e551d263b4c56b8d4d05c61b743cc85b70d7a04641558335047215fc16082270d761acc67f82a906aa109c705845718f2004405983391a6e0afc0a2840d1e6229dc39c87030e0204742774011845231942db828907720e5478180a1020235e418083810a0a143400d8f3114ee130425880c1028611f4074812d0021006e1d08335055608e42bf82c1044e35342448205039a0e04749840d0586014c22c805702e9003603a84f6800f003450c880515aa0c0456b80070f022b242e8801f0762008c1fb86e90be9001e1dc8ad7001a1fb450c880516fe2b54564807f00f2120c4388873003e13d435d802b0a22006c3748007131a07f429683d91402086a00dcad700122b545bf800d07722b2403c87ed14322014241887110e6007c35584f51caa006c7008607012e033467f8d070bae0aac67582a9039a0d5416b8d790afe07a435d802b0a223c0c16a8e17001606441bc8383044e13847498ed31e6203dc0328d371c16161c72e8e790b3a0e6c0b98073033206cc63c402b80fe138418083f9064a08640038a7303fa0f64269401f92ce074436e8a7f0215003600681d31591003656a8b7f001a14440158009159231e41dc80971af23c0c30381cd1dc613841808e5515ae1b7430d86bd023233ac155817d0d761acc67f82a906aa0b5c2bf802f03fa00cc2e1821503621f9400f403380122b541808ad70b6e29dc01a89670772138401983b90bb6061a01acad50106097419b84b88067259c4028471025e183c07c84ff07ca14542e6402f99d633fc1548d7905aa385c0a782051d263b4c79881ef00ca34dc06581b30bee) (ReplayFast.packedGroup 6 0x159a000c56880010d662b2a001cad116fe2b245668229158d00060008ad7000600141dc8010800300140018ad7000e00041ca8010800300240008ad500062b242f38ad70d56001c1e6800500220c040078381005a00d435e8aa30d760ffa004c00f15ae000c002801100022b54180817902ae2b542708381009608fc1ef841900f61682000c00915aa2b5c0018005002213840038301001a003c005817d00262b240018ad7000a004400786ab0016001c0508ad50bce257c55183cd101e0c040ab84e10ba6044435d86bd091a000456b898f04b614e40128420800304c421d85b3020a007c000816a80270084076401195b21ba42f6400f800e003c00186dd000a2b5c1ca85ec801f000c564879915ae179c00385b701a2001453f86dd0e7203142cb895f15aa00241e68aa30c5617b4180800d015a1f8c007803711522294082400f800a2b5c3f186ab0006179c55181d902fa00c440785b712be29fc1e980ed003a100c0a482ff007a00fc0358619019e0414454845c801b2b54122800c800f001456b87ed0006205c4ad8a1910da2a8c56a8ac90bce10a400388a70dd229cc2f1898d02fa093c2f68a4301a6003c5258a47002e14b41ec80e515c9001e56c8ac9001e13d456a84e1000a2b5c03c80030852179c3f6881712b628644368aa3000e023c07b86bb06c6131c10584e707b2034c497882f01461754535825304b5003e0028ad700f2000c36e85b714fe18dc216400595ae2b2400185e7000a0ee456c83b715460f44374801107b2003a008cad515a6139c12382830035003e40b8ad9114e0bf453882db047500160078003000a2b541e684651592179c56b8aa30026229c1338381072a046c2f8803306ba0d9c01080350021004e0078005072a2b62007c00915aa1aac00283cd15922b5c00780150912000c1338aa30026008c7348ceb0742319404d82ab01420e0478185e7040a3b8c0e68e551da635e400581cf19fe0aa463c835505ae15fc00884b7003205bc1bd82270716009c0bb8d37034e38341a2807d02e60e8c01580ff0052087477d8547031639cc72e857300b60762013cad5035206ac01a401189120dfc0ae80ed07a600440ba81e30a9a0592011c0a10512122418083a909ea055c1ef84e501ea06a403d401580062a8c56a8ac90d56001456b800f114e0e0437484890bce00cc53b87990b6e00c418080c108460c5c1b4802f08bd003e56b8ac90b6e0014001895f0bce1e6421d8aa302fa1aac0ec800915aa2b643038489071a002c2248381060212040078034800b000c56486ab000a2a7c0188ad7002a000c00288a708ca05ec56a8a9f0046005c4f684bc80472b240018005153e2b5c45385e7004600ca00bc4e10602144400b8496802b2b5c0018ac9000a009c00a403580722b5200ac5e7153e229c37484bd05f6099400a870b023900ce3748a770f3216dc25e82fb0e721c2435e811c804f000c0028a9f15921aac01380318006179c0ec817d0b85009e5648003000a2a7c56b88a715aa0024011830109c229dc2db80350066142c307402395aa0c0400484e1000a1ba40018ad7114e2b2453b87990b6e1ce401a874902ea04ba002c00515920752002cad500062b5c564800f000a2b5c0018ac915462b541c085e70c2e0764202400580462b54001847f15ae2b24002800e80472b540018ad71592003c002848705fe31e4001881715aa2b245518f030d5633ac1d0809b0556002456c86071c2e2b5c4af82051dc639547698101060202fc15b82d508e217cc01885f51af2002c69b86310a4e053c67f81b301960e6470685871cba157c0b983a3004e03fc011821d1df6151c0c58e691ce500c6001881715aa2b241c08aa315ae257c2f386dd0f3216dc0ec849d006200ec23b8a6d01ce09a419e85c700822b42007cad912be179c18080af06ce02c41fc83e3001e11dc3cc841f002a031431c80b48073020c02780dc800b2b540018ac907022a8c56c85e715ae0404180817d000a023c005850d014900160ec8004806f2b541c0822f005f2b540418337041100ae797835080533cbc11040279e620d42011cf310441008611a8aca803f1504075401d84c206ea00bc3c900bd005635e8ad0801f18ec56c400b8d662b42003c12915b1000e56b800315b21ba454d8007131a09ec12f88af0209001e007800b0912001c009c54d0d660132005cac903a6319404b800b00062b6454d8375003e0aac0c881cd19d635e40038009001e39a47978e931da62b5472a80131c0205fc00a83d1085e33fc1548355005e0b5c705857f08ae0d141608e77044e0e6c1a9801713da3c0a00bc2051da6005c22a845a802f31e46758cff05520f340e68d79040a3b4c0ba829103ee34dc032820709f611ac2368e0b0b22069c206401580062b6456b86e915362b640ca830f14ed004e56a83811caa003c0018ad906ea02840e68c65012e2a6c00f82ab19d635e400380091cd208143748f2f1d263b4c56b82bb04f200f42378247015634dc63c801b05ba0b7c1708d41053607dc07684590afe041c041831b02ce0e1c1bd822707160d4c2178cff034e38341a28e771d1610d427c845b1e060d3408f81ca801f004c007803700123954564800700063a4c0e481cd15ae259c0ae82051dc62b6454d86e91da6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800001080000080080000000000000000a0084000000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800001080000080080000000000000000a0084000000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800001080000080080000000000000000a0084000000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 86, 91, 101, 103, 171, 183, 207, 212, 235] 0x800001080000080080000000000000000a0084000000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
