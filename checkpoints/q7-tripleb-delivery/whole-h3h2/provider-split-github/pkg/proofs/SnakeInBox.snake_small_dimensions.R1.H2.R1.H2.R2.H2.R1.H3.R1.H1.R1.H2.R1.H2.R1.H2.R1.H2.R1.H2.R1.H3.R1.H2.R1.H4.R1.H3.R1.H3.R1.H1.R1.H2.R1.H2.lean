import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21642b855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a432829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17a2ec568ab)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x120810)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf61742d853) (leaf 0x12689c))) (.fork (.fork (leaf 0x108133) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11e80c)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c631c61883)) (.fork (leaf 0xbe15c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10613d) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbdd742e6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc217c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2644a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xda1ac3284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e434859) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f80e)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x10d197) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4d62234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21a433829) (leaf 0x132834))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345686d)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd45a1246)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b232463889)) (.fork (leaf 0xe619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x107151) (leaf 0xbbd702de)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x13625449883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1c629c51883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcad8e240)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f2fc)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd259d338)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642a819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b63346588b)) (.fork (leaf 0xd219431845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5a034)) (.fork (leaf 0x14227c4b81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbfd782ee)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17e2dc578a7)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1b432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc758723e)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb6d66234)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4346)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf21642b855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1b43582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c629451883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc9d8c240)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61742d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1a432845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e25c4781f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc2d7e23c)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x112a23)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623c45883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac2582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd219c32863)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d88f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1111e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d88a)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45683d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1da1b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x17a2d4568a5)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1d436865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc658523e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644b889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb5d64234)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd55a3246)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21842c857) (leaf 0x12589a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x85)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbcd722e2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e43a869) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc4581300)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a804)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x123816)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x1622b45582d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da334658c5)) (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1be2844f81f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e195) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x122814)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742a81d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224446889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc7d8830e)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xce19431823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xba15426845)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x1171b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb956b236)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x120890)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3346584d)) (.fork (leaf 0xea1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x73066)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c71867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e88c)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1762b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11d80a)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12223c46889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181d9)) (.fork (leaf 0xda1ac3282d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1a432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e434839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11f88e)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13225c4a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5563234)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a432849) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043c841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc21642b819) (leaf 0x12581a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbc5712e0)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10815d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcb58f240)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2444788b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x106a0b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc3d802fe)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb355f2bc)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x19626c45883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac2582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc05792f0)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19631461883)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11b806)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1121ef)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x3703e0600b916c2a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61b43584b) (leaf 0x133836))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232463889)) (.fork (leaf 0xe619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xba56d236)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xca58d240)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc357f23c)) (leaf 0x17a2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2b81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb255d2b8)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5602c)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbf57723a)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10617b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224447889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1da394568a5)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda19422825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x18620c21803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6565234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbd5732e4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e43a859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4561234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043e841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x123896)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x105133) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19a32c6288d)) (.fork (leaf 0xca18c22825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6704e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc157b2f4)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b452825) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f42e83d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122894)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1622bc568ab)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x14227c48821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc8589310)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4768d1)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a284ca6b146a27bc5404505906220cc557450394562d645134501931e264416144ff953a172410c81b904e113f623c857e89f725cc4bb8aae899b246c26644f792d2258c55744f584fe23e4266c91f0591130637589910d9912fe3ab8b3b0ea112f6096812f058d12ee46488cd058512861d483a7058109fe55088f504fe23e21ccc399072a0b021cdca930882022407d4371873a0e6c160436b86d60dc4163449d9e423cc219fc33f1b01126619f8d7e88e70cfc6be4471867e35ea237c33f1af1045e08b8c9488db045c649446b822e3242233c117191d116608b8c8c860f0c1c6434451860e3212223c307190510fe1838c8088770c1c63f4309861231a2219c30918cd108e1848c64883b0c24631441b8612318220cc33d180d103e19e8c0487c70cf460143df867a30021eec1df17c90c5e18b8bd487b30c5c5e9432b86562f1a1a3c32b17890c2e5db834706162ea21e5c34717490f1e546865a82ff2a3c0bf4059951e01621e2ca95013e0ef6230811e876b0c6c29343ad8d1229dc41243ab87460b021c4c6e50ea90e1e54f854b05fa0d721bbc7590dae1cb21a9c2cd0caa234c327435182462a521a7cd931b2a0bfe17f8a9e867f35d40008d76867731ac36f8c6c86271f743ef87e10fc60b2445e88c1155d00de54a811f006e0492188c2cd11a223a4550830d810601fa184cc5d059e317a183cc7b18fa1bc2182cc6b15be31b2181cc971932069e0d3870f152d045e64482d51915042661881091865002e0058c43186230cc181800b061e0cf4621811717ee301c60c800b188a3084615430398162b646064117986630c45f68acf17dd002e1a78117067a30241878bfb06762fac18b8bdb060e0c14184830d06220c0c0058f2f1e5a2daa005c00b16f10c0e1818b8686230c445c8430d861a2e7a184c309175d0c161828bbe860f0c4c5e64117867a0c3c0ef83170656307460f8c0b181a301c5fb8bf917da2fbc5f38bd5178e045c1858307174e2ea45d18b9703c22e5208bcbb717622ecc08b833e869f30846174347868e2e4c1658b94868f0c1c5cb433f8d3e2a5219ecbfd05a22ffa187c1df06762fa20efc33d067e0c3c185830717722eec5d98ba717522e8c5cb81df17290cfe1958bc8867b0c5c5eb433b86760cac1898bca86770c5c5ec432b9782000c5e14317979e0b345e84313860a0c3c5de430586120c145d64309861a0c245ce430d86220c345c7431186220c4c7968f2b16d10c4e0058b7686230c0c5c2430f860a0c2c5d5430586120c145cd4309861a0c245c6430d861a0c3c7958f2916cd0c3e0058b74861b0c0c5c1430b860a0c1c5cc430586120c145c5430986120c2c7948f2716c90c2e0058b7286130c0c5c04307860a2e2418383091e4a3c8c5b0430980162dba183c30316f90c1618283071e4e3c945b1430780162dc2182cb7f06072a3c5bd400b95162db2004c0091646002a180c0091642002a176c009163e002a175c009163a002a171c0091626002a003c00915f6002a002c005157e001a16ac005157a001a168c0051576001a001c0051572001a000c001156e000a167c001156a000a166c0011566000a165c0011562000a164ca91151a2aaa163ca8f15162aa2161ca8d15222a9a160ca8b151e2a9215fc00b1512002215ec00b150e002215dca8300150ae64fe800a856f260400542b592fe002a151c97d00150a464488006851f223c003427f911a001a136c889000d098e442800684ab2194001425390c2000a128c85f0005093e42e800284931bf400342478df2001a122c6cb0005090e364800284831b14001423f8cfa001a11ec67b000d08de33c8006846b19dc00342338ce6001a118c64d000508b632480028443190c003421f8c82001a10ec63f000d084e31b800683ff185c00141fd8c2a000a0f0c6110005077e307800283b7001c3068004839f001c30580048393001c3048004838b001c30380048387001c30280048383001c3018004837f000c3008000837b000c2ff8000832b000c2fe80008327000c2fd80008323000c2fc8000831f000c2fb8000831b1774004418b8bb600220c4c5b10011061e2398008830b11c4004418388de00220bec313000905be187800482b30c340024157861600120aac3090009054e183800482a30c14002414f860200120a6c2d100010456166800082270b2c000410d8592000207bc2c7000103d615d800881e70ae400440ed856e0022072c1950009038e0c9800481c3063c00240df8316001206dc189000902de0c28004816b060c00240b382b20002058c157000102be0a98000815b054400040ab829e0002054c14d0001029e05b8004814b02d400240a381620012046c0af0009022e0568004810b02ac002407d8152001203dc0a7000901e6052800480ef01f4000407580f60002039c077000101be03a800080db01cc000406b80de0012034c06d0009019e035800480cb01a4002406380ce0012030c0650009017e031800480bb0184002403780be0012016c05d000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c6001807083ab075454b41d783ae2a5a366c2cf0d990b1600382c486bf0d7c54f472b8e562a5a396c72d152d1c9e3938a968f970c04540436786ce2a7a1aec35d153d00260048a848f93208454e47bd8f7a2a62090c1211529047e08f8a9484ef09dc54e427984f22a72327c2cd0c9d1f1e4118a9c8f47207454e473590322a722f4c0090bd113ae27584ef1559189e3d187af1449108e3ef85b487c72d4445740418082189c54b432b88460f8c6288c531892311c6108a93026a2a546188c37184a0cac605868b18190f8e1f18c310e6a2a4c6108c250656302c0618c0c8f770a7c13e47b5953a206c5a1881e83a3074454b47a9864e0cb416047a78b4a05ec18247a192aa2d444ad46fb8a4a148c53d8b0b0df51e3e665876119991dee24182c08ef300242e285e8824b049454a43898eb20e223b9c92512562aba3a8c5251616148a37ac6f517690f8e1f18c3a8bcb179477a47438bca3bca39ac3e318790c0e1818be08d6f1adc5f8473395321f843e043739bce0dcc6f447319a3a1f9468f472995321f7c36b87c48e4b38dc4908e388e470cbc19489568e3b1dbc10482c9000a0b1a38acd5b05563562387cd2b1a3a347c57b4705924e2aba381ca9301f62b4c07c4701908a206237fc68910311bf6414881a8df70cbc4aa45558aaa2a7a37cc2fd09b91bde2a686928d6328d45188aae8d271494583851c8cfb247448c8aae8c3b19ac2af440f8aa6067429443dd8c4622aa155c849153a0aac4298a9486c72a741418272867b086c10c82c0861f19ac35843098dde1d32183c363153d0c162ac867c83bf0b2c30e40b38166053416041298dce1f7c3e9411791a6233c1614109952a0d445668128820f10142008aac81bb379c1c08de880170c1437b8117060e0c5c63c8309081e0f7400581df061e0cf462c8c4718b6302c61081071816311c5ee80dd1525041e5f28bf9021230346058c49188e2fb45f781070d262a52084cc0717ea301460d8c2b021230fa1eec3dd182a3084614440f9842103c6158c410016316a37bc1ab19450c1665b8cb50dee32941828ca68def0c5c63a845108da10ce0d58ca0862f10cc37b83e318820c5c2078c2c8def315c1f18c3b186230cc62a8c4915b6311a1f1c317184230a2195c30b18210c5e18583dd182d0c2e1f186f70df20c5c19586f506151be61818be28def1adc5f946f58dea2a545d9863117611bd65d8805717651bce6b380071ad11b2e6d080051b451b266d7832f1b611b1e73384631cd11b1676385351d911b0e78883011e25106678c80091e35103e1ee8c1b08321adc1878bf687bb103c361830307b91b0e35b8bf486072f7454c8bdf0af22a4a0d5cc970356325c1818a9d0e2a32620d5ca9703563262360c4770acd1af654c8a390dba1ef235dc6ef10821f5a35bcbed01422fba2cbc6ef1082165a2ddca2b145a23942dd46b594721e1451546b385ee0c9c16946af8dca1d4a356ca990dba2a6451c88350f851a7e3e18a988d3b1eec54c467f9c6e38e4204892d15410eae1cf83aa876b152c1da415187e605441fc467d85fa134a33dca97034a14e40e946798e522a5a33bca9f08c219d6028835c834f069c38a8a9c8ce714cc24084c28cdb139427382c68cb7031406482c0892f125c24a82c08a6f14b429b8aac8cb32a7c23183668ca722ec46282c88c9b2a8443b896711a228dc325432f865e2a7a325c8f5154119262c2847f0afd191e26683f50c8724a449782c88c832574599895e8c7f05942d6463d865e148a31dc5251612147a31cc4e702ca132231bc2f509ca18d626e8ae309ad015e02b8a9e84af347412b8d1e8c671dec3bc8aae8c5702dc163459591ce1652314ca9d0e221e7c40d4621912e0b0a018c0311525187e472889712ad17967778ef10bca28f4550461b8fd61f9c55746138a96184a30cca9d10861e6440f46178a96148a1b0c361153d18566688ce68c270bf41b44127824e2a52308ca9d0e16208a307c48b0c1b152c28e460b91fa2a82304c9f70c01181e2a6851c8c0b212c332879d0bb1175652685d484e709cc54e46038da61b32300c51d162e14822f7c54b0bdd0bae76d82eb1db917fe57a8272881338dc2048e388bfb0ab409445fb82522a522fcc2c910e623f2091ca951596048a050c0a10cda2a522fbce0b1c3d17d673982e31ce917c677d85f08be72a5415281228bc7178c78245f18bc63c0a2f6c5ed1541118e2318a9e8b5f1c24375853c84ab09542d745ef88ee14722ebc7890d99157653085d6830315740c045ed87a62bfc1ea45eb8eb61d7c557456385d6158a2f3cead09d23aba2b1c52b09c2150c2b145e59dde162c77845e39dfe0bb478045df909617622eec7a10f3e0b0a2edc5011445176652b85d78dde1f3a2eaca53155d16ee3ce879b058516e654e821104e116d63ec8b4b0fa116ce3a68b3f0e9d16c654b8727167e1c922d7c241058516b62638aff0991093668e824d1a3d09d613a8a9c89eb13d4550427184e22a722d5c4d9160a136a2d1c8451039165e3cc8a570f9d165647282c286cb0d9454f458f8f32157a13dc27b153915e604486591541159e26184cb01c213941634561952e18943ae872e8abf29643e7453d859e1e4436886cc8a7705ec269451994762892287c1650a1b101c20182c68417082c556820503d61d3a105c1ef0416) (ReplayFast.packedGroup 6 0x21dc48043c7954202241e3494b90de1fea4a4c1b3033a2a5c41481a70f8d251e33087e1128b1f6459e87d48b53162c2c28a2883ef16742d48a2283e707cc0fb850c82b708340ad494393a2274c164408981122a4a49fc58b14491dee240877a85b30b64169493d85f60b4a49dc16503ad24e610b8215058124de16e82d2926b0a0c14687f6926705d423a449189261244160493183d207b4163492d81ae115c217492b8b0a15fa492c035036a00ba340c6810c9d111622289711541245619883330581244e4c5898d058524363c28a98920f390c72284091c56383470b42df85ba0b7c480caa112ce192a47eca9d0e1620a43e44833953a1c643478734876b14c423b83b48a13138c2c884dc860325ac18088330a1123ee5498103159203f247cc5310636148a47bc5a502f2134a47ac2c70cda05b426c48e9810e03fa471ce8d1d4511c67418e5f08e1238671d8e4c90c310fc716485d9c2638b242dce131c4d21666f68e0290af0d3c6eb48539b82375a379cdc11bb91b2637986c8909f348c69c48499a4634fa423c4591a1920e667b8d0c906f33dc689443b8876339a0d5c1ab198520666558cc28e3b06ac65e4715995632f2365c46f10ba38f2237c43f10b638a221fc43f10b2385221fc3d910ae38121ecc3d90e2a37ba1ecc34f0d9637621a7c34f07b210fc2378d8a869f0d3c6e143d98dfa0f644298d508dfb1bf44278d3a8dfb1bd44248d248deb11644238d0e88b3116441c8cf888b310ec41b8ce888770dc422c8cd286e306ac21d8cbe861b0b340098371061906ae20d81ab19591b160d98a9d033a06dc37e8a9680ff0b340628083041e01fa361c76704021c72342ca9d0e32211434288188baf1c5c4c482cf0dd61b542eb465d90660c044b789ef148a2a021a3ca6513290ace53e865c80b70acc02d430b861630dc1a386c5189d106e185841b0d8630e22f2c6f50bc90bae1758860919f1bd443048cd9d563aea464cea91d7523167558eb891773aa475c48b59d123a62453ce891d2d229672b8498914738d472448a19c66392244ace351c8d224e7198e469123382c710488f9bc637e2446cde51bf5222e2358dcc867f351419f48899a8e0cfa443cd1b1a5d221668c8d2e90ff346c698486799de340a005c00b19bd21960058cdc861721941858c1290cb303c61344199e121062236cf07083111467848f0c88673c1c7864317862e331a1e5c3171989002e18b800b19910cae1e58cae862f2194219846d08a20cac18b8c7690cb0f2c6594863879632c220ccf0b0831178e77e85e28bcb3bb42f248619dd617923a1cee90e85217e773874285d73b1417546f59d860baa363cec10de91ade75f86b68933399424c44739cc611ca2face610bea1b1c73645f58bea39e242ece2510b7384442cce0110af37ac38acdd50d970d3c6df446b9b2211aa233cd8f08cd111e6c684468d93362421f434f88de1b243658d87069e365a365c6cb1b491b263648db2867f355c19f441d9aaa10721efcd5307bd1bce6a783d888df214c23786f31a9a1c546ae46f38de635aa429cd37109f3484424cd0b108f33d441ccce5106f333c22cccbb087706ac654441b989a0d1a0d5c6c50356116421d8c6f1896106a0d5c1ab19351b1661a86c3981e308a181cba3060512765d083028833127420c86c31e2d106620c8f1e893b127436286c31e291b1620c8f1c85d70bac76c86c51d9d0bae1758ee28deb1bd476b86c51d991bd61758ee08d6f1adc76a86c51d951ade1758ede893312643638e70893317d473e447388e61b1c73744738bea39ea238c4710d8e39aa238c5f51ced11ae2358471069e367a238c6cb1b5911ae3648dba88cf119c235834f1b3911ae3658daa88cf1b246dc4447888e119c1a78d9a88cf1b2c6d444478d9236da21fc43f088e0d3c6cc44478d96369a21fc6c91b690cfe19f843f0e2a359221fc6f31ae5107624c841d0e2a358a20ec6f31ae10f7e23983df0e2a35821efc6f31add0f6623883d90e2a357a1ecc6f31ad90f2e1e5846b065631cc22343cb8356327a1a3c34708ce10fc20e8c70868f06ac64e430387be1adc18183d9068e0f2c37a482f9da215547694827931a1b543c886cc82b70b3c0d7817502b51c1671b8e390cfe1c121b1ca9d034a0d8a357c7590d5d1bfe54e88450dfd208e2cc86f88d6700043594821859e11f40b0815a903f0b3405d809900fd207654e8a770dfd180e167860290370b3404e807e8c7f139c31f4815859a020c1c8807e90230b3c0d6817702b50dde1bb8a96901b28e44c58a2489830b3c260480b87f22c141fd48078d1a1e2c1a9480580f602941fb480187fa2b341fb47c592ae2cc44af47c395321f1459487c28247048c09345af932216ba05cc2d101711f063e08a988f7f1efc54c47fd800e2162397c72f152d0f3e1e78aa08ff7000443342ed85da29a23fcc0051129178618085e081ff03fc54947f7903e2a723fac81b15391fc647d8aa08fd723dc550417f8de205fa169c00105a519be0508a910cdd1f9e47c8aa08c8b000c3224475859e056a1e6c3cd15410f461e88aa087a70f4c55043d787ae2a82171c2e308e90f561ea8aa08e0f0b5438347cd859a01fa07cc0f91525040e0818a9281f703ec54940fd81fa2a4a080c101152500be165802e862b001418a41d983b22a5a0e9c1d3152d))) (q (q (ReplayFast.packedGroup 6 0x218a364c9f70d910d3e19d89f706060d3c6ee444793ee111a233c9f708cd222e4fb888a87970cec1e5432b86760caa0d5c303067606aa18bc33b062d10fe18189f7067610fc713485786060cec4fb8856908f0cec18188468deb0cec18186f488df0c0c4fb833b08dd0f66181833b13ee0f64701471d86060cec38e46fd86760c0c37e443b86760c0c21d437186760c0c1b8441b86760c0c20d430b86760c0c185445986760c0c22c8d1290cf002c4334861867627dc1818860919f20bc46742eb905e0baa363c82f0d8d22d653388b4914f299c453447394ca11ca24cca651cb212625cdca671d092e665338e8685d321e41748aa088bb16842a4845d055e170c2f44b97952604bc01c8102972b05e423a4b9385f60fca5c8c1d100c6075a0d8c1ad03620b02380c70115392e3e0d381a5152d2e3655082c311ae21b43254b8b837206ec1604b898a462bbc2934b8788c625e454f82fd07e52e1654a8461024a0d4404d805105812e0e54b8283034a07425a7c101158203fa3f5c7eb169e1f9a46bc8d711b20b0a5c0ca950182049259bca970e5e2cdc33c4b7f8aa606d428e44138816104c55645798af22a625bec79914b2288a5bdca570dde1f5a55dcaa11c1e102455d4b79908a1d5a438c913058621c44cf4b778b9e174c4ad4b75953a06cc14e827896e72a7414f80bf04ed2dc6181833b06e21e3c30a436f953a0a0c0d2827a86db0db41b78aac96df22645b6c96712ad2dae6e98a9f1bea37dc5b4c3731bb636f46e24acb905e3a9c56588cd05d61b1c5b3c5e310be17c45b147d18fa22d143e747878f0e2a625b0c7e10cc21f4a432c8291531002e19d886516ce32e45b28b6100152d9e1e5800a96cb07c46524a679cfe1214740433b98d631b4533833b1531299e0b38a9686070c0c54949f793ee299c5504a6594ca2a4a5b1cf0f08312d861958316939b27345504b5b8d0619943274a75953a02fc1528a74968701ec03c80fe925b10d44964b418d0e18bc0ef4b3f95260324141803301f52cf63c78ca696770bf459ac54b09a52cc6143849d0f792c8e0d18b0293cf0eec1d980fa808f011c018802e93cb279c4f282c8964310f42218aac927707a449d4b1f92da10d43e249839556260c1634b1d88c625e41fe4b1385ea100c400486990d221f43fd4135989204d46234b11886a10ba116c22d03c20b0a067c0cf019a255a587c2fd08a60ff2585c6830d0e0b0a52dca5b15412c1e0288b03806600ba57ec6d10e4d2bee52c85a707f9275633089d4808b00c4022802e95f32a5c4f686dd0b612bb616e8ae884931ef412487c095d30be4169474f8eb21b943a74ae78cda16aa571c091143116362c685810afd2b860d285330a3d2b7e07182c695b7295c4d448b1916222ca56cc379058d0dde54b87590dae0ddc592872e959f14ac5564a07953a0a745034acd8eb20b22565ceb50bcd21ae43587fa958705c427385aa957f2a643f08657156d2af62c485e09577385c55cce2b1c7d2ade54c87bf166a1f02528c6650f9d0c2e610830a893b0a0c5288a98860712740208302956b37146ed477799961ddc6664ab3952e0664553480581fe03ec4028061058d2ac607f806101f52aae5508087080e17b20f8cccb03e23332554ce37082e38e2553ca97058e24c4552c03903b12a8e2d282fd07e62c441ff4a9b89ae2c0c26d43099d1e3a82109c3090dde084a548ccf319f52a3e0978a94951b0a9413a4a8b95121f62321ce370c8638e2544c23704661f9a543ca990dae20c434f4a858c1608fc3254a838dc6108a14bc2970552138a540c20d041e0b0253fc093017129f64f88533152d27c631289f1115929d654e8283033209d20a3ca990fbe051a536cccb0ece3332534ce9d0bce22ec7528eb513f9299e6c182e91b09299672d84451cb927de6c188791b09138e27189f694c721dc4cf4a5d850a0a0455646cf8d9e1b32123ca590cd6187412387d48427084c3aa4a3f81420fca3eec7dd147d296e43988b3051e182a458cb25116126a63ef89a894a31b7454b414795320a1c141869f0dae2a5a0a0cc49188e05040a382c694971b341614a45948a2a522abc5570bd129260d38a96948b0a9408f4a3f8fc62aba51ece1b146738bc7214a1981021f3250bce431ca5282e19489c094132a741528a07836609c2501c54b0a4d16e614f85b893ff2cd433c49fd919e1b1c2f1885f086617c423649f789c22ab24fac7e1059127be1538aac93c31c2438682c293bf33ec68848ad915a2d3c45749dd8caa193a4ecc54d138527563f087d493a31f8433187d4939f0c5416345f98dc61f7c3eb421d9156087445944f5954213d426686570bf1273626682c910e61fc24e5c1a5139314cc31d49c78a66103a4e2c6670c9d270e0d9851c938306cc2a9851c93772a74140829304ed26d655082c9099a195c3f8458b9492162c55049ad9542195c4a8423d8f7a08f434f4611905218424d5c5990b4e288a4d4c6e70fad267641489958e16209249fc585127d076654b81d315ba07624c1caa105ca100c1eb414b837206ec1d541498296052455649818e36069439a47f78e6a2d043fb47198e321c5c161497f8e36147a4bec1a1058125c622b80c1085d25be38987110585077e31181de92d311f423d82c092c705dc23a49619542195452389508c071c4430149519542) (ReplayFast.packedGroup 6 0x2265dc888110f6220c37880a9015a022452c8b950a9621045e9858f0f32056433187d7058e000c16487df153109462ba856d0b8e018c2e48a9d059e03cc3458689152a1a3c34682c30ae615a42cb8a9f152615dc5648bbf178a2f5c1288bb90de202b45ca88410b1e242c4b3864097af15d42b485c9153a018c16780f30d161a3c34682c30b2e225c3fd4bcf94b228ba5e2ca0d112e1fea5dfc2cf05862a7c0548bb9112e1fea5dcca0d17c6152a506c2ff1001165e34782cf0d1a0b0c54982e910da2b22079c0f315250fde1fc8b0107ed03ce2e48a9d14f603cc54c816117be2a5a079cbbf141a165c16780f30b2a018c2e48a9d14f615cc2b685770aea2ee42e48a9d14f62f7c54c4bb9952e068423a8a990f1a28bc52c83fd029e1ed45dc85331787075c5c8862a977f28342cb85c701e6018c2e48a9d14f615a42b6857515920b3c2ca8a9d12ce187c2ee82c3145e29641fc80a1100e2a62564caa107ae2b241e84a0d859e171c07985950b922a7453d84630f41165e03185c9153a29ec2b485730aee15d4506859714762a625ddc15506f60b1a43cc2e5058d165e550887915920f4454c8a3905ca2f7c2cb487995420f5c54c8a3905ca2f7c2cbca9d152e068429981610b5a11d406d82c717222ee43da418995420b9c0c440f38b922a7453d8a990f1a03ca0c4caa108820f5a079ca9d108220ca076c96d12ad018e2e48a9d00c61e3454c406381da062407985c700c62a8446882cf0b922a7453d85690ae62dbc1618aa112ce234454c8a3b17be258432a864b10f22a5a091c04b024503b60c480f300c62a842e48a9d14f62a740768161153219542cb8a96977320b454c45798af22a4a43cc53310f2130a267ca970a72133a32ccbcf1539165e414896f0fe9146e3c68a3b145d144e3cc8a57145d133e01f81d08313225c07985c700c62a8446885c9153a29ec4b3895681e7018c55085c9153a29ec347868d01e6140454c88d1153a1e3451d8a2f14ad060e025812681e703cc2e48a9d14f616dc2e085730ada060c4208a990f1a23f42998a9683072a4c28d8a99153a1e3405480ad02da210447e8a970a2605f40c484cf058e2e4401c82891772081c02e806b155a060c1af451b96762a7a289c823153d058e0bb84d281e7152c54f40ed82c6058454b8a9910521e3451d87bc81c3028404f8596811305b423a80e109ad018e2e48a9d14f616dc2e085730aee02245eb851b0a262eec54e868f059e1a341618a930d16225c5e280a917862f64031869101e603b420f8ab080c72a643c680630512196454b4063953a2a3c5c88bbf11fa018c5ed4bd9820e151454f4bc588ea2a740b08a9715321e3442088fc9777146c2898bd70b922a7453d85b70b8215cc2bb8bc515322f7c54b8a9300722eea5e2ca9d178a2a6454e87b517be20b454b8bd917c92f6e15582c4979722043fd40ed951e1a2434880f301da2efc0168350978b1e3454c4bbb953a2a5c5ee8a990f1a2eec3da451b97ae172454e8a7b0b6e17042b9857717b6146c5e58a971789252e4c5894a97c722045f14bc595322a743c68bc497972a645e58bdd17ce2a4c01c8a9d0f1a2ee25f3c16108e92f2e5e5847517852f965e584749297225c4a54be39106134a5f0c1a70a452f7e54e878d10521ed25eec203040e041a5edca9d0a46068454b884117b61e3454c4bdb91fa2a625ecc0ad01522e440eb80b70a192f5e2e48a9d14f614cc54b8bd7108223f454c4bd78f1a2a625eaca9d05561e643fb4bd39102220c26e4bd192da259c1e74bcd8586140444088970ff52f065e08a9c978b2a745e04bc38a1a05b25dfc691151e040a5dec2ab0fad022604485330b922a7453d8a9d177a2a5c54c8658976f2edc54c46bd8e161cb232cca9d11fa21022d1ca9f060e0d9c32c8ac70f420f063448a9481130f0404485c9153a15a42b98577177a2f342e48a9d14f616dc2e085690ae6168c4328a9703422a6454980391776080c10381068b472a745de83c10112168c0d0816109861af45e287b50d222efa2d1ca9d177a168c54787b48b472a5c2d18bc315312f365e68a9710ca1af426184cb02be2e9a5e6c1a117962f325e7c84110652f3623a816d0a192f2e0ae850c979326145e3ca55145d2f16033806103a92a3e3448a8f15252f0e54e87b50d222f0a2d1ca9d0e16168c54a804b153d2f0e54e870b0b4623f415581089783210447e4bbf95262a5c01c88fb051205840ea8207020d2ef63c68a98977720a441681d297732a74054884111fa07525dbc78d0d792ed60b681a108e901ee1a8807b023d1a2e347859482a303ec01b8151058d030e061868b15290a3e459821d051e0b224e2c683138913be25e84ef175103f652b8a2281f72a5409680950249022e07d808b01f908261c580cd08a62c42100cccb199a080410482c69767118404f83f29763074406f81d2975f295c2dd4bad8222042c4054bab8de21bbc26b4ba9826204cc55642d9871a0bec16c4ba782fa0b1a5d2c84513392e8e04e88149743174c2e48a24973f068c0e845db94ae176a20dc30b083604d46184b9d95420f3458683ce883f25b4231841f12bd168e34485a294d30b541644a67815a134a532c913129520be4178a6893fb20bc4fe45e5905e1792452ca65114911c65338a6508e11ade41786b68beb29942fa48638676)) (q (ReplayFast.packedGroup 6 0xd72397cb0b058622644ae472d8e5e2c94396416782ce2a620e2c1c5039e2732615ca990caa1e4c3de4c2994ee1e345d24c27966a152c612c0db09b9308e2a584de983f02fc54a46d3953a1e642cd46bf8322065438486d30dd21afa289ca770a25283653b8a0c983b024c2fd4c1b8f260d4a183ca9f06ce2b1c1834c198f221e4c1614c179bce194c6f44c158dae1f7c3ac870698272a7c2ac805506b914ee2ac853a982307ec5114a4f8b16161451547e3949e1f8c3e94b4d9a960a346a44317969a0c5c5798cc0862f0c5c66c4af3999633345798cb8981f37fc6fe839311aa2a82604cead09d23aba35fc91314951ae635c86bf0591301e2aa851c9407162c2b28a2a81db10d40764431885e10e42188aac8b372a74420871b0e690bbe17782d28a77166c29d47038916280a24ec1a909390c365498441007e1c0a0f7c7cb061907ae0f781eb1559301654c8a3b0f0a2ada58ac3050ab20bf458a84d4890f0cf424384749807386c75a8e2f1d4a2fae7218be70d212f8e6538819152e335466b81f119721c525eaca9d019a0a0c2ffca9d0bfe09d22dcc5b91539092612482c895ef21b408b87fa905b295c3c289a913ea1f5a318c001037a0cf441640578c62015c54a41fb8726234455041f583ea07ec2864a0b91ba25e44aa48878b9e282a43fc88710fe347468f8d1515ee341a5dac39307161e825b9c21116e52e66008801707560bdc22983f295fb28945a58a2c9187174c53b8272916b379c4618de8914f2c0c54b82cb005e0b0c0208afc914b229445a4499893222d2223c499114d0f7e1ef844687970f2c66c4b4d862e336a45acb99116911ae5cc8e9488cf119c4fb846b1b9d20d62338dca8edb119c6e444739caa11ca3b4c4091542190c3b687690e090a3641a828d152520d654b8835153121c651b887095db00545f14251969a094253fc02114fd29960de8a64927b1ea4160877b12792716463865513890e56192839515d92d064688bea8913232c24441898b160622533c2a517a914563c6880c816302c428a8a66960f05745da493b8e1a2d0208dc93b152d043e08d8025021e23ea24ec0bd160d0a1e1418287093a1c9a492c61115391a063c586550d010c8e1918924980311ec17d8936861b0034186419b809e066a16cc31f091a0b624a5c8e512952ffe240838d05ba1aca13cc2791539163e247858e8fd71fac5504b2381922c8a06cc20f01b20e8c40d4bfd8aa20a9c3bc47f78fee2a725fdc7890da21c44366481990c62062474c8e915252fe62e98a2897ef2a54049812497bb1e0c5ee4bf594aa28b256bca95024e2b5c0904bf3947628a25f8ca5914512fbe246848f05812fb63c68a2497d729dc28d4be9834a2a5a5f3ce5308e52f96029802e97c712445744b318daa1b32370c051024d1b3e37086ce891328ec3c28bce81f3040456a80f8890f121c24482c08d3b2a6441a86dd0d3a2cc25eec655143d2f6e22d842e97b3034406982c08187030c5494ac5952a0494562812686ff2294453419b817a066c581437d86fa0dfc5564bd786e210ec30a81f1197117ee54a8125158e17ea5cdce3f0beb2e6c72785f4978f2f1c39a4bd392ce1c8a2f9ca9500aa17ca566c75d159907e60fc82c4978f1e5c3ca82c2978b008400f81411525285e7178a1708e50dfe6f3837f1bd10df66f48de706fa2a7a1bfc37f153d2386470847087d70fac7114bbf952a118402a8126977321043e44b398a722ce2310c8990c412ce638d85228b9b173453d8a9c8fab1f5459c87d28b17162c54c4b4f952a0a7c09241a3833e068c1604b45969e2a4a34ecb450d3904fe271813f028a19b25b6c16f058d2c1668387311a22349a580c54d09b22c14044441b9526308420d4ad38fa62cac3eb43799bce37a406e834b06f20b1c28680911015095e3d4834b00e6202a126c257049a2ab253fc4bd14fd136e269815309b52b3e3ac86e30ea9288654c87df156d237e46d88df0585287e46f86690c9d22060dd800d064600d444044eb826204cc27584bc941b1a244b149eb8a5e2b3a387cd2d0e1e341c688461f92ce23445b7861f058519261c7859d0c9109e613c8ad504e1258e46e89790f410d8654f830716020d8249ec2f7071a24da485c8d116d9220e246893c91030b0432d802e90f70344415482d8f0a176a0e9ca970506074a36fc501178d081e032806901f1080e10182071559059e0b386df152d20ae04d87cc8f9702ec05e82c0831328ec0c4469197323a4a2eec2fd100115ce41589eb0f95094630f89571132177207ac55311f103ce2a684d28113153426d4063952615d42bb85730ad217242e385c10b6e2a7453d8063011203cc5108a15143e094454b81a108ea03d43da8a99152e14cc4168b9103ae02dc16384ef12ce255c1978a9f0a96148a31cc68f0d1a0b0a277caa105ca2b2207aca97034211d437885330d221a24347868d152a244c31c84c9172a210433684e109de2a643e88039172202840ea80f500ba138c227812684a328842e48a9904a1165e08f8ad30241163e0d7896284a32a7453d8bc081e728840b08a99152e2f02044c063059e172454e85690ada15d4079868b0d121a3c3468a950586165c2c782510aea15b403185c9153a0b3c079868b0d122a54347868d058615cc2b48597153e15dc04488970ff5163e50688970ff5) (ReplayFast.packedGroup 6 0x50c09f4ceb9a82316a5c9c599058212845c94cd599aa32a20cfc19f083933661d48cd899d3025420b83f48d871b0c666478b87521e2a673c6550f0533962508aed0581338e6f88cac99c300fc0e94cdf8e2a185203ec07d014e0fda215c4630856190266ec9670f89336e020803f11551e0e3c18b5a840738dc71c8411082a10341014cd981360fca4e9c6e713a61b6c669c7df0e0d334630a8cfc999f185441c4a699bce37a445a88bf155d1d0e71b8e39155229a22f8c7430be133266e38dda94d324bc5344cc79c5633166f88cad1c2d0f7e69e83de9987185467e8d10974f0ff40428ba6997f2f9c45d86911d4a3ad465ec6c700c90b4e17b82d28dfb02141b546c98dfa1b2265dc877146e2a1236cc7590db21caa65bc3a711052cc63768b308647025456240bd809e02f419141f983f21caa483c907058132d632a827e99670e8421b80cd085d165e04f8596996312f42fd46678586199c3404701908a1c045a387a290af215c1ec885906e70dcc6de4a8b8fc22a2a136c85310b1098e13682630c15247e3c087830585238648f87ea88df165c54a4303860611bc711872511c121f620980b890d721f44354caf874210dc4b84bf78dd21b32263c4cb098e162c5fb4c89855609e2640cba90211303e65c871d0edd104655482c71c6e104471c476f8c2a2cf419d47678ece1dbc1644b8d85a20b223c8c09707e900c63c88793171900be018802e981738dc2068e3897af21cc4fa4b4d82ce075a4fbc8e106061024706490789421aca42fc85f0be11b2e4bc895c80b3015c02c44719912241a19dcc8118162f5a181cc0f181632045a6847113ee0c0c19d86cb1c990cfe6078c89067d2b2e6448aca96e332046058b70905f32244174859981e21621a7cc8118162d341a74891981e22422fbcc0f0bed06ae60581aa887f303c6058c81169a10fa42bcc0b1902215a423cc0b1902211a37acc0b19021bd2237cc0f1902302c5a6846e8e3b302c38e46fd9816320437e443b9816320421d437198160dc2185cc0b06151856640861488b33204605845890cf3204433400b9902002c6778d0490c3303c6408c0b169a21822f1cc890bc517c664485f0995b303c7034cab990233b2654cc8119d5010e6078e08805f010c01749f58fbe27d2651c16108e92fde0b387bc96cf0a6409b8bf682d705ac23a43d99902303c6058dd307b1019664482eb16cd0186032806105c532863788b3a993f001c5564c11871e304264ec50d1541326e3d485ee9933167c31b4c979072212642483de992b0bf43d481771669324e0bb8c2297db28e45f64b6d88c625e41fa43d591aa23441ea417d94522d7460840e582fa03941634069814a01a45b64c9188be17a2647cc8b1531323643b8c7082db05b40ae8474991723445f94c899dee169c77c4c879a2e1c3a642c653153e152c19482fd08a60d9a4dfc6f10b4e26fc54d41f5937e26cc28141f383e607d40834c838e322114412493f8b0a162c49f8b5f145124ce0b08932990333843c38ce280cf019c1634c7f9d6238ac630cea11c7e318263ec6911d4913de27b860a8077110401d497d835225f2427c84f0d9101fe04e839100fd0d26160865b0942206a01dc03b06912b461fd8ad107f931ee549808708822d1263cc29f034a0a0c05f85c904f931de6058a95186604d41b84c75953e118402a8a9f0aa60c6c1ae4c0d865e270454f441b8836302e60580c3181919c63b68dde85670acc338478b813a0fca3c4c7890f160b0a639c47f0b92272a638caa112ce182a49dc8991275124624882fd02c52e7e54b8033173d29a6208892914d131be16382e50acd31ae549812f189d21e643c850d18d60b1a5d9c2fd0b4a2eca636c407012a202a635c66d062931a654e878d0f69319e04f8c5c98cb0f7c6938d3c98c70e341604c618bea3a3a62ecc5d07e5317e31f8c0298bb2c341fa4a2d945a288a601c50d16260fe456bc095058d1cce0348ad684931ccc12449fd82c2130a20ec17910410f7e5a683de867f2d3443f8d17067e34ac4458d41111e10742fb876d1126377c1bf8df51176382460189fc8d932d343644c5b969a1072444cb4d111131665a6833e90af2d3442b43d9969a0f6262bca590f0a288a62ac2fd153d192e5508a3b0c9528b65a48a2c85c32a84163850d05c20f524b4c2c102c225a2534ca69058d25a64b4866d0b5902de05b80b503ad0a7654e829d04e1314e17e882301b6134a628ca9d0b92281a5a7c09f169d313e549803911f53136374882691ab0e4c46a8aa098972a7438b86fe988b122c2914bcf91ba2f3a621c477188314cc2914c3f82f6137a037c06f00ea0fca042c3fd010a0fca61ec5990b4e28aa61dc595059e24f261cca3b1196289a61bc329186b154c3004b6b9bc22daa28cc8d10a3130be54a805514892d8e53b88dd1445241e70b8e3111460dfc45d88cf0bc62d8c2f8885f0d8e3ad4752869117ce390c4838b758e4a388a548cd2b0e1e1cc45484a73952a015408448ed84ea17fc5de46439552190c001866c91d71e645398a53145108fe11f88ed11d60a3a56aca391531281e54e8b7515aa281a3becccb0efa3332308c77f153a21045e08b330c2130b64bc872e964b212c37787da939b2c2c4b140dd9bce37a406e8ad88eaf1c0c575860e84a309443cf86388eab1d5c3aa80570aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x22ac36288b294830f74161491d918e290448e8c8c9ae70cbc4b3864097f71d743954ad79ba60cfa376ca3b09e918ce48e8632890f1bb45fd43ad8aa60ba424383ad065e0ca418d8a7711a2259c48587c50c8222c454980c30d1e1a3454a846300aa35cc3cc85db05fa11dc561835f097a0e0456b8bbe9b0f1e3453b85189b0b1e346c1ca3b165d32fe2d282fd187d0eb638583ad152a118402a8386875b1e6442183ad10522a625f8c4a509b924663cc8bf08c67246426686250c652fce3c68bf296d717d46638e3e914737145b58de1195622347178043114632fa6b6c19d18850f7644c83dc9583028415585fa8e3f32cc08f44878e16121a362c71f0f8634f445c87dc890f2a6441486c5021a2a4c3bf832d0aa62b0454a805508c235b423d80bf054a29cc617809b0f5205a46b984bc82d3057c0b484869adb2a544a481af0556026c2374ac18efe210c1d646c58d8a172454c847a8d8b11fc54c8ac10aa62a643c686010d1229dc3624ac195821e3454a846100aa154c6b6882912920aac6c1809b08de2a4a6c1c553035e03dc1ae4ac18aa618024a4c1b3158225225eec68d17b931060ce8c409b0325e434487a085db0bb455746678c420a3a25dc5350a4d06d625d8666835f06d40d74c538b32314a6bfca9500aa0ab46b74d7d9d7a1b1a044c171011135ee0b881e68c6718cc33c4b2996522162038c14500e135e62cc8b3a96a72d4c46981170c420f726bbc9670c422572187c843061d35d64b38621085512462cc8490983b2a540968c1c9ae7053c0aa835e953705c42738a9a979f1e644898bce860f053c0aa83069ae31f2c0914d6f952a11842cb4d6d834e14720d7c1af058110be229842e9ad71e3441487f49a4b33c467d8d2515312cbe5148b5f14491fd63fa8b2f0f91349e6938c5a9ad31c646734d5b8836356a6b3ca77191531de5498c2118ed35960b38b829ac7006c00c801d154d35866fa80429abf213c3988a9893ef10fc4fb4d5d9532211c398884e9ab7206466a4ce199c22a5a003ca69000e0df26acc8771155355e6398a9e9aab11fc4e44caf933222aa192c32505a5084e3778213105931265498841051a3124560cb330f910c861908cae882b38e420a8ac09aa703741688c16960b0f7c52fccfb160920be74588951c6220ba004c97714be21340044d518f0a30e2417c37f105d1f6604d880a88a319843ec441988a210625f5c86d120120be5f5882e9a9f1674250857e9a9b0cf40cc4d4b8a02144a36fca770dbe1a344ad4d4994ee29545a089571322263c31c4d4780e60fda552c8410efe311a101ca970822080c5524d4590921cc2470c65711c1350e542828f0c1511ce71f8472833302fc0cc4bdb81822f6a5eaca9d034a2f52685c8351bbd28f66fa8a3c903f342c60b4217842e207a623c6e30fbe311a6a0c0a118b9292e38c8a4a965b2cb43ec4d3f8142176269ec77f13ea1f0a692c8371a1d31261468283189111b654a80bb1a4910ce219846c98932a743bf88410f8d1e2e2ce878a979f29dc51b8bce988f1f6459685f88ecb2c141ef46b998921ae462347638ec61d9455749a980ae1d4a0ccc283033226a269dc30b0e2934e66fa8caa9a6f1bc42af4149989205246234d318a962a7a697c68d0c721c646264d2d930a144a692c09b024d347e5d48b44997b38c47214c598de632b4594cdd310a51fc64b38c7116521fc2361c6c319951d9e6658767199923362358ea50bce3ad44668cbc95ef349474744918026003c2484487802e004c24341ef802600540f74889912e06fc57b46bf837e1e6c35f48818022003c44044679112119a448cc5908cd222e444888a8bc7316444544518bc61142219c5e30865010e021889099af010c70e4cab8086386a1e5c3cb19550c5e18b8caa98b7350c62d4ca999ae32a21a4ca81069100c65a480308c63064c3184ce79a3e2a72497c92f154124a64948aa08e031c0454e46d98db22a5a65dccbb154131e61088c78838b076c0e24c298d1230a25b9cb7315392cc624285d30a492c1e20385a50716114c04b82fd07fd2bb60088aec94ff007c53f4a658326299219ac32f0669264e24289929313234c67346cf93122cc2308c7090d9d11ee3088a9c872b11ec1ca4795891e2c1a301c79513121bb43014c01871a3002072c0a701c934a601c812f03da01240384d258bea217471f4b81952a2ea45c047978f2e19a4420855c82472a5409781229a1331246238d09028132fe1bf8e43197d348e4208d218efe209268fc8410efe1cd268dcd2710912d9e5b38a949a332ea447d46158c2a20da64fca610cd6212c37787d0947b010c51e8be695732ae42394c0b98d614324d8c9b313621f42560cc0b193e1c120eac1d715820752689c45315452f8e5f18ca8995b37cc6564cb385561f222e5c5cb1965343e3988d269a1b2a5c14181990c6e2a9a37ec2fd0df904ee624813b188d33662308cd8925321cc4948c7095bb132c56e84c4925f195c49787ea93530a9413e4933832e24ca340c6650d01251e4a389a905912cae59581289a170b5406e482b810620aa684c0050d71165e2cb8a949a0b347468f87e49a0711ac7524cb388a60c646594b318f022cc267ccce9058d33de0198a9299eb0a343da41eb83d60762640cc81152933be061826f0e6933b671b8e39081b103420a8aac8287) (ReplayFast.packedGroup 6 0x6062e68181153e1c8c54f85330b922a7458d85cd0a96339c296c71b0a45060e2e48a9d0f1a2c6c2e688451302148c6984181830605fc0c0897d0a662c6c69885228a3714cc4fe41818b922a743448a951526030c2ba8577030228e4296851b0af225420c0cb1b0ad214cc26181670306172454e8689152a2a4c0618a9f0f1a15d42bb81810b922a745498689152a12740bf844a830307bc3e68a19154215e451d827f0f7e060400189f48307172454e85c70d122a5454980c3153e15d42b485771636173419785070c8210ac29f81830b922a7454f832d0d122a540bf844a8307060c346868f0f1a0b3c31c89fd14ca24242b341838f5207bc3e68a19154215e451d895103022a3c0c145679472244c517453f953e0cb42e48a9d0d122a540bf844b153e172454e832f085615d42b683f305f9112e04a809b089514b604d81ee8a37026c3e644f78aee0f1c203844a830314cc2b3402f82fe15dc2e48a93078e25f454e878d0b6e17042e68407080a018c3e582c1006600bc28684f70d1a1ed40c0828d0a5a346227bca93153a1e3438c884111fa1f2414688fb176214b45d443c7813607ba159c3c7056619ba0cdc7cb033620ac160444b80c60b020bfcb1b02fe005c0088015120e2a7a224c55318810c1e51c830687fb1eb43ed417f82fe0b7455043538f1a0b0c48986d514950c1e46e8bc884a3094454e42db90861f42128c7190dfd061e33e84f682ff14fc16d817e83032a743c687b517be0a345d8417f8a7e043407b82e90b8e234400085750ada172454e8b1b0b9a259c128817f030e1a2431c8a9510020f0c0ab8a9914761fc420b8a9f08c206044c88512830f259c468895b08c60ff40ab8a9d11a2259c4ad8463010a06041f98a99014223445b78a9d14760d4c280851283032a7c613854b070e0b1c02f85a282ff172454e85c712ce234429f810d01ee0ba42ba856d0b6e170458d85cd1b022a7c54a817f0b8e172454e85cd000214fc17482dd11a2259c1288181153229544b388d10a363524325899112821aca0c0c7a10d1e1b7c51d8a9882ff2cd4613854b060e168c26e88b9153e152c086817f033a310a0bfc10d153e152c1838a93097a030c4b388d105d2005c16e8a990fe2192c4908579168a061c22484e308960a240c08b9702fe22dc16348b992b611841ae804b12060b1c04a83ff07861fc454c48b7849629fa359c6550c3d14fe2ba83f9153d1256221853e862722e445b831287f312543594079814601e41fc47818f022fda0d8c1b117c92a4667d8d171521352e00f8019012a14341fc408d814e02341e84d45871a0bec4004d3d880e025409680b89a1f015c1c34cb38b922fe25e7c5a507fd1b1e20d88631982335467e84591a1e2a62032c6c700c92cde54b870b06ed2c2621a8bda957b15e404187ea846f08cc11b87ea882b105471b4a858a5a1482533c6f51a890c8e54a812d064508f60b3823c83ab075454b4961890a11fc513494585ca24c2469ca95186604d438e48cd88ee1534292406585d6019442f8a7b08650d9654f835f16120d923e1c32f0e062a7a390caa111a62582100c2010f1e2a5a354c0a10d52047a07ec79901f91c7e3cc8a2283b323541c587c480cf07645d880668d6329545b1466183f6100c56446298a1a2b222b2c2cb0ef514fe29f8abc875b295c33087da86a32a6451c87be85db1ac417642bb9d3a233215ac877150a182c48d84cd159a189459b421d95320874242847f1b0d08761a8831b15320ca45498a77065e259c46887c512ae20a432e821d1ae6030c3bf83ad10da22c438582b51afe1dfc54a805508c61c7c05086ef108225143e782bb1171131651d8d4a875b1a241d68689152a015434680c312de18e438f82cf14cd0eb62308a94843b0d441948a9915260cbc53b890b11a21e343448d73152a118c02a8d8b06a20ca453b832f12161a2454a85530e420d4418d832914ee0cbc48580c315322a4c4688d7308c61a2454a80550aa61a3c346878d0cba20a41d68bcf12e625dc69e88b90f86059c10e8cb3151e04b4314866d15361594262472189221c826c5cc8b0b4e2a6c59d863702ee362a390c59905fa33643d4421d92ee1c8410e4d8b8f5212f423648b98fba22e41894d3d8efe20a44b388b110da21cc31c86d11a7a1f0c31287dd13d222b2690c6891a41299e04d87a88c5304b425e838105e60d7a1a8cd8d15320d442428d8686a3363454c8a7706a223446c243519b32363454c878d105229dc2a98a9306a22a646cc882914ee234469086810c5220a46c546298e22187a1a8ca9500aa299c230846f014223445f989dd0b4e2a6c1a880bf018218a430f4351952a01ec1a8812f097a366e33682f309b9366654980c31b1a2a643c6882914ee154c64586890b4e2a5454d863700aa118417e84bd06d21374284835119662b1414d82b117c202544f5837b0cd9365e23083869b2b28dc4898a2495b301ac0f3438187022b626c9c9670c421f126c8ca95097a0b1c04785fa9b1b2a6423f8d8d08f5036e07180db03cd1c7e522871e99672a5402a85f319660d426c7c2f309bd34864218d209b1b17244e04d8b910e1862192c39f064936262fb88928fdb1fb41644bdd833a24c40f34b53893a0b024f7c29513dd08764b38a9912e62f7410e46c596a6350a10eca990efe20a44b7886d043a)) (q (ReplayFast.packedGroup 6 0x2a4c00082dd0d9e18e2287c50f14ae2d0454c450f9322263c31c439385821dec651408d953214cc407868d0d1e14043448a9507262a4c0cc88091026205c6c385db15260a0c54a8aa1034a23542ca8a571456293c0c186eb01190b76550838d05ba046c2878ac882370b74339408d95421b3429e81670f62046c5cf8ab30fae2a045a982dd01190e4e299880f0d1a1a3c344826904ca09740618813102e2a4c2808a950bb623445508c6b15322a842ca81a5072607a43758b4c872714342ca82cf152a2a841c987fb191a060c56484bd193932c64688d94993b0b740c04c8d8b1614425a6c6cd0a7a2d32609ca9f08c20bf460949a7934e3a72625c9671ab12b9e23b8ae697eb2a5414f8cb0969329545fa8b4914452e8e5d1893c989317d42048e3e985b12144e54b1187162c42612c71303bd303e23c890897ab25544af80c312da01e25e6c2fd08c20ffa484c2c70cda24224b7c6f102f61f3a393ca9712de1c9a5bfc32d16fd2f2e2a6848b0a492f2610e8a96976f123c28e4397872e2c225cbc2ad00aa079a5b8c5330c7d01e654984bd00f20b1a578cc4b0b2923de2ca81f68cbf2fb454c4651952e05940f481d48c9f194432f864e8dab0bf447b413f827e1b52315c41b0c550cee5b8833b152d134e17e84d294cf007c00c81fb11a232741fb49878a92138a35cc1cf039204d435c8a9487970f2c66583170656329c6528af11999061e0c38aa08d8b1b1455046338c662a5a43dca67153121966248a9c8d8f21ec54e443b88761b1a0d8c01103610f3e21d83ce8dbf219436f490b94ee242a2bac9870ae92e462ac8cbe96fb365c54f4b5b8a9a35b25abcd6b153905a60078168861f0c3c54a48e191c22a824fccc8d1541124e2aa89f8842b124c10a8b948f4728ac5ab8a248f171e8c54e439d873a1e2a225c71708952d4e0438d3c965b0ea410d80c515c5125614584948adb239c2b643f9965a1f5a1d3c3a707f11aa615586a8923b247455047f58fea2a7224ec32d09392d1e53d8cee9113064c4444b35803a00641004b1d8046007c10044d38b4a0fd20f1c6f103c61d4a08ac115029a134a58dca3915312bde1948a9e920303a4549440d820e10343f8c7f11541075e264890103ad017e1b3805f06b92bae28e8aeb0a4d2b962988b888c1b2894242860c8c0f289424286068dfb2a7c37e82fd06cd18ae607862a95bf2d745114a6597161472525ca9f033a0cbc2a9851c90b33ac44298ea110b22bda4a8c4dd15ca13624a0ca9d0b9e2f52490c47f138d24261728adc920f067454b49038f1a28e4515490197222b7a0a7c579010e19b4263414395262a5c01f814e827f0ca454f413d827e050c09e866c91d311dc27185ac917304b447448b785d222c243dc29f150209c235aca2b0d6a162c63747a38f462d1c39a482b880e0f4a403cb6311ba2d7448c47fb810621ea3e6ca970a7233823dfc46308a61e82103ca9f009a081c1b2479f94ee237448c8b5d16f91e7651c8a268f17020c10b46df8af22eda36aca9f08a60e1a359c527171219f653d8a9c8b3b0bcc29d4017802e0044250859d07e519be66a878f17c519860d2871b153918ae65c8a97194a1e3c66f45cd8f52183a2e0cc2509a516de0c9818f032230b22bac86f179515b63ce8b5a8ad324ec2d782c28a7f1e1c10885028a231e1452b8502889f2a54099844f024913de6cd82c6805f17240178a97153211ea260c2fd184d112e3cf84c087af2a743c688fc879f1b1c1ef4089858e19b404443c79c8217d2071c0e309790f0e558850c8307234455082e50cc1060654a87cb0582013c084402f805e2a62035c06b0c5505fe54e852d0dfd00be0178a9e829f2a4c5d884bd11f501e60438b44805f01e42e48a9d0b8e053c0178aa1152605fc2ba856d0aee11841e38157001e112c27b83ff05f9053e5068a9480c723745e6402f8b8e01e446e85c9153a1e342e68a3b005e29545178991131e18e4031880712221e82031ca9d0f1a237451d8a55145e263c4c886390c3d00be2e380790b922a740a7802f1636152c411815918a60bf451d807911ba172454982e9153a1e342ba856d0b6e170423084eb00c602541ff8921080e31c2031c46102fe15d42b685c9153a171c2e68063058e055c02582cd013611b41288b870d12225c4aa414f941a2a5203cca93005e05fc2ba856d0b92171c2e68079029e060423082fd19b202141e74181947623441748a9d0f1a2a543448c4b0d6624020a7c5c700f2234401785c9153a15d42b685cd0786177417e8a95163a1a243d04079952605fc2ba856d0aee2a8403c8461078e352c1e740799542171c2e48a93005e0ba454e878d0aea15a42b68b1b0b9a2a543448c4b108a1bfc34289350b2a1e84231814f03020cbc2888b1f00f2018c3d4808307ae0b3438c85010ff60bfc62e878b03050f5e62982fd00de20121e7c06302ad01e6550840700f20f4a0c1c0a10bbd060654a85cd1636172454e878d0dfe152c299852c82af1ea45a9414f82ae053c58e402f805e06044b38aa0830300bc4b685750ad2259c1eb840700c62a4c017896d153e05fc2ba8569079e020c3d482c1093a2a542e48a9d0d1214cc0c1402f953e15d42b4856d0aee060446888dd11ca2a8429f8a9508c2352c0318a9315920f1c3d4802e8a7f060447388e50b922a743c685cd04a1) (ReplayFast.packedGroup 6 0x2a5446e868d01860a7c60e8059047a205c084891317da2a62084c54b16e2169427b405b953e122c2e481a51391016602c8c73153d016602c8027101e1ac202cc98f132218e2013c059004e00046978a98804f016c0138a9305061a2454a823d01860694084850d02162c0c0198bad11f5042e11e81090a1a016c02c8689152a05342ee8a9e821301640a7805b00b2009c54982830d122a54347868d0186205c0d28b030066043c47d813102660444085880b080a04242d385990b3e14dc4898bb10e3e1afc2ca4109834a317417f81090b8a14dc5d8894b0219053e3448a950d1e1a3440b89130d3e0b0416787950d1609520a6c689152a1a3c34688170b4e1664489869f07721c7a086c6bf058504260d2810d16321524084410d834a14842b58536821314dc28f405b80b21a3c346881711aa0e3c4898bed153101660138a9305061a2454a823d101e200c061853308ee300431f805b07220ebc0a78337076204544fe812d00b20b0202dc02715261a2454a805b0b9e24b202dc0c3004e300429984770c7e2a4c3448a9500b6013c65c83cb1842106c4318cc111a632a46808c33026a1dbc67e8d170e1e002c43f868f0d1a0a0c11e880f1006205c725810d04ca09a43fd810900420b945898969022a053c32f83c9167d042654a8a930a6611dc31f84bd058e04246368ac7153d0436013847715c1016e549828308ee17242cc8333125612f419e8059806623ea013c23d0186205c3448a950d1e2a4c1418533029a11dc31f850d00b217242cc838f066624ac6a280790436009a02cc14d08ee14cc0278cb907961a24619830b10c633043378d010566308454a8a93026a234c3b78cfd1a2e1c3c141868f0d1a002c43f832f047a203c40180c3102e04340a684770a66013c65c83cb0d1230cc1858863198219bc68082b318422a54549813511a61dbc67e8d170e1e0a0c347868d1c96002c43f832f047a203c40180c3102e099475e816d00b2053c13088d50722016c18f83b1066909861598a9305061a2454a814d101e200c2998477047a030c0278265102e30cc1858cb910c6330433783cb0016340443f8e4b0d1a1a3c610813511a61dbc67e8d170e1e09a475e816d00b22a6431f832f034a1fec1308a930b4a107458982c1097a0f42130c30d11a22fcc2d389670856317a086c49504c204341c6867284c318fc65c83cb18660c2c4318cc10cde34046108a95152604d4469876f19fa345c3878283001621fc19782610c7e2a4c1418a95065e0e441d7805b072223545498a95029e0cdc21e83b115ba0a5c18f42618ce62bfc1728059022a01e40138261012a2862339ce4b153219cc4688d6712ce257c2d3846318bd19ce31f850d0cbe3154400465f9532169475e830c804f2a4c19784bd058e23ec6368027083e0ee616082cf0b290ebe17283af00f10cde5498335967e2d140968968863f18fc2868115079a107c07d405b93ce0ee401389fd0581016631f8a93152a2bfc17282e7022a12f404a88fb021217ec0138059066a016c19b430d9c1e3b9431f850d0bce3a2c54984091c46053c564830d19e234942c58dbd18b6222c3b6831f11463a742808bae87a3009c47d431f9a0e1cc464b416d95323b9423b863f0a1a179c74584091c460c7c086838d1a8a33c46928dbd029e169c2d28c5b1116323c683876d1c1e0f443988839149e21242808e9d114505362998817034a197c0a68689152a2a4c24e8a9e829b05b40a685250b922a64246416d8d122a5434f82c1034a203c3448a95102e1a343478913047a0b3c247868b0c7226ac12a894b02da2c6c17f850d0ce6289234fca93102e0e443fd8a9904361232339c38f1001197e2a58a9e891b1a3c34689131a5e23945f643338b320e3c58942dd871e2892159c689152a0e2c22b8c6d047a203c40b894d05662a4c4a6868f0d1a1a2454a845706660cc41c5823d101e205c48989ab180609543fd879512290ace299847718be08c408a4255867a197a11ec0c315260a0c5478c4e8337244c51c87a2830710d403c41158c7e2422046c58b0b0a2462027c04f0a660694466408988ee15345618a950c6e022425e804980920422027ca930d122a54132808d08ee15340618ac3022a013c46885c9011a11dc40b86370b4e2fcc54c4115897a29cc54f404f809e2a4c3448a950d1e1a34134826504ba023423b85330a9a203c40180c31012205c5508a9918d618fc0cd868b03f6237416787fb022a00840c184e505ca18dc573858b0b5a131c2d3896f047a0aca0cdc08d08ee013c299825d01861a24407881716b60cbc31f8a9518d62a4c6058255083e0c8c63782c70762066a12ac079004218dc1188c6e822b2a8454a84bd058e06045a9811505ba1f942d3858b1406095434f42318b4e16a20cdc5a905ea2bea027c68f0d1a172440788171962244c5508a99009e2fb208ac12d080e35140c0404f8462023440780c31026205c12e826504d21a2434788dd0d1607ec54a891315261fec0278ad51879013e1678a93152a15345898115059e013c3788827153104560cd848d05f635142e08c0a809f2a542a6811505820604027812d17b915ae23287788aa314cc466450f8a8e1544556408d8a1e02321e1c3c307a502360468aa10b92030c4098689152a2a4c0cc8283153208642b5821b18d619cc0ab8a9e8ce7))) (q (q (ReplayFast.packedGroup 6 0x412410ca77102720a43bf817d0b5e1a2c53b879914ae18e4008898f1445202618b87ab8016340443f42f388ee0bca396c21d120d18c605087d48ac305dc410405b8b1a016a287c6f51abd13be3968a96888b2a4c22280fe856b2a5c5508a3705691326385871b13922a5a0acc159099113165508a3b11c2130a24bc9c71791004600886891529121e54b8161032e27f44a281d48237046c55042138ca212f20f7c86913e900460088a928237100c277405b8a1e27ac2924011953200bc3cc86890d1a1a3c280811b001a003c008805b023600bc23f8b7f153d016e420847f153e11840ab87a900a22a5c243857d08f61c2c34586210376016c4348c070425046e54c81ef02361a34347850114ee2a642628aa10f32295c41484870c721a2c310851310d2125c4098809004e18c432486ef0d761584416449788f62a6208dca970d1a1a3c28084c515421e643778a0b023614cc24b802f000225f431d8a9e823718e438c811a8ac31ec42b041ef953213145508013002a223423d8a57098a2a841ce809b03de15ec346868f0a0229dc54c802f0f322a5c29988410dde1aec366868b0a261ebc3e4871b0c762a7a366c7170d9a1eac3e444c58d1a2a6434784c4872725f41c943cd886a0f32532c02f14f6361249bc8310ff9214e54a80bf053e3072091ca95017e048a261ca97159a1c2c4148377059218942b0867902ce14d426147c78f922ccc3e343318a6606743a842ef8a6a14c445942d788ee0cc416b82ee8c9300bc32446d18b4e166451344058a9a10122bfc71b0ea115f616186d10afd15de2e48a6485f332b46e9885285a710dc5ed40f781ee15dc1978a990eae11ec54b40f781ee0cbc17c862081ef2a6410c821b0afa15ec54282c116a2239c19782d305d203dc54780f70caa24dc5504a8f926e192a169c32f05a52a162bb832f0c1f06ec30742f995320be46398a9685f3086c2bb82f91716183a30ec84b0dd2187217cc5770afa15c42bd85af15da1c0c17c854b17e1297e17c853a949f067461a4a49862e106c4314a3f8ef62722512c6f10dde122c6bc44c591a2131250ccd8716be359a505c58b0b0a140428844d782e6139c26b4a0395021074160472797de2cea104c5cf0411064e54b8193031e27b4311872693cf0a34414827693bb10cc2e98418924f030c13587348a7b1ba429e45a19c6e249c71c4469853e152c23485a10ef126564658bf292ff1644556497186361d5a496c545150917a615785e8925704bc025812a83630b043d48033036124962ca85da91ab2a742e78a7487f7235446883fb080e2a821aeca9f05ee0d7248cc1a50bfd20061fd88010142169c3e7435d864e0d720e3c1c7172d245665c878f105523ee5488cea91af20a467b8a968a87150c2a48aac8c9f239c327462b8c5620e2399c15518b90bc628682f107f50da6399836885e70bcc2728950914723740fd8bb2883f107c5a2488d871e0b0419e87fa90ab22346e98dde9093154c0a7401788c2027c17b80168e2b106c38a483f85d2130a29cc5390a450f7e09680950255043e54e8d35021e0f7a415ccc119a9209e5508107159115be2aa85e0879b2bdc4b8417d9082265208dc2cf0a7a209c36682c1152e059c08d41558b4e07ec2b7817c80d301a425e815507991a160108023003a1614607442985260a8455642fb8e161c6c6218a96836b17442e78734835306a462140cb952a115c5a740c79532169406385a508ee05e459d8a9e818f033454e80c301822a54422878d124a2a5c29980c7019611dc48a83ab0582000417d8c01154206d44bf881c836b2a743c68845018629ec2148b470d0a1c5c38c81b511ae28fc4ee48179542231c30544918ab21242403c84b0cd61f42401cd151a551e5602f8ba68efb20fc42a8aae8eef1b8c60a476f98ba2a82387ca9f091e2fbc3d48029070d1b3e6658ccd0ed61dc4557467b892e27020a6c77d029900f654b81ed007a19ea1b0c06b06c11a7e1b583688ce729dc505466f809a07b40f3465f8a960ca428e463f859227d433187da8c2f25645aa895684d709ac24084830cb62a4a135ca9f0c2e2a6431f826f04d6272231fcc29152d185e54a80bf15250e362c2838c89e302dc57344ed8a62154c294416b8a022d220afc15f02d50aee5f385f509320aea275c4eb09da13c45d445e195d6292428e45dd954216144c145979542021c415457f93c22fda29bc6dd0e4d14860178bca89fb2a842c582e71739131e4278730880b11dc3a843d1890a185a033c54309c2254201cca93152e006400e803900ce313a1e4c63f022a0ee60108078875f152c2458822871b166427e433790822f1a11ac7d7046a1f3a19ac1b3186d0cce19785230a962a7a18fc1770b550c364c28bec85b7063c3108c24856718b43ae84be84c30b6c64487d084ab1ea44e0423d8dae334a0b6c0ef01ce2e720a7c7a90a3900d60648035036105363bb8b8d040104ce19e857e822323745a4410f84222a646788a5e821b0a142f0410b952604b463d405b853e165a013c68f004d016617284e5098d009e013805b00b2296411e880f0186202440b81a50d1223745b18807152a2a4c48c84850506162c5b885331212008409688fb00662a7c2a589cb0a46099413483271b2217ec1c980a11a6d016602c8a9e8213244c5f640598d122a4c23b802700b6) (ReplayFast.packedGroup 6 0x36f462c86f31c2e22e441740d588ee152c18d8ae480eb152c23b86d508c22a4c05f829f012e04b409580511a6a33c403a8ba31542031c4b38e0d0b4a223465c83cb06de247c47d8a9119d62a646828cfb152e1e3c65287150c2a319441a85f705fa0c6415480291c963af455480671b7a371443d81131526169444680bf053e01d41b7854b15322a5c23b86d508c2025c096812b00a22e8c17e802912a213a429a80d5064e142c28386c681ab2a844b38a3b012e118417e83190b4a152c1688b3b0de2035460a81bf112e21b4362411397120cbc3d4834d0f8a2cb46e98de714f23b946ed8d3904ee09c44dd89e719c60a145c7841306ee385c26982b5105d035655089671096262460a89e10eaa0d9c566875d0ca621cc13186470ff101d62d28477167608ba014c02910a62a4a014c4770b4a2a542308b3b153a00a4036823880532a4c014832f152a031c06a8aa112ce29dc30b4029952a11842d2854b005211a42f482af153a29ec03680750a662a5c5ef8a9880eb152c23b8523152a00a42d285e908d22a7453d86d280db030c07d8a928053152c17e84770a12019c014806d01460294205841313d61acc2938b890a4606340c580ff01861b4a036c54b08ee01d404b8a9505fa00a42a584770a1214cc4f58a9702722a4c4298a9d153220a40368a9d152a118459980c3024a0aac1eb406d80da2a7203ac6b317122a4c2a585a5153a031c04b8a9508c20bf41ff81fb09a611dc36a8b3b025a2a6406a8aa10cee12845f98a3b120a243c4b387e712b615e4061807514fd035654a812d08c2025c2a584770daa169459d8bff16a61f2c03ac227024901b653b8c6880532a5423080970b4a0bf423b89510a961b545b3813704960a64090802900da2a542308b67026e025c14c81210052030c17e847712a2152c36a840701aa07ec03a82c1022606a455082d108ee14cc25184a9153228ec549892910a6130c54e41a98d662e2429186d281ab11dc2a584071542025c17e84610b4a0fcc46384170daa035457482e90fe22a6206ac7cb152501b626983ff017207ec0368579127a0b04550811301aa14cc25184a912ce07145498853153a131454c40d581861acc5c485230da5031e04b85a50a960bf423b85090daa019c194845301aa0ca423b854b0daa1b8432f8a9d05f62c6c2e881a9163616f42e185d10b4a11dc59d86f1111a114c1948d0f0a961b8432f8a9d05f62de404b82fd00ce0e8c5e780a5014e104c5a08a97040a2a4c1d180c7051208ac40d41a9835216945838aa108a6025c5cc8325073e232c1748aa30fe22a620d4c2c103522a5c5ab8a9881ab2a5422e8b47152a114c205813907fe03541d54b47968e2d9c0638a92968f27ac55685bd0a4d08ae11582c496832d5c54c4b1b88a60ca42d2888d1a1e11dc59d86f10a961b8432f8a9d05f62de45838aa1012e0b4417e8aeb152e2b343ae875910e6191c46889670c1628ec54c465f86520bf423b89510a96173c06c8b890cbe12941928b8a8dc3114c04b847705fa169405183ff1636173c3704b1b8a960ca423b86d5012e114c17e85a501460ffc1d581a9152e2a746148a988dc3052c32f40d5952a03543704b1981b22e2a33bca950a960bf41968676962b0a1452e842908be1de257fc26b0d122fd454945298b9211fc2944af38e2e3132024ca95025e012256ac48508910cd62e783348837106c66a8ca915e61c52238ce0d15423a742384ad1953231943984ac78efe2f02559ccd516ca0c2a547cccf16ca20024a8c54b12a11f363e680df099d298e4f68a62950b2a7c3d48c1294cf2a7c17e8c7494931fdc54b4a438b320bf466c476f97a61efc3b74537952e27b429b4a3785fa118433a461792ae185c0fd8bb28ee71dcc5664675953e1ea433a82c08aef32dc2bb4a0b8e2a333a2f4c4650bd114de3118536877b01541de4a0390ee259c45947cf90821f3a30cca9d0d1218624fec54d17b9271e54e80110f321cd2185c30b19aa32a45798d3a9293241c6608ca9122a329c69d491f952e32943c78d5a91f7219c47d48db903220dc43f8803138d1b363668a9c8357241c0d548b99bee32aa42acdf719ad010e6fb8042906b20d442a487b906a37823b6c76d10a9218e3b68de087970f2c67f483987963402005c3cb00150c5e18b8cfe906f0c5c6804819862e002a19dc33b106d200619d88388ff70cec67e441b88362062384c41b10c50c2e18588188c9f14d42aa85268afb2b44400442f8b9e052c21741b7836e25220d1c1a3140514f648f857c89db0c6c2764337866e2a7221dc43b10f50fee384853c863323741fd420986520822169c31905a515ce341864e879b0e2c1e644fd947613f21c6c38f071915ae45c8a9285530aa42b5431d948615ca01ac31d00690b6e0c882da8ac30e443fd41ad91ba299a0cbc1970ac103e607c8a9282d306b40b44117954224ec08b8beb0585116654a8c33026a11622bac89711b615d2190c5c7064114de54b88290a6d25164c285109123251454e878d11222f044a28a77153922464a28d33194e0cac18b800b19e233fc43f889119d62a4420d8be291f721fc47d4919850624623d5ca491a6a1eac680889119d633c454849c799d622424a2c531153e0c6c23b854b171123ee47d8890920f0c2c431488d82f62c52401cd070e62200a082c12d010e)) (q (ReplayFast.packedGroup 6 0x239c3c686891852320c2258a9711ae059c2998b8280bb09ac0018a9900ba1e1c1068af5041e084412d82670f52286453b8aa1127a0b2c02380670d1230a454b8533185a1ac430089cb00ea239c47285951906112c46b8d65152501d6614868914ee09ac0fb87bf15262a5c5818033173e0d6c1aa8bb10936127c62e850d012e273a033ca9500a20f1202eca99000601745508075101e019c50c407580ea12140408075090a29dc54c84c91052348a040c9cb152d01d654c805d1542234451d80030a25019e008800280bb2a64001805d004e2a5c410405d80062a643c68125143229dc5ff826b00ba2a54230809f053e047c01b85fb00ae01440338075090a26442808595059a2a4c49f8b8b127a214c3dd815f120203c416382e5173901d6135805d152a118414f809f023e015c028800315320494033878d0d6201d454c878d00ba2a54230829f04d6027c08f805114ee07dc61d807f152501d62308c5d06b20d6c4108be90c01019e16d8a971526069403f8a3e80bb017403f8a9280bb2a643c6812517fe09ac0018b8b00ba1ea4160804700ce30a454c4067952e14cc61686b1125a2b84300854f00ce0a0c549406784fa0a4c03a844b00ce2a4a03aca9705961e3453b826b0b2a23dc54987bf173e125458181650936127c083835b06aa0c5403a406782ce2e7a02eca991852003c5ff8b8b147e2a5a014c02904122a4a014c05d00ce0ca455088d1000600a454c8a97034a29dc6c28d310a51019e02e8a9712822a4a02eca930b9e0ca406684770052147c0a581bb03722e242a2854f010210e40338aa111a2000c54c8a3b0172000454a805d019500062d78aa11476045c2b4857900022c6205cc2cd0caa2e2c04ec2df0649020601484770652173c066842f0c7501d63c882c680cf0824549405d95422344229809f15322a4c098843101d6164c06c82c105ee0c941ff82e9081900b6146882904e500a62e783290bde052c2a582fd0b4a2c5c229832900be0d9c01485a50a960bf458b839505ae0c9455082e9094a234426f8173058e025c54c8d130fe100a65c5809d01b20ffc051816f0cda0b1c0b984de80070bf42a5847712a200a4336807500060174016845300bd017654a84610096027c1b4402d9526000c17e847712a200a4336854b005a2a84468805f0b4a223465c84611862252441c854b08ee0bf4033850900ea113458a845f08c600b455089671c1a392c00184d700520374179820112a219b400586d50bce3a7475e80d5171236f4299852f094a12a44f58ca5049a10a47458d3b19a202e465b88831dca0f6c1f58e3700ba09ac0618d3516ee2b5a02ec2fd08ee254403a80030a96118c5c484a50b4a135c17986d5005219b40338509089a2c5422f89eb0a5e10a405c888307d204f459d805d05fa11dc4a880750006152c231802d171212942d284d705e61b54014866d00ce14242268b1508be27ac29784290172220c1ed8e3707d632dc772888d197211846188949040214cc6528d3b19a212a4745824d01aa36f475e88391c1a392c06e800b0bce3a74577808114ee34d46e9833e8103383472587a10d12374c69a833e80bb020411182c500ba0d8205cc4630cb6011c54082c1013a020457789bb15fe29dc3df4081918609ec57f87a0808f06ec023402d800601d417e847712a200a4336854b0daa2ffc03f865b1716011c49e400380ea11dc2d282fd0052152c4a8866d0a121b5459d8067065e0c9c19687a906522a0404e80b900061134549807f0cb60c4458a8aa10102259c3e28a7904ee08e2001c54b08ee1b5403a87a90006031454940038b4a11dc59d823905fa152c23b86d512a200a43368075064e1ea404e80b90a12019c54985a505fa000c194809d064e0cb4540832f0a9601fc1888aa10102259c1b787c514f209dc138828d162a2a645c7837706f6051451d864709ea0d9455e84d3005a061408040b9952a118414f8bd9006d01d617e847712a200a4336854b0daa01d454a846100be2a541938d71152501d62d28a9d0a9611dc36a82fd14ee1a2403a832f0f522bdc33982cd013a1dbc47287190e022a6203aca9d0d1229dc2a582fb0e022a62014c5a50a960bf404b80c7005201d454e8689035a29dc04082fb0e022a62040ca770d120cbc339876e80eb00a406380970b4a0bf423b84d700ea04dc55089670d1211dc2a581ad14ee1c8c5c48533152e30a454c4075803216942a582fd08ee254436a8b3b09ae0204297807517fe143408980970b8a2a4c043813d017208a2089c113171601fc5494113829e01fc549407581aa36f469a85a5111a32e400580751862252441c887f0bc602042998a970f1e329469d8cd1190e33ac3b68e0d0bee031c17e847712a212a474584a51c963af45e284e916761bc42a586d509ae179c5498a990226152c596812082273b9461083cf022637142e9887b1ba6376c45c847119c6354c60a41139b7a2f1455483cf1b8a21ec0898cf10a1d04e6196860e826f1a2404b801905fa16942868b6d035a29dc3d0412584221922090c7a90aed02062d28029018e0bf423b89510a961b5459d806717120c9c19687a91526169404b81ad17120cbc36a865b010201fc55089670f8a29e45408121050a09dc11c4121950226ec04b81210542089c09e887c8243025c2d28c91027a104c05c82288227) (ReplayFast.packedGroup 6 0xcb4286811f11ce2394128411f9452069c08f40659c963af46998ca7065629ec3c6805d03ee236c41b880319d61db42fb8e230812224c0178ee5072a3a7474585e706fe22ec0328eb51d4a1a445f38e431c5e01d43b28cf119f5047e17e85a715f6047c18241f18d1200bc53d878d1916234428c835b12ce2a7c2d38477048a35d430f872305fa309c26e842d0f29032e04d8c5c80bb2a545338ebd01962a842048e231a662a5c0f88ca718660c2c53d8c7719a21d941958837100633ac6de8e0f00ea38bc72188db0eda371443d805d07ae00bc7728395033a1cc46838533080a392c15d8abb18b2213c6788cce819729ec3c68a95005e0e545498c8b11a2169c23b80cb12ce2a5453d8a97033a14cc31b8b5b04260cbc215895701860c8c56289310136075454f8161064e055a1caca97072a067423b854d11f22a7a1caca97033a15443c68413108629ec0178a97152606740df840f1542295c344861907fe2d6c6b1832f081607ec6088b2f13660e52205ca570816239c47282508827103c55084091c46383c69987311a0e329c1958819110a36f42f18c33061620dc4018ceb0eda17dc449802f14f6089c7458a9703e231dc668876500ea38bc72184471b8a3b941988e4b17ce1a4475e8acb1d1e17d455d8c59109e33c4667440f952e06742a888d114c910362a98a9e88172a842d48b1f130502061498081109d05360a68764863b29bc18e43ff8efe210c49a43f3984235721f5c1610f510fa653d855087b70ef454a43d79c4622844498e2f0812383403a41838042007c00c8a930182060a1eac67f0b421d8c3b443c18a82042c08a43a5812e101c1fb431f88fa0c7a1cac7af0fad0da623c882286c30a3460542dd83f60b7217bcd110ff60bdc668435d87420e9457e435b91b21a021acc38b08ae300a1aac023004203621a9c1c10386305a149c1cf03b6305a103c01900360362059c0b3033a2a5c414878d0e9606da0feca2908ee169c26d40bb95562b9a059c29301662a4c54f8d7f14ee07f447288e7017507f618684770f4d02ee317874906a502ce0598057027d02ce0598843052628e43c68a77044e07f41498a77044e1e7c059868910861e345498935153e07fc10388e511ce02ea0feca97105234840fe8711041616542d3860708ee04241668c95153d081e17e855914ee28e43c68a9305e628a430684770b4e0cb40c685c1060a13740bb811f174e1ea4041820683ff2a8439088d116de32c205dc7490c5e0d4a059c355153e0a4c53b82270ab22a542308a390f1a2a4c02b835d016602ec38787cb02ee210459d89270b4e07fc10540b385262a7c5498a9508c2015c53b82270ab20d7424e8c130f1a1d2c3a48745091a1cd40cc8a4500e602cc05081a90f9e05dc2d38b3a86ab0a4c1aa8a968663153423b833086ab29dc3c6874b091a2672113ca57044d0cfe10d867a856b180c15a431d92d60c72192cbc5103d0c663f0845086231fbc38342f7963a3422149c2f7152e20a44f686dd05250bde0ce8d55153d0bce23083c10f7d07f60ff81fd10490b6e16d8bc885bf242c23f8a4a85b735544e484851b0d0b5e43a899e858b0be470b41c799822aca0bac175038e11d215ac595147234b2157c78d14ee0c1a14cc7311a4d0a4e54b873b0d7909f619485c7124109ee194840e84ef13442d6427399c621520e2caa111960712138c5870995099e54d84f684c7211c68d425b9a16074203acdc500e905360a68cd0849b334430a424b8b4a223203ac87b00e908be6788cce8457122c37b4227930a240a111c5f11d7a1ada105c9031452239c48942059a6a09ac69941f7908a23f4653841a83a72344517406390da018a0e8cd3916d222e20d0c7251c4638aa009ca9d0d121c02007c013001e068451f41c58dda2a820dfca970a6619420d6c54d15cd06a654f854b146d069e1978463084e25520c6c32f12da10944ab418b900633cc548418584d617ca0b9cdc510c505be4ab832f0eae2a7a0b6c47f09d9059e54a82a514e503ce0bb80f282cb29dc30c414f952e20a459b41458a6a233209bcdc70de5048615580ea823f05dc089c39118c503f654e80bf151903be4008ccf178a1b0a075ca9d04f62bbc13b40e78a9a30fa06ec1a70cc22a5a06cc0dd153d032e54f83291825017602e8042818f106c48a8ca681730bf42d2846118cd026665c8948810305346674075917201766e98dda808f2a5404c8055097a02ec2fe40338d1219ca014c00300ba174c2e48029154223446c28a9880530174134826504d600a4033803317462a4a019c003006601742e48aef04ba09a40148a95013e099413583c500962a6450c848302be14342fd85d3008e2a640018820808f2a5c299816103a22a4c54a809f17ea011c07780e705ca0f5449f4047952a027c5fa82e502d900ce3c68a98805300a402e826915de09ac019804700ba174c54c878d0d122e92023ca97083900ce5d18a9280532a64549800300ba174c2e48075061a1e3449f826b065a011c12e8aef18522a5c2998033176202e4135832d008e00a402e85c918522bbc54b853304ba2a4c0198bb10a1a074c03a85d30d121e8458180030b7e17140438b3f18522a5c422843d01022e2424280fc81730b1c17286c08103025c02b855506b62db42c9820b0ddd01d6001805d0ba62a4c165859511ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec69481ed025e067429981d502c22a5402a85590a460d2c23687a880f72a5454f8193152e2a8402385590f1a00e446e8a77033a14cc5b8863d0302008409687510a4614845ea8463030a01ec06187b50646296203dca95025a0084299805500f201ec5628443087a0a6c158808f07d623a2191c039153e1e3446e8a7714521ebc6bf89110fa90c7600f83b88307007c010818317a90c3e4988d7b058d0c161fc89d109ce26fa0c9cc2910422a5454f847b04d60a940d38a9508f60a94135804900722a7c54a847b00aa0a9423b82e103250bae18988b085c32a5423083f108dd0b7e2528ac885af2d94415417586162d940ba42bf843a10ca15ec2af0bcd0ab674782ac829b34e40e8829302990aee47888f311610ad623588c4855f1a4446242ad8d223a9a151ce311c8909f671788a084f738bc722426790322212005c00b11090976433888484b7206443f424b801621fa115cee5119d089e77282ea843b3b9442f420b92aa0a8c4ab41ff87862a820f8c54903e107f60ce855083ef07dc54e406d8d1201b20f4c2bf057a22fc3f4861b0ca504362df810c82cb059454e41b78f8e2a720d8cac7153906be0cc833a806b1e4c2b9400d801a00d20d5c25b153d066620d87fa83271564133417b98d60f220bac1ab19a902264a182d7059101962fb8894808f011c01c80650b8e1e7a032c089008e2a7c10e8065152d02ce52c89948113011c01c8aa1153e05d454a80b3011105d619483970f3d011e01c82af008d024e3bf884114c21bbc6b487b5143e19a41fe4047807228340c98a9f0332011c0cc8a95055a2a7c02a819314ee05ec2a680390f1a28e446e81fd13fa024c230846e808f15340bd819d152a2e5c0f482ad00aa1274245853b0b3a297c4fe80471272024c0ab846f02ea0d5c6224199807228343bf803903322ccc347868d0415066654f8a95032600e43cf8a7703321dfc42080390cb21ed439a873f0e2e0fe446f87ad143e084a0ccc49d0331066e34488430fed06662e481b103320c9c19f4193952e20a436e8193007229dc54f8af90e16189427787610e6e1d7c39e873903362a5c41486dd0326175c2ba8789044d066e0cd821d154206dc01c81af141a2a520dbc829063a00e43bf847b001206dc1fc85c909161f7418989f5045630340ff419b83361e34346899c844f18e44ce41af8916297c0bd8553073a06bc5cb421394b2159a105ca5911ba159a0cdc78d033507fe43a8965116102264bc8088836317246a64089952a1a2418740658a66067401c827d06520f44527878d147229ec3d14039807211da02ec5350a49013e04182e08073017401c8aa100ca2a7c10e8497152e0cbc194804f1215019601c8aa100ba01942e985c90b9e23445f685150f1a263431c81fe8073082c54b882900ca1b740c9805d15261b7c53b8039181a06cc54f821d0112348431d8711096a12e42ca8b1f1739022654f805d036200e4549826b0366022431d420b80ba00e40d9855083632a7c0328a391a5a239c47281b100ca28e44c2805d0a2200e40d98d5483632a5c29b82b4832f14ac2a385248073017403282690b92174c113854d032e28e4132825d0efe09ac54f823105fa210c105854d15862a4c02e826b036614cc0d88c290071082e54b88291a421c4c388820b0b2a169c0848635059a12a43d48be0832f0c7c259881080cb01740328029153d0436297858908860432032c21300ca1e3402e81b3032e1a24549824b032e1a24549805d00ca084c1358aa101122a7a125c24b0d162334167854d152a2a84134856117121ea454f424b84d615345498a95054a01245508a77153e2b0c0d3818084632a5454f80e71509022654a82a5009215345ff8461077a069c0f8809b0111065e53b819710521e340be418198de08c427b40898a5614bc54a854d15ce02240bb859117520602109c197104107c62cf8778834f118402a83de832f2a5c0cb805d036614cc2068524832f069c02e826903662a4c0df806515422a5c1418d630f1a09ac0cb884303622a7a0cbc05d152e09a40cb8a9300ca2a8454a8561150906c60cb854d17fe06c41c8881515c6028427b8ae70b4e25ba0d3ca9f0f1a295c0d3884300ba09a401781b315262a5c1418d63037e29dc2998065154209ac5ff8449065a065c0d88113102a2b8c05089b10d69069e02e826504d62a7c54a80e10779039e04d83bc812f0cf41c6406580ca087454f406580ba2a5c0278a7711a22a7c5e9844880bb019402e824b153d019653b8065012e1c2c5ab409780ba2a4c6bf8a9e80cb2a7c549878d00ba069c3448a77152e025c0328aa1130a28e416e80e6834f01745498d7f153d025e04b8c2900ba2a4c6bf8a9e812f2a5c0ce83e903e22a8454b819d00ba15343c68a93034e310c04b86891542039c54f41a7952601746bf8a9e812f1a2454b853308ee07ec5868391127e069c54f84d3065a24f404b848681cf2a5c0ce81bf01ce16941d28cf5154d039e23b85a505ea139407341f1952e06742a8878d005e286208fc9f50759019629986890f1a2864017847f05be09ec54f405d88f62a5c02e819d0a66233202eca9f152e01740ce854d0636310a02eca7b0f1a01746de8843005e0e5454b854d1526207434483ff03e22a84707806506622a5a032c06514722a7c3448a97033a11dc0df8b5b1ac6) (ReplayFast.packedGroup 6 0x2cec17e846102ee317404d8a84849303f41468249036600cc15282790b4e2a7c17e846118ba026c2128c128493322c51384851662270c3498535065e259c54f805505fa11841af8147157e194c15d88b314fa21cc1244541802a174c22a453b802a28ec0198a75017e0a941b78785053a23442e98b2f1966169c5d08485153e2cec17e8461015e31740398a848a6f20ec31f451f874a147a294c34f06fe33141dc80928877127c21d44f386fe13ca290c485171108a61148392812731f41578092856b10247118273084e2f9c24c8cc5056914561bf851489e722ec27944739c5628cc1bf8b9b08e60afa28fcbe7057f0ab415f45159176109c279c22b17ce13cc4ee42b59c562e6c27c835709e9089e15a8093893e089c04942bf857e179a289c7dd10762dea1e4ce2b073a0f245cd849909eb340c464822b09ea106227ec49f04390afe15a82be89f3340c464822b086613d610e849f0bcd13ce26d821c857f08ac24f82be89db38ac1e344db98fa127a26bccc518fe088a125c4d1049513561e5824a89a720e412544d1832620e2265c1c7107109361268ad0830f20ec0c34067853e019a0a9c57502a511e609b82c4808711e45ba8042878b2a5404f83db13520f12262c7f313b61c1a1c4c6af164e0e2225bc49b1d6110ee24b830913ba3ac4111434f881211e2158ceb110ba31820f4c9f505921b8c3ed41c18876143c6e3834e832b0d4c14981e8823f070408f41918322065201cc2b10b3e00e20c9c7090326031a0e3c099120e071a113ceb5044d127e75a8d7c89373a3c471422b9d7a08aa24bcebd0bc909f66b0827c8087010c13e44958bee09f2248cd6111251236021889288fb358444a4479808622520ccc199190d11c66688c8685f30be442a446b85f23862234cce31c31060e42b8a9e8047272c54f40198032060a00dc01b00450c7600c831c8337066c54e4465951e18aa22cc459152a30cc09a8198833f08340cf446392fa14e222fc5c10df9117660c861088b71e143ce445594761e140ee445194b21e14202444b8eb61d7c3b9417582ea031a221c01f003605c40d643e988c2015418d869e86db0fa42c8836c886328e4489850280cf019c54a442d812a13da06bc45b01ae1aa2215c5d3046110a62c58908884b0cb421287a8884f388c2048a32884b02bc393441d87f206a2202c4051445104e46e8a5906ae2b7c14e440f909e33c419d440d8a960bea205c54b08ee2baa0f4cde71bd222d40f4861b0fda2aba202cb5d145108c623b89ca81e70f6c11882fd07e203ca09dcc33152a2cd409d43ff8dde0d4c534883b10590ff60cc8d1087f30e443ec43eb947225121f4c2fd0ab213520e7c5a71a81047e0e78785023d0f7e42085f887af08542e64145836605121e9c6630fc21f521e8c78514ae2cac56d43c99c46102455c43c380c6306208fc6ef1096047a1dec6ab0bbd0ee61ce8be6875b15142958b8887531d0469f8c2e874b2174624439d881232f2187c4f309f22ab2011c01f00460c3a1cbc47701e90e5617e859909bd0e3e3368d8f058d0d5e2e9867c81cf154c0d9835681a700bc6aa40d1952a0a9406880e680cf034c033438d862e096a1b2c54b188506560ca879b0bb50d6e5c583578f521802192c3250a1d0cfe3cd861c867732e419d433d9736354c663433b952e32943c78a0a866311540f8432383722eda09dc13b0a1d0c1e4cd8cae818f1c24063407180e20b1a172c8e510190b6e46e8c56853b237452c8bf883bb29640ee41e5930a06720eec8cb1451074e3f28bbc81f3379c6f48353052622d445f80f9128d067651d878514ae074a0b6c08309f905a6590819c812708744ee407185ea21e2034ca9d041a0a7202dc313180900560198015152e2a746398a9e802b00cc0348a9d002a06cc2e4809302da2a7c2a9805b12ce0cd423f860116fe18ec60683270a6a0cf413c82ab14ae1e144688a3b06021f14538807112ce296c04b4071928e27c41898b7a80b711fc0198a9d153e0b6c0d985c900b609e2030cc2110c1016e0d985c90c760a541538aa1071e065c2c2810d0b1a016c1728b21020e165c22684b707a6020c12a816908ea17745dd81e503ba018403842e595420e3c2e481b3032e1614086882685b72a7c0198a9d0b92086410d857b04a9016e23f805a82db00cc54e85c9036605b454f42d78d06306a14dc83d0ff907b62ad81ec847b25d44ae401580662a742cc8a9f092206cc2e4848b075e2f2c4248b7f002a0ea4251813283db0a9c648419d820e11341bd82e283270b5c20d418593ae06063ba823c81030d54040415398320c1a07cc83d10a22aba078c28d114d02ce4778a21051d024e54e821118a101ee02080f880d300cc54a8a9d054a02fc27f85c91412086c2bd8255153d011e07480f10bd900e62328556806700e4019804700662a7c396802f05b5011e53b80b2806711dc0c98a9700722a7c023819d0a66154c31e87510065011e0238d7f153d011e03d8039193e064c03d80390efe2a5c5508047153e2a5402a8a7711ba24fc0ce8533037e154c31e8449139200bc3588991131e18e423080ed00d2121c096818501262a72034c32715421ea43e58083168a12f403482e506ca054c56e408f94f6272203dc477007201ec4bc868903262a5c46e854d033a14cc37d407b88ee064c54a8a97153e)) (q (ReplayFast.packedGroup 6 0xf440d98317100633ac3b68d8906fe277c6328075156a03e4213830117ce06fc19e804681c71e146188a950616038c65341018f0a038a07cc7850042383c2048e2307d63a2c52b83d100ea2ad42138be7008e2e6c7158cc501f2305c5188b6103e903ce4258b7a81b707f400280150f0a2a5454b80db01c716bc00d40db953e001400a8a950366154c300832f028a2d6403440bd98620c2c17b8a9481032ad42048e230356109c5f382bf173638ac6628081058901a654b87850c0a24ec42585690dde14045bd88690a221ebc3d8882d0c4a16c202dc4911c1e0ad2024c9670602188c1ee88ad11e6016a023c2ad0bce089a010c8d11b05001605f82a5002a00cc0028021152e29d41b785d300920444023820d041e01a454f4047808e0122034c7a915a9012654f8461017e0a940d38021152e12741418005036600541f58d63037e2ffc299850d07f225a2010ca9f0092008400285af002a237403f80bd1afe25e40348111131e2c2c3d04069817e06cc01985d300d2039a024c021008f2a7c00a80050492011c088848514aa23741f587850b522cbc64f80bf054a01240d9855300aa069c23083db01a20ea45ff80a107de15743ea811b0e721ebc3d882c709de036c299815702ba16b2023cc9f036600cc2e980fd153e02fc15283db02ce0f9c1f78046817b173c1e64021800a00541f58021153e02e2057c0bf06de08340ab403d8ba6295c3c285db196615b433287b31649008654f8bff000a005401e8483090a1e1452b85af015e154c0d985d316b229c4300835b065e008406840af803628b406880bc807b0a9405f8005153e069c60480150f0a1bbc3988d070412392c5ff8e8b0812388c2d7878f0492383c09a81b3006634d407a8dbd060200f46e9801b18660f6c02480d1120e028413385d90fc6178c426883b14d2223c6c4837f184205d441b818b19d602bc24e853312d102f62b28594803724ec00d40af984230cc6de84091c46329463b83fd18ca01d42138be7055e08ac4ee821d093e0ab45cd8e2b08f2213c6788cce807b00540d98a9f01ea0c046de8785000a1bbc3988d070412392c74584091c46092470780bf054a04d40198d350ba62d645388a75181a33c4652825d0656178c18b880319d61db46c4837f1ba6008461983db061602844ef85d90fc63084632883b100201d455a8a69109e109c662826d0a3d008618087850b5e24ec30285df023e212c28082c30d321a945bd886913ea0c4c56686250c89006e3028924800b00540198a9f000a2a5c53a8785003611dc010401b800a2a7c12481b3152e0a0c05f8033054a0dbc2a6805500361e1453a85d3034e383c74e88d5017200f406c80af152e15346b18477188213dc1428ae70a1a05540bb825680430a0c01040af994e00cc69a80151d16179c6788104800b06cc0028397153d001623b8a9f017a03cc002404f94b2116a002c9ed002a28e436e830111ba01542a680bf054a06cc0198a590f0a104c228827901fa29d46068a71051a1a7435685b10af20c4c02086250c4627d4218800510ea0b34459825512da02bc08081e701c62c02010c5d3110e237402a854d017e0a940d9801b18820cbc095804f0042021c0968bd5083e25e42f9412b817e31aa079c0bd14b223743c28033036604ac07e85d30b5202fc1528a9f00aa15340d3846105fa05c45be80f306be141c335884b18de25bc56c41ad873a0194279412b85021e1405e8a59021a2a7c46e80550a9a02fc15281b3034e118417e817103e204ac2e982590b5215845be835f150a141c18f8c6f06f6138a095c54d05fa142402a817108c2069c31d819713d62ea4590810705c604ac1bd83f109ed02f654f81b3072e00cc0d980bd01fa06b428b8c12835b00cc05e80bf054a2a7c05c820908c2069c00a854d1d3a09247078d3517fe2b0c06c8cf1057631ac60581ad02ee10720b8c54d02e2036c58042bb8e62341c652832b062e247c4018ceb1c4610246de832b04ce178c3b68d891c96277c6328173056a374c55a42859a5201c2082cdbd0e62392c68384091c460cac13385e3062e200c675876d0156362428a40bd854a2a7c23081f105fa02fc0d380550a9a06cc1428281017a0c6c1f4861302e2036c1b640bd953e02e41418ca5065633c418b8803071a00cc69a8ceb08ce1cc41048e4b1a0e02fc15281a7002a1024711854d1d3a09247078dbd0eda362423b8ac3017a03642e980ab084e2f9c24c84f5173638ac662891f13be31946e98ab4817b27041938281050a0a9423081f105fa02fc0d3854d036614240cb8a5d1752041c59083f905c606a41bd837511e902ae69c8dd30ce1013e209829d16e210a201eca97050602fc0d987cd088202f426782d9007a00fc05581050582044c0274249802a234451d82490576174c5978784857700cc0d9853b01fa00541248a9714762a7c02a84610576121428842bb8aa606cc4868a3b138218ec349832f12ce051c55f82fd06be194c15d88b114fa2f5c55b42498a7609242a0854d002a28ec05f82a5036600cc13c890d01fa0a3454f8a591872322c2428b3114d629c44e1888716fe14d41938a81028e03cc4b388d1100e25e44e2833f0cd61cbc39f82530c66245a124c53b0a9a2a5c00a8a3b11a206cc019878504921e1451d88d11966005451d88d10ba62bf424285a7153e) (ReplayFast.packedGroup 6 0x3a2c0828e2306f2057c71189071a0e099c69a80d51b7a178c2f384091c963a742158ca519e20c2c18b818b13be33ac632876d02e612441bf809317ce109c1398dd31569057e0ad8e0f19e20c5c4018ceb0eda36241bf809317ce109c69c8dd30ce1057625a84b9152e05265e883dc820b0e4404180c5059a01cc00684770a9a2b0c08682fd0f0a392c0028a9511ba296461080b302b62c7c2d485ed03fe0f841f2840105022ff427184dc8167003406a8dbd0e62001461889071a0e099c0198d350bc633c418b880319d61db454a866b12f2005452c88dd0a9a0bf423b85091586179c08684090f0a3a740d985d314e22cc42158a05032e14d454b8ca50616277c632817300ee2004427813705f20d3c1bf809317ce32f423c8e0f12ce2afc024810504860b0c129824f0166245a082c807152901de0a08c99029101ce006847705fa00543c2854d0366057c03980771d1628e428185a7084a1374254852280ef00345ff815f00e601dc23b80150f0a15340d98a591aa20b6c28185d30b162764292835b084a0c7c1f2815c80ef388c39880051862241c6838267006634d406a8dbd0bc6179c0868409002a1e147258e9d152a01dc2a682fd08ee14242f380d50f0a3a742e98b5914d629c421589d9194a10942cf86d119e228ec5188e0f000e041203bc5191c1e01dc3c285191c1e388c39889071a0e099c06a8dbd0bc6179c2048e9d0f52109416789ab19e2165418b880319d61db46c4837f01262f9c213807518ca277c185893b194d01de5ad8ca5061620dc0c58ceb0eda36241bf809317ce109c03a8c6519e2277a039c731000a30c44838d0704ce00cc69a800d01aa36f42f185e708ee0bf420480150f0a392c2a68e9d036633c418b880319d61db40c2815f00e601dc041800d08ee153456182fd002a1e140028a9503660cbc0b88e8b1472140c2d38a5909ba0fdc5c384a9096212b420388cd17a234342e9895907f60b945854171801a03546de8731000a30c44838d0704ce00cc69a85e302be33c418b880319d61db403b84770a9a2b0c2f38409002a1e147258e9d02e2388c1bc81a702e2057c678807300ee020c062800d0a9a0bf423b85091586179c06a80150f0a3a740d980331a6a174c5ac842b032e32940828e0f14761b440f683f7077e14342008a5d1561069e28c8e0f1b120dfc0498be7084e34e46e98670830b18042918b5b0ba6329416d85190616388c70789df1b12319403a842717ce12640498e8b147212a461e84dc82e3003406a8dbd0e62001461889071a0e099c0198d350bc6057c6788317100633ac3b6807708ee153456185e7081200543c28e4b1d3a29646a882db0a063084707842b0b16329408d830b0282277c4008c6502d7213c03a84790359057e5ff800d08ee043417e80150f0a1534019816b0ba6171428c815f1d1628e461e82dd167613740bb84e1096212b432d882705020a54075415f802a1e140b585d30a32383c0af8e230e62001461889071a0e099c0198d35001a03546de85e30bce10247258e9d030a069c5ff815f02d6174c00a87850a32061432d8e0f001a153423b8ac30bce035474e80331a6a0e4457181af002a1e140b585d30a32057c006854d08ee2b0c1c8837902e106be06c8b5b194a33c408241a78f522d6c652830b106e062c675876d1b120dfc0498be7084e01d46328cf113bd0616707800d08ee153456185e701aa00543c28e9d036600cc69a831f02ee328c2c78cf11676329425584af0b4e041460882070c5105a614a816913dd05c67078e230e62001461889071a0e099c0198d35001a03546de85e30bce10247258e9d002a33c418b880319d61db46c4837f01262f9c2138d391ba619c20b6c5a7194105ae006854d05fa11dc2848bff021a06cc00a803304f214940cb8295054e27bc5908107089a05ac3c2808307222bec2f68a3b0a0505ae1ad831f094e163a0afc00d08ee043417e80150f0a15340028a95036600cc52c866b1aa20b6c28185d30b1609e4292819704c20a5415386f1020e2cec26c815d87da0b7a0adc8d119b904ae52a8c39138a140207cc0210f26364a073c9630d0e23744b1868302d5036e2a981b302b9003606d800d153d036e54f80db000a2a5407388e711ca03e4241820d126615a454b40f991ce036c03f87a9127a0b2c0298b230b2a14041fd8a9681cf00540738005152a03e444c803c81f3039c0028a950ba6173c00a8a57145a263c0c88b0b0f4225ec4ba816d07d6121406d820d1266329454b8cf10366057c0ad8dd30f0a32cc51885a90042383c7258dbd01f23a2c3988c31006634d458f8c2102561b9c0b884af172105c65ce85790e520614282412b8812388c483838d0bc60c5c1858a9119d61db46c4837f0ce2354c6848d39035e109c6328be7156a04aa0b6c01501b601fc0028a95127a0b2c01e40e781b601fc0198a07041a039c54f40f9800a2a5406d8a9f002a06cc0198553066a03e42e9815d940e18040a2c20d041e1ea2095cb6b008d036e0028a95193e036a07cc8dd022206444c789cc81c7237452b87851aa2259c4e285b70a01036e06d8a9f001b005429884410366154c18d88f9001a14843bd816d0a21036e6788015000a036c2e980e31ba62a7c6838c31120e1cc413380331a6a36f42f187850042383c2e78e4b0812388c1f58e8b152a))) (q (q (ReplayFast.packedGroup 6 0x38340d980331a6a11dc0fe88cd181a2a5c652853506022afc1958a5b062e0e342f18039017e03140678a9518622a7c6e98a710616036c64d8a911a0e33ac4ef876d0ce231940e8849506fe011452b8785147607d41e882c914fa0c4c56940458bce15347118e8b1d3a0c7c04984e917ce28cc3bb8642807336f40198d3519e207f4652832b071a178c18b800508ee303400a8aa11476259c46881b3119a14d452d8785152e2afc180852f032e179c0068e231c963a2c3988e0d153e374c06d8d07100633ac3b68671009236f40198d3519e20cac1c685e30eda2a7c17e8005002a2a8451d896711a214d452d854d1c46392c3c28e0d051a051c60b82c9015629f424a88c10ca6088445e821f06fe01147118e4b0f0a28ec0ad8a7106261f0414d823f0e0a17541768a330072140a022ca9508c20112024c0fd04ea2a5461882ab052a0a9c0ad830b19da29c44ef8d8918ca0dfc0e88a3317ce024c74e8a5703ea251c476831314f9011602a835e8073268c5f38e9d012500360028aa111a21e1451d8a5912c2008c0028aa111a2259c3c28a3b14b225846068045006600340d988cd0a5e00540028aa111a21e1451d8a5912c227642f38dbd006634d46788ca506560e342f1831703ba29c453587251c963a2c3988e0d1a0e200c675876d153e374c19386710072038c74e84430836277c63281d1156a01941bf809317ce32f46628de91aa60c4c0a382470e8e23b201cca9f05fa2a540688167054a00e402a81a909d60b846494045817e030c3658a94801b036c54f4005800a082454f4005801a00140018a9e800b001454f404191ba1142002c00d05fa00543c2854d000a2a540d9847717fe01cc0418041131a011423b854d158606cc197832d0f520c7c0bb84a9096212b42598b3b119a2cc440885a702aa056c12c8405159230ec286893b1ac5011630085230ba612a418f84dd0582169c16585950809010604180730e62001461889071a0e099c0198d35001a03546de85e30a9a0bf423b850917fe2b0c2f3810d081200543c28e4b1d3a2a540d98e8b009218042918b5b0ba6171429a852b194a01dc1858837031633ac3b6804d008207ec022830b19e2277a022cc65020a383c4c48c8b02b60eec1d98d930b4e225c167824509ba196c160813d00a603c407f4041802a00cc69a8005152a30c40068e9d08122ffc0418e8b03661534024860116b63294086847715860bf428485230a5601dc0268907061620dc0c58ceb0a6a17142e980730f0a1cc46838e4b00f623444c48c8b1b26169c1678241048a18dc26e87950cb60b0409e844d008a2f944f58a5d13de0b1c020807d03f101ee06a8dbd120e099c2f1876d16b6329418585e70812383c0828c6519e2277a026c0d51b7a1cc44838d0704ce178c1858837031633ac3b685d30bce392c22a8c211c1e0ff41b88cf118ca11940b540499d16020c39880051862241c6838267006634d400680d51b7a178c2a682fd08ee142456185e7021a10247258e9d152a005419787a9063e05dc67884e116760c5c03b880319d61db4026800d01aa36f439880051862241c6838267006634d42f180830f5233c418b880319d61db4086854d063e11dc0bb8b3b0b3e04f4167832f00e6179c2048e4b1d3a2a540d9801514e22cc42158535152e329418589df18ca02cc1f681051c1e259c4c483bb00920ecc161824f00f622aa059c00d01aa36f40198d35000a30c448380830f5233c418b880319d61cc468380150856329418589df18ca05cc2a6831f04ce178c3b6810d08ee2b0c17e850909c201dc2f384091c963a7405d800d0a9a020c3d4831f036601cc59884a5094611dc0bb8b3b065e1e147258005152a0f946108ac9138a02ca05dce2318422004427813705f2123428a404d82b6383c0268c2102e901364ef8c65020a0fb4086800d0a9a0c7c23b81771676167c09e85a709c20bf428480150f0a001454a81b311ba19ac1f28b1f145216a455580bb159201340b484a50cde079c24388070faa1d8439f87b10f5e13ba082ce231b1201d428a408380e611dc06a854d03660b34041839102ba148c5ad8535152e04147458913133612d425c8148820b003406a8dbd0e62001461889071a0e099c0198d350bc605745ad8ca5061620dc0c58ceb0eda06cc2a684770a4614ac30085c50ba60e4404180c505fa142456185e7021a00543c28e4b1d3a057c00680d51b7a1cc40028c31120e341c13380331a6a178c0ae8b5b194a0c2c41b818b19d61db408684770a9a2b0c17e85090366148c2958077152e18042e98391059a01cc2f380150f0a392c74e8a9511ba2964335810508aa16a461086211c1e046c1fe83711ba6090c6328671156a05343e985290fbe354a0afc15f1916169c31b84dd0f2a113452e89ef100a03ac1df8d4682bf388c2048d351c1e36241bf809317ce109c03a8c6519e2277a0aec39101060b34039800d0a9a0bf423b8509158603540868005152a06cc197815f122626644cd817113362664598842b02b905c60ad81710b8a06141c88083018a043431183dd115e25b42f68aab0a1a10040f983811562158c52e4185952e0a0c6b1850d0bda25b421e8cdb03d505c629289cb02b9057e19783910e62001461889071a0e099c0198d35001a03546de85e308ee153456185e70812392c74e8a95002a) (ReplayFast.packedGroup 6 0x29c40308a95026a30cc51d8dd300d22ad46628e2b04f62f9c67880df8bce0abc7118d3b1c1a1cc46838ccf109e09b442d83c7055a127c24b89dd04463ac424d8c2113ed01862d7878512ce262407985690c42018206dca9719723294195878f1056341c38a8cc281a33a2c2f3837f055e388c69a8cb9194a0cac54b878f105631f424f849713ba088c7588309173638ac6628ab518ca33c44ef406994ae1e146f48069062608dc3ea40b39b7a32941958cb9152e1e3c4158837031633ac3388d3906aa1c540a640819b7a001465c8ca5193e30cc69d8a970f1e341c69a808119e2333a04bc4e90eee190a01cc5d301a22a7c01c82fd0166388c20485e71d3a11dc6de800519721cc4683800b194a0cac54b878f105620dc0c5888b14ee34d4675876d0f0a3a2c7258dd30ce2025c65c8ca506562a5c3c7882b19e2277a04bcc65156a12340068be7084e09cc05d809681a3015454f40bb8a96212c05a8c171aa627542d38c26816b17e43bb85a709d21372059c037152e2d645358a71015600e42f38e9d1d1636f404b40ab931229643c28967067e25e433586210e5e01843ea4097994a0cac0028cb9152e1e3c4158837031629dc69a8ceb1ba619c420487311a0e002c445876d1c962a546198135009234ec6328ab519e2333c42782f9069e00345f38cbd08d630841ec406190da0baa01cc061006e2a5c51d87850ba6374c55f8e8b1c9610247118dbd000a32e43988d07001632941958a970f1e20ac41b818b111629dc69a8ceb0eda00dc51d8511131e020c619804918ca05cc55a848d06fe29c4535806904e6109c5f382bf173638ac234803904d9024e3ef814711d9018601b8dd314e229ac54b85d314ae1e141e980690e4a29dc69a8e8b000a2a5c51d8511131e020c54a8e4b1b7a32e43988d0700163294195878f105620dc0c5888b19d61db4619804918ca05cc55a8273069e0dfc69d813519e2333c427826d08d60e745f382bf00c22e6a041c9890ad100de54f80370ba62a84039407b97fe01fc5c5807a8103131c23c407d850606944e5800f0bfe120432d407b952a02fc03386c680ef17bc0a2827880e711dc5ff807f0b4a0bf45c58c9b0c7608340bc8b95094e308a01bca9f006e2a842e9805480d30a4c60b83ff13b61dda02ec4b7044501565ff8139012d00de54f80368093026465c8a97194a1e3c69d8cc28073001465c8d3b0f1e34d43988d07109e33c46674037954210246de800519721cc4683800b14ee34d42f18e0f1d16392c21585e7152e32943c7832b105620dc0c58ceb0eda01546de800519721cc4683800b14ee34d42f1842b194a0cac54b878f105620dc0c58ceb0eda2a845ff84090ba6383c7458e4b00722e2c166805d15422ffc5c582cd0372196c0dd811301ba10ac54b854b08ee2d6408685d3000a162c502811b00922a54034850b17fe06e432d8b8b05fa11dc0868a9508c2158404d825f0bf6113c0f8846f006e364409888e9027a0d3405a80df1846158c4bf406988c2158404d852704be17ec227852b03e204c40838aad0b222f3202ec511131e15a454a8c33026a34ec678824d199e01d4427806508f20dfc1ce8c2117ce0f641d282be807336f40028cb90e62341c0058a771a6a178c2158ca506562a5c3c7882b106e062c675876d0a9611dc550840916b2174c7078e8b1c9617bc292832f0a6a01a46198d3b1986319403a806506fe00e428889a30eee374c02e8dbd0e62341c65c8ca506562a5c3c7882b1a76330c6328ab51c1e20dc0c58ceb00ea295c3c28aa11d16392c1e98c17198a0e745f382bf074a09b44278cf1199d0176678808080ab3a7402a832b105633c44ef405598ca01d4032800d17ce0e7402a8aa11d3a32941958cb9152e1e3c4158837031633ac7458e0f1c9636f43988d070016178c3b68409020a2964026405588f230cc4278d3b045d014e59d85ab07da0f9425284a3159101363c28aa1194a0cac65c8a970f1e20ac41b818b19d6383c7258dbd0e62341c00585e30eda04141e9884b009a17e460b404d9b7a32e43988d070016178c652832b152e1e3c4158837031633ac3b68e0f1542392c03a81730a52103c09b40498b5e18843c2884b0ad203cc15981ee8073392c6de8cb90e62341c0058a771a6a178c652832b152e1e3c4158837031633ac3b68e0f065e2d640348c331a76330c632807500ca0dfc5388a6b154228c400a8479073a2f9c15f83a51ba609b414983fe802b32e46528d3b152e1e3c3988d07109e33c4667400d86fe024a002c039036600141cb8a9e800b003400a80051542234451d8721135a27e44b3887711a21e1451d80490ba62e84658899911322dbc0f088aa809328ec23b896710ee15343c281b3119a30340fe805d051e0bbc54b83dd0fbe1b6c54382b70602244c2188a6313c61752006c00d036611dc07a8a9e801b00e40064045997a06841514039866a2a7a006ccf1002a1e140028aa1147638340198d3511a200342e985c50b7e0a745d08cb30042388c24285a714a6293474e854d153e374c17e80031676142431a86f102ee00e4224832f0f52056c068403989c213a42f38e4b1b7a3a2c54b8ca506020cac18b838d0bc6200c0038ceb111e02ac24a837f01262f9c519864303021052006c00d1c4600145508967002a23447258dbd1d1633c43c287311476)) (q (ReplayFast.packedGroup 6 0x195447f407b9096294203bcb8b0c75010e1ab8055153d00e61ab8a9f07d6015201bcc65021e0d8c024402d86ae00e40628037005a0d5c03d8039011e010c03b40c5811e2a5a03bc003153d010e51d8a5500c62a7c16a8853152a0a7c05f814f0eb235bc02b804b08ee01dc2a585a5071e03740f18377135e14fc4f34031829e02fc0a4402d86ae00e40ae8039005a00a454f402d86ae01ec01c8037008600e40918357006e00e403d8a7114d62d6436b80050eb2259c2d78a9f00fa00c41ab8039006e01ec5ac8a9f00fa29c45358a1b143a0494745847f0b5e259c54f802d018a030c064800512ea046c06e863b0a960f5c2e684a7025503264ae8d77065e195432582e9074e2e2c2f7402d953e001465c8ca50e2a049410885af0dae00b44b38621059a195432582e9113a227c1d380fd0b6100b610889bb1ba62a7c23f80050b5e28ec69a86d70a96032406e85e10c7600b419683270f7a15e41a48179042a129c1ca40c98dca1b5c3ac89671c960ddc1c480e913e6269c4dc870711121fcc585823d0a0900c60898145018a030c064877b00620cbc31086550c96227444f872b0a961782018ca9f127628ec4b381390062257428189750b4e046c06e863b0a960bf464d8179041a11d425384de828b16bc36b875912ce057c31086550c96227444f85b10e560a340a2415f800a24ec51d8967027200c4281815f1476140c36b828d185615a444489bc82bf17fc06e8389136d048e0018a9e80872a5405f8919029229b40e481c31a6a001465c8c330996026454a8cf1152233ac6de80bf1232329469d824d02e61eac3b68e231d16392c54f8dd30226214c2308ab51c1a207c0918273008633143a1847282bb2a5c53b814d80fa2a7a0a4c29f042216e44f380dd06ed051606e85fe8063259c49d81390eb21b5c37284c51476306401887a510da2224383860b1162275c4d282b7155e1df42d989370d361a544ae41398eb21b5c37284c50b5e263c2808b0b05ae257435186a712ea1d3c4f989a106222aba095c1790729046e3ac86d70dca13141bb838913e6141207ecb8b005903a66de8a6d194a0cac48a8cb9107211c4675867109a6178c3b681251c1a084471185e706ee0e24418802d13ce27cc0dd81b905421c146a78d890b0616041bf8cf106fa22ec1268d39156a28cc6628be71c5631f45cd843a80f700e403d8a97011f03a40d28477011e2a7a074c07d153d01ee01c807b00522a7a04fc3b9001901ee01b803901fa259c54f809f00722a7c01b807b01f9027e70681c50006019e3928e8b1c96018c6de8d35000a1e3c65c8a9f00fa32941958915107230cc69d847119d62a54678824d00ea0d4c6e98ab5198a32f45f388090bc6223c0b9804306fe04d43ae862502362a5405f829f013e17ec033847f04222dcc2dc84ff13ce03a406e84a10dde19e410b83c50f52193a08dc2bf173621741368c210a1d03fe26382f880c716bc46389670b6e03fc2d788c712ce16dc4e280630ad101ee4638967024a000c03d85af0b6e04ac07fc793078503f66788039000a00dc2e98a9f000600a403e8a971972392c6de8e8b0f1e3294195891516b21e1451d8a5712c203f408380f1152a0a7c6b78057186634ec60b8e0d1a6a20242f188391ba6388c5488ceb0eda19c469c827d06fe093455a8cc51c5609ec5f380ff01ba01da07fc005020e1bbc51d8a7114d6174c725811b16b2174c0028a1b01fe005a08dc511057e2e6c1ea89af0ea5045e51d8657006a045a089ca9f00e503c651d8083131e044c07f853501e1044e4b3889710da350a083c78514762afa00bca9500ce02fc14f8b73002e13fc5c280e9069103fe041884b112e21ac15982c881fb28ec0018029024a01ec288898f010502163b386c310e633a404281fb0fe100e62e9803900c22a7a07ace2304e609f40068be7084e09ec7068cc680c311dc4e5403980c2179c74e8e8b1c9636f40028cb90e62341c0058ca506562a5c3c7882b106e062c4458a771a6a33ac3b6803701ea1c9401c8e0d16b229ac53880ab18660124632807500ca0dfc45d8a3b11c22a7c6e9854b156a03cc1628cbd17ce31f4006849f06d2125c27489dd0eee088c60b885881eb018453b803716b200e4068ce230bce3a746de800519721cc4683800b194a0cac54b878f105620dc0c5888b1a6a33ac3b68785147638347458e4b153e374c17e867101c612540688e37155224bc40f8097075e00345f3827b1c56331455a8c650e2a330a068ce23142e36f40028cb90e62341c0058ca506562a5c3c7882b106e062c4458d3519d61db47118d89153e152c6e985e708ee3a7474580d1001a0da462984e90eee354a071c477194a0cac65c8a970f1e20ac41b818b19d61cc46838dbd1a7201d405d8c6518660122030ce8b1c9636f40028cb90e62341c0058ca506562a5c3c7882b106e062c4458a771a6a33ac3b680391c1a00dc5ac80db18ca01d4071872500ca0dfc51d8a6b14e2018454a81351866374c0348ab5198a32f45f380f304da21745cd8cf1055a0af42f3849f092e27741118eb10936308418140f39972329469d8a970f1e1cc4683884f19e2333a078c0dd0c75038e7458e4b1b7a001465c87311a0e002c652832b152e1e3c41588370316222c53b8d3519d61db471180391c1a00dc5ac80db18ca01d424a837f14d6) (ReplayFast.packedGroup 6 0x1c0d28d55153d001e0028cb90e62341c005802d1b7a2a5c652878f065620ac41c818b11161e1400d802f0b8a16fc003826504de20a4614881302fa308454a8c3308b204d414c88470eda346c0558088800f006c2df85c5005e00140168d35007232e4652832b152e1e3c4158839031633ac6de87311a0e1c546618c6502e60fac74e87850016222c3b683010812388c725847701762a54619813500f604dc17c848d084e2f9c24c84f5173638ac23c846b1c1e2a7c645854b05fa294c5268509000e2ca201ccdbd000a32e43988d07001632941958a970f1e20ac41c818b111634d4675876d003616fc2e2802f0f0a0c04204802d1c963a2c01c8e8b1b7a001465c87311a0e002c652832b152e1e3c41588390316222c69a8ceb0eda006c01787850812388c0168e4b020200846198e0f1a7601246c48c6506fe01d42138be7008e2e6c7158479109e33c466740399d3a179c23b80c919721cc4683800b194a0cac54b878f105620e40c5888b19d61db401c8c6519e2277a064cc33009231940b98105153e383c2a582fd191614245298a4d000e03d46e98ab4811336f474e8a95081200b47258e8b0bce11dc0828a9f1c1e11842a582fd191603ec28485a7009e1384336804b1901006e3c28a97005a006c414817d011202ac0448005005a2a5c00d88131d3a32e4652832b0f1e20ac41c818b0f0a30a46108459053236f43988d0718662a5409a88471a3605cc005888b0eda0c042048e4b1d1604342f38477020a2a7c707854b05fa28ec4688c8b0a1223ac2d38a4d0552001c07a8dd3156902ae1728d2e8113015454f401b8156001465c8ca506562a5c3c7882b1072062c69a8ceb1b7a1cc4683808918421c546618c6502e6006c74e800b11161db42048e23005a392c05d8a95186604d403d813705f212342138be7093213d45cd8e2b08d633c41ec40bb88ee1e1417286bf1d3a10247118e4b12760b0c54f8dd313120bf455a8e0f0176123415a40ab80aa2a7a044c01b1d3a36f40028cb90e62341c0058ca506562a5c3c7882b1072062c4458d3519d61db43c28301081200b47258e8b021a179c23b808900aa2a7a044c089197232941958a970f1e20ac67889de811331940b981050072383c54a8c8b0b4e294c5268a9f0a960bf428482a9000e03d46e98ab4807311dc2f38e9d0f0a392c0b98a9f1ba60bf455a80bb01e9006e3c28a97005a16bc52b801b0dba27b451c8985145e239c472859500722784311872b0eba02243f087d504660d4200dca57000a2a5c2d78dbd19721cc4683800b194a0cac3c7882b1072062c4458d3519d61db43c284091c4600b47258e8b0156006c6458c331c1e34ec0248d8918ca0dfc03a842717ce011c5cd8e2b08f2213c6788cce818b17e40a3812081572a7c02a402d953e00b454b83570461027e37185f90126023e4258c1e806f026469a803680f7341c65c8ca507e501de4f68aa1148e259c43b86c480e7076c0e481c3109607a2029c13708f20d3c04f403993da00e44f086230db100e622e82c2806331e4018402d807200b45ac8a390f0a1d644e981c303921ddc4f28477132e1b4454f804f8a961be201cc02d16b228e402789ad00720d5c54f8072809f00b451c8b59007227b4027803906ae2a7c039404f80b616bc0018a9e808718945fd40398f0a00e40218a5907a5010e01680051972341c53b8d350dba1e1426880c7031633ac3f0804314221f541198350808711dc0298c33153e36f40028cb90e62002c53b8d350bc61db401683eb1d3a28e423b8b59135a102471186b90f0a1e3c1ab8e4b139632940248c2118ca211c6ae8173026e03fc1a7842717ce126427c8b9b1c560b1455f8e0e807300b435f8a3916b227b402d8039009e010a029c6bf0f0a28e44f686dd1276212c01a82c306322754489894b10de169c17f899f09d22eaa027c75d0c4a29643c28a3914e229ac5ac89ed0dba0d5c4b080230e561c3402789ed16b228e435f805b0191013e0278431133619a43ea831307c622a2021c02d059221d44f68b591472001435f805b0072296460b8dbd19721cc4683800b14ee34d42f187850f1e0d5c7258961004632941958c21122a134438a818b198633ac632876d02e6010c1f5804f1d3a262c03d8b5914b21e140168a3912c21afc5388a6b06ae02ac49d880705861bc41668a9f0a962ffc029807680f72a5461981351aba04dc139834f00f6383c23c839d17ce126427c83a519e20f6203dc967099a023c520405b95421c844fc896710ee199a01cc005018a1d74312802d00723a7460b8cb90e62341c53b8d3506ae032402d875d0c4a1e144f686dd12762a7c23b854b05fa272c39580dd0c7612a426e85ab0b4e1bc403d843080b72a5461981350132132c0c58ceb153e36f465c800b0bc61db423b84091c4627b436e878f1c96152c4e58ca50e56012461085e118ca33c419781730382312c02d40c986ae015454f40c5953e001401689ed0072010c23b82c910ea3a742048e23182e36f465c87311a0e002c53b8d350bc61afc3c783571c96272c652832b1842245426887150316330c6758c650eda05cc24880c512ce0f746e980c913da1b744c488710c420a4450140c9956a2a546198273026a109c6ae8be704da33c424c846b087e13b427c40c5982e36f47258e0f056a374c55a408f92ce)))) (q (q (q (ReplayFast.packedGroup 6 0x144c27d4023810e04b40818445039a072c41f8cda802b00540018a9e802b001c46e802d0f0a296423b85a9021a005414181a50a660ccc0218963100e2c7c0ad80c30d0e1a0c3788023153e159c2e2854b16e216ac59d813d07da313c4c14043800a001c46e80150a6600b43c28477018e179c52c85a91a6a36f454a80bf008601040268a9f1ba601c43ef8c4715821f52038ccb91072062c675867108aa383c0208e8b0e62341c00585e30eda0f4c74e8e4b182e34e42948ab518ca33c44ef404d825e04b408a40438b92008a00ac5e70f0a00140038a5911ba00b43988d071d3a34d465c8a97194a1e3c195882b002a258c19f893b0d06159c6c987151d16330c6328a9f0086172402a40438812013200acdbd1a6a001465c87311a0e002c2f18ca506562a5c3c7882b1072062c675876d0bce001c0168e9d1c9630cc0248c6502e600542e48055153d005602084551d16383c03a801500a500f60218a9680732a7c1a982931aa6305c4fa8304803f031c65c871d0071001e003801f00522a7a00fca9f003e001c54a80b8806b0a7c03f8bff015d007e54f801f000e01fc5ff8b8b006a0b3c2d787a9152e0d9201ac035005a02ac00f8071000e00f403f8bff0b2a0b2c0d14071945a295a01ec0350156007c0168a97127616545168a56806b00d449d8a97000e01fc165893d033d00d600f80ab131e2c2c016859501f2383c0038035186202e201ac0ab003e308469a8007006a329403e803c806b00b43d08dd31b7a25ec4ba8005003e263c60c8b2f146a28c436780991972140401a80711d16392c67884091c46134c2f184cb1a7611c4675876d1b120dfc1268075156a109c5f38047173638ac23c8325198902ae092800680e3007c1f58125000d01864f6893b0e1a188c54a828716e5007e54f8003000d006e2c3858907620edc68f4007800e2a7a006ce8b0bce0032003c01b000e0a0c0168061017e007c03880270f0a21044ce81a518d60bf423080bd0a9614cc57380bb0de202dc0aa80c880e3118424e80bf034a0a0c016853308ee08c45ff833304d2158463580ab00e225a2064cc0b0af901c60438070817b02543998c6c80730ff459e8cc2803f001c141801b00c200b46de80051a6a007c6198039026a02fc65c87311a0e002c2f184cb0132062c675876d1d3a1e142048e231c96308463580bb0b4e322c7078d8919e2277c3158c65109e01d423c83c8817711dc23082fd0a96309c2168c5c815711dc5b88bff0a660434230849d017e0a0c6358c0b07f224f44b481610ad603ec2d6843d052d01ee18c816d13a901c60968c6d088a076200fc007003600e474e81a505061cc4683802d1b7a001465c853308ee0ccc0388cf10796200c06389df18ca33ac0ad8e0f0a96310c2998cb90e62341c00585e30eda05cc6e9801e80e3069429984770666056c707854b1886179c4258dbd0e62341c00585e305fa10247118e4b1d162dc403d807119e20f2a038c80319d61db46c4800d17ce109c69c8dd30ce101860028cb918622a540388c29194e34ec0038dbd0e62341c00584cb0132062c445801b0a9600e40d28283005a14cc23b8c430666056c7078c2100c2349c3b680ab19e2022468d81731ba6007a055c409152a00b400d8007034a14cc23b833302b6383c7118dbd000a32e43988d07001630c426580990316222c0388c29194e34ec61080611a4e1db46c4854b1886179c42582fd00723a747258e8b16e201ec0068be7084e34e46e98670811332e469d808880e336f40028cb90e62341c0058c31099602640c5888b1a6a33ac3b68a95005a006c00381a50a6611dc199815b1c1e152c6218039050602ac0388cf113be31946e9801e815710246de800519721cc4683800b1862132c04c818b111634d4675876d152a00b400d8007034a14cc23b833302b6383c2f380391d3a392c745810518ca33c44ef40898c561ae4077401f8812388c6c4884b05fa152c74e8e4b156a02ec15a820700f6007c278407b8f0a379c6a9834b1506073c2fc40719ba619c2030c0bd14da330a01cca9f0b92001c0d28d5480372a7c01680711026001c52b878500721aec3f28b5300360fac07080bf0a6604340d2828317fe127403d8461093a2ffc3c28a570d761f945a980e11026009c05f8533034a0a0c1de8061176a09a41328561072624ac0ab80b701520bc45e1407b8462171413482650ac20e4c2fd844f02ae1dec0548bc302620c3c2d64071953e34d401c80bf0f0a006c1f58a570dde001c0d2846100e200e405f801b07d61e1401680070506177c1de86a101422ed423b880b16e2302a038c07b011208d43f082ab0faa0284354892b0a96310c23b834d16e201c2044c785000a1bbc52b8039017e118403d8409005a006c0108e0f1c4636f465c87311a0e002c2f18c33099602640c58ceb0eda36241f5881f1ba63a2c725837f0812388c3388d39084e2f9c0238b9b1c56331455a8c6519e2277a03dcb5303a603ea01cc00700360fac2998785005a06940028d071b7a2a5461883d1023e177c54f809901422ffc01c8cf113bd00e601c8d35040a018413488150a96310c23b832d0f520e4c0b08276807332e43988d070016132c04c818b1116305c0108e0f07d63a2c2048e231c9633ac3b68d8906fe319403a842717ce011c5cd8e2b198a374c55a401b8b92) (ReplayFast.packedGroup 6 0x2a8423f84c910821e344688967005a30a44ce8a950d1e1a3409a854b002e0cbc44b8d570c42183c19184bb0a7a053c3748019142a1f440e280a114860bcc5c940179b7a32e43988d07001630a461984cb0132062c4458c21003e349c3b68dd30ce22a8446889670c82204c2a585e710821e346108e9d185230cc3c787311a0e28ec7068dbd1c9628941d782fd1516025c05a8c171a7211f400b8e8b00420dfc71188bb14662f9c63e8030806b31cc54b403198e6127c6528497108e106468d8ab509ad0086488855e802f2bcc03b401599e218aa004c0071542002400a802d153e000c0108784801300542e48031000a00b40038aa10012005423f85c9147623444b38301153e000c00b85af02b6364c08b832f0d060b5c32a87a10d4e1a5c351864b0fd609fc4bd889f1136112c25f86450ade1d3c1644031829a2a5a00ac0071542005401687850042234451d8afd090a002464585a7153e013c27482fd184e374c74e8dbd1a6a001465c87311a0e002c2f18e2312ce38347258031153e001c550801511a200b451d8afd090a1e1464585a7004200242a58dbd1a6a001465c87311a0e002c2f18e0d1c9606942998c4306662f4c0ad802318660264265818b19d61db40138c6519e2277a018ca97194a1e3c04b8777065620ac6a988390316223c6758d890ce2038c5198be7001a32ec4cc898d00b5009e0d282831d3a388c6de8075092a2a7c006823105fa013c5f385c50b7e309c51980970405008e55089670c9a0b944c6822d060d00560038aa111a228ec0048967002a008c54b802701a21afc4f68cbb00b5009e0118a97002a1ddc27483af153d008e0038aa111a217244b3802d034a05bc06183630432086c2e68a9e802b1e140038aa11476002400a8a570f0a28ec2e482d507a22b6c0a3809f02522a5415581bb0372028405f80eb094215c40a88461153d005600a802d000e2a840ce85c9185a2a7a00aca97157e305c6e98cf11c96001c7068dbd0e6234d40028aa101b6319455a8cc5152e32941958915197200b40ce898f010630cc265818b0f1e0a6403a80091c4638ac1518be703ca3a2c683800b0bc61db424a837f152a04d406f4009800e2a840168455005a172400480710012001c55085c9002a00b44b38e0d152e018c0308a950062019c0e24009800e2a842e48015005a374c54f87251a6a38346de8e4b000a32e46838c9f0e6212240f2800b152a30cc6168e8b0bc604d405f80990996012454b8ca5006e062c693878f19e201d43b6808100ca32f41bf8be71842060c42e8b9b055a0af4180878f154207947458c9f1866231c24487311a0e28ec6e98e0d1c9632e42f389af093e002424b806908320c0c02e4015805a001c5508455002a000c54f40159aae00b40038aa114b21e1454f854b0916172451d8e9d1ba634d44b38e0d000a02cc2f380151d16008c19780f70bc212ec00c81c5188e023c0624023800a001c0168aa1152e0c0452c87850e62341c2e488c7147623846e98a9f1a6a259c6de815b019e257c54a8c3312e625dc01b8ab50046065460b881f0faa311c0968ac080473834550872519721cc4683800b0bc62a5c652832b122a20e40c58ceb0eda0194725837f1176374c6628cbd17ce31f424f84970832088c758830917362174079826c80332a5c312875d13fe00f200acaa1152e19744638967148e21dc48e89ed07ba0054550887712ce291c40b891b152e27b436e8721118e0cbc44b85e10a7a00f44cb8777136900566a1895f188e1ddc4f18977030d001e016800711ba00543c68019004629543588b2f1322263c31c8a9f00521e5c35d88410e321ebc412402380460a0c00c8007002a283454a826b11ba00b40138477034a14cc19980ed18d60c74020808d16e22422011ca9f004600a400a40239b7a001465c8007002a2834619809909a6329469d84cb152e1e3c238888b1d3a006454a8135005a392c6838731008211540248e8b1c1e308469385e7108e1db468d817300ea014c67886c880332a7c2e48054802b2a7c00a804d005a001c0738a95003200d43c28005002a001c016804d01ce30cc54a8cf11972329469a8a970f1e04d4610850f000a0054003802d009a039c619809919e232e46528d3b1a6a2a5c3c7824d1b7a008470784791c9604444c28e8b09962a44675807502e6134c2f1876d026e0d3c1bf839d17ce011c1d28a5511ba28a451883010dde26bc4d180090eee008c1a982930a6e29a2011cdd304d9006600a8007005a01340738a95000a32e469a81351b7a30cc04c84d30bc6132c0c58ceb0eda1cc46838c21003e31940b984551c1e01d403e8111130a14cc0d28a5511ba1e145148a31146a0f4c74584851c9633c403f8005002a00b4003804d0222039c54a8a5511ba1e145148cb91a6a04d46de8c330132134c2f184cb031633ac3b687311a0e308400f8c6502e61154707807500fa06942998a31146a02fc1418c6b11ba26143c2893f090a04544d783330032008c00489e9008501fe3158ca7109e04dc23c834f073a0dfc5f38047074a0f646658ccd0d861dc43b584fb0666006203ecc2108aa383c3988d070222261474580e7186636f47258a97194a1e3c6ae813708f20d3c1ce837f17ce011c1d28cf107b101c648c8c790186258c54a406180c2054a026ca9f0b920152021c78512e6)) (q (ReplayFast.packedGroup 6 0x2a54045828d05f61fd2011c2fb0e690086056802b0755007e54e8a9f09822cec2a582fd1082007c0108453027e0d9c22f8343073e0e8c3a8802b015a0b02010ca9d01862a7c2d1836b06860d141a0852d0046022a00fca9d0b36210429c8a48803b121452b8a9f0b4e013c272401b9526000454c40198a9a123c0b140178812388c3848175106e096c2f1888f1b12329c0cc8ceb0ce20ad455a80171531002e2f38e8b1d3a36f43b68d8906fe22ec115800d043a127c63e8be714662a7c03a80030015005e1e7800f1971005654f8075063636f2009cd331526003c65c83cb153a29dc01a88fb152233ac41a8a95026a30cc38b859508ee1c6c2048c21194e2a5c7118e9d0d1a042474585e70a66004c54b8533153a1ffc0618a95152600fc08582e7002a0a2c1448017003a0bd458984e508060c541e084dd0706152400d401785ce14cc5b88a9d058e005c173853306720e140108b38802f00ec18d8a9e802b0e6c02c8142802736f40b9801309222cd409d86f5026e03fc2138447117608ac006821d093e31f45f38e4b0afe152c54f401394ee042405d8dd108ee2dc41ac8e4b0bce3a2c2048e231d3a05cc248837f156a22ec139842717ce31f400b40119526001454c400f800200cc54e40058002001454a8a9f153a1dfc01b4005953e000423d8a97000a290c0178533001e1ea4381400580022a7423d8a97153e001438d80d2800b000454e800510820062002c001153a11ec54b8a9f000a1c6c069400580022a7453b88dd0bce00440008a9d00662a943bf8841091600e423d8ca7065634cc61080c711b632e4268880319d61cc40098a95026a341c619801f18ca20d474e80311c962a7c54b80411d160014020801100022a743bf8841091611ec54b8013152a2a7c4938865006231ac3428b7100f225b4299802f0f8600f44af40059542383439280151ba6213c0d5800500ca01141bf8be7117631f4017849f12e2125c6de800d04da0ac4111404180022a743bf865910821e2c3468212807b289448789110f9d00c60008a9f0652171c23d8a9708fe00c201bc47f153a211401784c9103900d604c81f7186500460008a9d00221c6c01a80d3153d00c65758d308023000454e8a7700022a74018803700221e2a01bc003153d00d60188001153a2a5c38588290f1a06da018c001153a2102016cdd3035500a63bf8bb8804f2a743bf886480470a340db4019953a29dc4e34017845613f4006c43306ae1062004cb4307ea105c05180a5088a182a002ccc908f20dcc662400180022a7c0038209154200342e7878514ae30b44688a3b18e6289a000ca97001a002436b87770eb21f7c54f800704122a8437783290b9e03343c28a5711a228ec0a3896100021c2c5c788ec80030004304864f0e56188c016801880032a5c0048001001a295c3c28017153e001c0028acf0d5e0aac02b8d6f01ae04a2004ca9f000e0ca42e785ef153e001c1048aa1002e008c190896711a22a5c00680310b5e28ec0dd81b9005a18840048017004d00261948c85116e0022011ca9f000e173c19485ef001a295c3c28a9f000e08245508a3b11a2289c5148a97171e253c4a9802d0a02077c02b813e802f2a5c54a8001152e005c54a4019934a2684444853c8003003454f800704122a8437785cf019a1e1452b83d1147601cc01486650002024a00bca9f000e0824550800d0b9e0014468811f002e172c23f80f0802f0014006811f153e001c1048aa114760ca42e788d114ae1e1442586ef144e121400b8005001a047c54f800704122a842e788d1019a008c21b80f0802f18242d989670c5a18bc1648cb50a0100360038a9f0652173c066854b001a1f7c22982fd0f0a005c0038a9f0f0a0bf4006854b0652173c425840b000611dc05a8a96802f102c001860108ee14241d68a9700461ddc05a843909d20aac02783310b4e18c45c0400d800e173c54f83290a960c8c104845305fa2a843c288d11476005c00689670816000c3008477004e2e3c0a584bb003200d4164892914b62c3c57d894f0b32322a00bc0070b9e2a7c194801707421c0c24585990c1e0ebc25184a515da04ca00bca9f000e08245508a3b0652173c4688785152a212c17e84530a96102c00183b50c0211dc5c7814b0976259c00c80171252296c57d894f191500d65508a3b0f0a1f844978a8915f61f52013ca9f000e173c194854b0646102c3008477171e06ec25d8019004e07144b38aa08063041c550400d8b9e0b4c00683aa805b06ec166865517161dec04e402787322c22011c329085d002e0058c648043261c1388542800f001c54f80d4802f1e1403d82c8801b0144440400b9a0e330a004ca4319c9001e004800700522a7a003c0090f1a001c55088d11476259c016800510822a7c00b8d8517e623ac23b85a7149a152c0278b3b05e60bf43788a8b00160cbc5c4840d0eaa14cc25484a3094a2a5c2618301004217aa005c0071542234400280091082259c3c68a3b153e005c23b802d08aa36145f985a716761bc4545804f09ce13940a082fd05e6152c7118d8719721cc4683800b1c1a36f4725890b02b6008c6108a951866031c268801f0316349c6e9888b0eda19c401384e71d3a025c05a8d891aa628f40064027952e329c0428263004d008643989230fe1005e54f80350b92002454f8005000e) (ReplayFast.packedGroup 5 0x21144198af0802f2a640008a928027001c38f40118f32001c4688a770809003e4208799000e29dc54c8a93000a000432c81b1001e28b451588e511ce165438c87810f6e06da007c659000e002c54b848516e1002e48988e7080900260078a92800f002c54e8a5714ee001c0048a5900222d2c2d38013153a2a7c17e854b081a1bfc54a846100be02ea009caa10a322a62005ca9300022a62003c00b1526004c53b8a9d000e2a62009ca930026000454c40138012295c52c8a9f05fa00445a585a7065a000c23b84c116761bc454c85191542196400988e511ce30ec12880168027295c549800f197229640c98a9d108206c45a586590012004428c8aa10e62341c6998a9f05fa169c1798c5d0142108c2da8d530c4e33c46348165036e277c6328012802f2a5423080ca8017002c54f8a5908a6002452b82fd0b4e152c1948477098213743ca838b06ba2a8451d8a98801729dc00d8a9c80132a4c0048001153100266998a9d003a295c54985a714b22a7c24284c102822cec3788a13141e0bf46e980111d3a294c5268b4b00120cbc194831b1c9636f46108841004634cc54f8009063636f454e8a0f14260ca41978c210b4e295c5a58a590022374c00e848509820bcc00c8cb90496178c2688659018e392c1938a930282013c59d854b14020bf474e80c30d121a3454a8c3311a6244c25e8003031633ac00b8a93152a12f417e8e23013611b41fa8c5d009603944948e0d058e104468e82d10015005e33a82cf015202c431c824f003e025410080d9058e012c1af838100d600844b38aa11c1e2a640d8801680471ed43b78bd3031a255c10587f7051a028411d8aa11c1e25ac54b85b50d9e065400b8c33186212f408c8c4f00f1008645882ef03a9007e54a8c5d024e31c40258cf880332a7417e8a931d3a00643d4806f003e1a2454a84bd01362efa00fc31b1b7a0ca47258d3302821dbc5e9809101362a84707820101b22a54618819b002d00265498009001e2a62004c5a714ae2d2c52c8485141e284c00f8dbd1a662a7400e8a93153e13040a08b3b0a96280417e80111c46294c65c88410012392c1798659070e017c163841105a20084344868d00da2a546198913184208e408e84cb038e1c7412583f518ba062c2f180a7125238346758d1d0015008654f854b153a283c5a5884105f61cd2005c7670015002654e8a9f090a13042a582fd08a6017c1638023153e121402784c10a960bf42298795167604fc010851d08420e2c5508057153a1bc40618025059e0bec3e4874d0eaa0a3415c8009092621b443b89fb068e264a012ca9d01860e8c1cf813f153e152c1d581a9004a))) (q (q (ReplayFast.packedGroup 4 0x2a6453b800100121e3432c80051a6633c40108cb903262a446758e0f001a00b401b400980122a62005c799008600e432c8044800b00140054045800a2492021c00503210106002830c80270014009403f800a2cba01ec0050bb500ee5148005800a2a6201cc18f037a1a3419b4037808a0e7455040358a66146c0b081588067000469985e3112236f2006cbe7001900ae0008a9d0f1a001c1ef400d914a0032005c001153a29dc3c68a39000e002c01540318022392a006ce8b1d3a179c45d84db00190076002878d1acd0036006801d045500be044833a8033006454e402b800e16ea013c00118d100960008bde803f00040d8400d803e0032000c0011525008e6788a99001232e426a402199e22a640048cb90795007e10e801d800a2a6200dca9d0f32210439a4005800a2a4a00bc01112a62a6400b8a9703610046008801715390046008878d153100460088a950d12211453b898100360d9454f40119532005c00f801d15321e3453b80111452001a00fca7711ca239c4a6871919cd004622b8a930182007453b801b10821e64003801f080a0044010401f803a162c00f8a9e80432394473894d15421c640da8b10803f11dc00d840d0a662a4c003879901822a6400b8d67004e2a8421a817a803b2a4c0028a9880370ca454f401994ee) (ReplayFast.packedGroup 3 0x2a7c4738a770d1e1a2c28088a30dd61e3400388410d760004366400594ee1e3401f8001000e196435d803d0f5e1a34013400395322a7c5508bff081200046998cf10042002465c8c2103262a44675802300661e347078a77000611dc2a582fd1a0e00ac5828007003e003c39886591aa620d454b8ca7000a00442998029007600340168064801b003401b8cc5005e28340bf8015084d00be54980011a662a7c65c8a95186604d401781c1109e2cd423c850d1b7a00e418d839108c500e60c48a92805329dc00f8a9700021e3432c8a9f001e21040fd88dd11ce239400c85950e322a543748029124e11841b0857c806f)) (q (ReplayFast.packedGroup 2 0x1a001ca99000629dc7258031002e009454b400395262a6454f8aa117fe1e340008a7700060024020803f127e001400f88410cb2002c009803d152e037424282cd0d1a14cc49a87b50f721e0c54a849d02ae058401a81d716a6089411440099532000453b88e711ca1c6400d800315321e340008019152a) (ReplayFast.packedGroup 0 0xc54e80011531000e54c8003003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80400080060000080800010000000000008a0008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80400080060000080800010000000000008a0008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80400080060000080800010000000000008a0008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 101, 103, 107, 156, 175, 183, 205, 206, 219, 234, 243] 0x80400080060000080800010000000000008a0008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
