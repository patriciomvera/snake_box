import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x1a224446889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432825) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021e434839) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb4d62234)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619431843) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394568a5)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac3184b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12222408809)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15623c45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f80e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1d439863) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x20220430841) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219431825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c678cb)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea1941a825)) (.fork (leaf 0x17a2c4568a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x121892)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a625449883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639471863)) (.fork (leaf 0x1ea1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x120810)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1021842f821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2bc4f88f)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63dc79873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f460881)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c638a7)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc758723e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da374668cb)) (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457831) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7506a)) (.fork (leaf 0x1111a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbfd782ee)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xca18c22825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c5786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xced96242)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 52 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e3346584b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x16626c49883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437869) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043e879) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3446788f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1131ed)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcad8e240)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x110197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c4f897)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1b432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x15629451883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c578a7)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac2582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15222414809)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc658523e)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11d88a)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea19431845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xcdd94242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10a16f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x85)) (.fork (leaf 0x16a2b4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de344678cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346284d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de33c5788f)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1c22844f899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63746d89b)) (.fork (leaf 0xfa1b43282d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4748d1)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ba1742d84d) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13625449883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e460881)) (.fork (leaf 0x1662ac51883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd618c2582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2444688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346584d)) (.fork (leaf 0x10aa13) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x114195) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc4087f)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x1171a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc0d7a2f2)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca19431825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc728e3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b44682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x122814)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021c437831) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6584f)) (.fork (leaf 0x10c163) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11318d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcbd9031e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446684d)) (.fork (leaf 0xce19431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d89b)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c63897)) (.fork (leaf 0xde1b43584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc4581300)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234467851)) (.fork (leaf 0xda19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11a804)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xba16c2a84d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16228448889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e42c839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3746688d)) (.fork (leaf 0xd619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0x109151) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3182b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f88e)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c6584b)) (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11d80a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1b432863) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45288d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xcd593242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e26c4581b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x19a2344580d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120890)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be33c4f88f)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c66891)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12e25449883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e478881)) (.fork (leaf 0x1c629c51883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ce39471863)) (.fork (leaf 0xea1cc32835) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2ec578ab)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3946686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758730c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f195) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f44087d)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x1161a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc05792f0)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c45682d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x140850))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcf597242)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c437851) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4f01e)) (.fork (leaf 0x1ca29451825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c871) (leaf 0x128649276))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c658c7)) (.fork (leaf 0x101163) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de39c678c7)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac4582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1181ed)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcb58f240)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3446688d)) (.fork (leaf 0xce19431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2ec4f89b)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1b435863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467891)) (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c53867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb355f2bc)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x16629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc568ab)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc6d8623e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457891) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba35469855)) (.fork (leaf 0xd219c32829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x72064)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xbf57723a)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1d432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45688d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xce595242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0xba1542681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c43786d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f841) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba56d236)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1c61cc35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1121ed)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xca58d240)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da374688cd)) (.fork (leaf 0xd619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3545a895)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63746d85b)) (.fork (leaf 0xda1942682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4688b1)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742d81d) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16625449883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021842f851) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x115195) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3345688d)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x109145) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc157b2f4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c45682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x122894)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219431845) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17626c4581b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1942a835) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45582d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc678af)) (.fork (leaf 0x11518d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121812)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a23344684d)) (.fork (leaf 0xe61ac32863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15623445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4d82302)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1b432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4561234)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c141c743858e321c7455b43839d4212a4751437f9dce1584774437b93da133a1bcc1a70a750dce4258b5f10910dbe77b821d1df10d9e40d88a30fa21f3a1b2c7490e8e08121b1c305143d0d36450834c86b31e345a8879286af2c6c1f9434d913e08121a1c9c913a22a9c21f84d086831c245a3870a867f21bc4388ab6867b1f74424433b953a1bec5a386f88673293c52a8ab6866f1234582848e866b21845af885e86671f8c51c895c845708ac550427f860a09fa113c22715410cc63da878c865f228c102432b843a161207ec0fd0d4a2a9a194c8130faa212a193c2130e861a5434743258d6a1c22118c1a104610c6e1e283c1040d0c661e1856b07690c5e36382f8862b299451b89cf14f50c4e0048a6b13c2294c53f43118ebe0c0a187c86316b6219a185caab144e2da4511430780e608f405f430592a62554102430390e621b410443018baa21cc42742ff887214ea17ec40b07e60bee1b4836b03d90be635a89550d1d0bde3898b450e190bd62ba852e85e71f84171c9a512bd0b86442888904090b7e2228951154d0b4e1a9834f03d90b4603480ba84fb0b7413e42cf864a0cac10342cd9e323ca2123c2471b090b2e1238d828593091c6c042c7848e35fa162c2471af905760ae8c9a8587057464c42c182ba325a15fc15d19290af60ae8c92847308e464642b38472322a157c23919110ab611c8c86855708e4642423f847e31ba154c23f18d90a9e11f8c6a854b08fc63442a1847e319a14fc26f182d0a661378c14852b09bc609428984de3042142c25117e9099e1338be48507099c5f1426984d22f5a139c26917a909165e38273048a2ee2140c273176909fe52b87f9132509f620183f284f71c4c59a871084f31954538879484eb0d7c0f642718d661c42135c6790cf62ada132c7df134a204212ccd970ff63662123cd79000235ea03fc07f153d08fe631821318c908e664086b7190508d66388adf18e5088e64e8c9f026304c43668a9c82bb323c10b8c908017002c61f8c4e801709d40ae826f183209b4605826b17f6099c5f58239046a08fc12382590446002c7938f2516f5002e0058b888447088c5cb425984b22e82123c247175d08fe11f8bbe846b08d45e7423984ca2f720aec26f04da09441338269185630b460e8c17180e30245ff8bf717ca2f5c138824504722edc5dc8bb3174e05745d24271978e09c45e14275985e30f2139c2731746083c5d2427384722e9a138c665153509be6068215181d09b6128826b17f10946136826f04a2091411c8bc917962f0c5db8bb917662e9c0a58ba484df09a45ec426d84ce2f9a135c26b04d209945ed426b84ce2fa2134cbd100062f4a133cbdf04222f82132c23504a22f3211ac23f046a2ef211fc247047e2eb2123c259048e2e7a12cc25904ca3c947918b7884cb002c5c3425984462e52128c235048a2eea11ac23f046a2eaa11fc247047e2e72123c24704a23c8c7908b7684a3002c5c2424784462e4a122c23504722ea211ac23f046a2e6a11fc23f048a3c8478f8b74848b002c5c1423f84462e4211cc235173208e411f8f1d1e362dc211fc00b16fd08e61118b8c846b08d411c8f1f1e3a2dca11cc00b170108d65c78223952e2e2a005ca9316f900260048b2d0015087e0048b2b001508760048b290015086e0048b27001508660048b1f0015001e0048aff001500160028ac7000d085e0028ac5000d08560028ac3000d000e0028ac1000d00060008abf0005084e0008abd000508460008abb0005083e0008ab90005082654c8a951565081e54b8a931561081654a8a99155d07b65498a97155907ae0058a8b001107a653a800a83af297c00541d393ea002a0e8c9410015073e4078006839b203400341cb9012001a0e4c803000d0716400800683871ffc00341c18ffa001a0dfc7c50015067e35e8006833b1aec003419b8d1a000a0ccc647000d062e31f8006831318f400341878c3a000a0c2c61b0005060e30c80028303185c00141738c2a000a0b8c607000d05be302800682d3180c00341658bee001a0b1c5c5000505862e0800282bf16fc001415d8b7a000a0a5c5bb0005051e00385b9000904fe00385b7000904de00385b5000904a600385b30009047600385b10009046e00185ad0001046600185ab0001045e00185a90001045600185a70001044e00185a50001044600185a30001043e004859d00150436004859b0015040e0048599001503be0048595001503962c7800881c3160c00440df8a3a002206ec4310011036e164800481b30b1c00240d7858a0012063c2c3000902d615f800481630a0c00040af84fe0002049c27d0001024613d8000811f09e4000408d823a0012045c11b0009022608b8004810f0454002408582260012041c11100090206086800480ef0384000406581b2000202fc0930009016e047800480b3023400240578112001202ac0870009014e042800480a30204002404f80b20012026c0570009012e02a80048083014c002403b80a2001201ac04f000900ae0258004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a6a071c2130272041407145ad847603e40f044b18fde12c22d5c001103e1fd43e7423f954204bc11f45a98422188c30f44b58e2e12d22d3c21100ce018226ecaa10f6a1372235c46b11da0fda25dc001097516965508a7109b9121e0fe80f3090e1202206c2130819168e108807d00c111d61088474875f0844034834b00c1002600483ae86cf00041b343a980120ea2118caa1047a08c2132c00504c90be610982f8862f084c18b422d8e4a06346298c510cee032c27e415395421064574822c82a32a740a88adb02a50cde19b8aa6876725541d9435986b22a8204ac215012914be2978aaa8a7314e455545a18e062a722cfc0010f9d167610d89f88b37257c553421d843a298a2ccc0051021162e10f858a8b2f1e3c55045958f162a82189c92d06250a1e00082868913122455345938426038a2c8c21100c100b6107802c89231244553448b89162a9a247c48f154d047e10b811e82af055c54e458f82a22a7202ec00300b905360a68a9c8b1b054c54e415582aa2a7226bc4d7155113462688aa889ab135455444d389a62aa22c4c2130d1d07ce0f98a9e84ef001c13b41f783ee2a7a26cc4d91551161e4b08aa68b0b258c55345838e022a722c0c6fb153915fe4b28aa68afb087c53d457394462aaa2b6ca27155515ae0048a7e8ad3287c55545658f222a822a8c95b154d15365148aaa8a8f2894555454594422aaa298c531155514fe1168aa0845f08bc55045378422187a29ac667153514ce3378a9a8a4f19a454d45218f262a8228fc66b153514763c68aa08a371e2455042a78012164a14acaa71392125c0fa403f807e175c54e4269854e0a5462d8c2f187e311461982690143306c0508c1c852b30fc14a42ed95421e2c5a5878e829f053c54e42e785ce0bb40f6451999a21c7c669433386662a9a28bc44303d9145610788170bde172a138c71704e1144e17b819d0e360822288c4d71551136e26d8bc4852b0a54624437f86fe3bb2284c37f1dd501d603a8bf0897f12fc6004353814606b41a944bd83be2b840f1432d9bd60cb46f6435384220d4c25e45039c5e235471844fd8e5a06541048005040d13ce6af82511ab913c66988d0d1a2913ae6f588751bd913a603e8a9e87e30fc456c83fa89bf1ed43c444dd8caa1e221dfc5f315350e9e51b8a31156d0a161a283f684df2a9c14e855f091109b60618acb017d09862e8884a84a309443dd8a9a84a32a841308a9e847f2a84120841884730e9c5554235953a13840cb8150844704bc20c40fd953a02c4124814e81f7083c2e540b181f603f454e407780ee02c40f6415d9122223410240a987860efc55a400b846a13740ae823904ce31fc11f82850446002c128826d04de317c6308c2f09be306c62880a917d9137e5fa8c0909be30746298bff0cc22a6a26fcc17180a30546148c39187e312a111c223184a30bc61b4285985e0a1461c8c4d0016318226ec135195108d665e8cbb09ba32ac11a8cac89bb099c63d82b305860aa609a8ca684cf0aa426e8295189a099c1428c3a89bb317414a8c3f18910a561338c2f186d09a61228c2084cf09141118c26848b0a5426e84df04ce09a426d824489bf01d45f944dd897e300a26dca9b178217cc5e144cf9ad6001c6b644cb9b4a00146d344c99b6620646da44c59536397449c8e5e8987130c5538ebf13963af2261cebd08ae3afa1bfc37f1dd2125c773437f954e0dfa14fcf09043e3c2a14ccf1100123c4a142c22318520a7c25f826d180d088e14c822300ea0a12111c4bf180901d65f6807517dd04d664e8135193a088c55086d3193d04d654e8c9f026a2aa225fcbfd00fe2ffa25ec06b00c112ee15c82e7050d12d6359870e8967247c48e8ab6896326cc4ce41718e1a06740b88208895b129c3b0833e8953065c55a419d8e12067438644a78ec61d9c18141f1953e07c403d8206894b2aac50f8b65144d09d61ad827483f307e454f449f892e2a9a24ec5351555126e54d86550f6a199a098c1310da62a8224bca3d0aa22aaa246c1a3034a07b2243cad303c1121654e8127153a03cc0bb8154890307f407981e288ef155c10081de88eb069403040e783fa068c07381e288e72a9c27384410911026e04b809b03d911be22a845303d911b627084ed156911ae49c8a9a83132a6c33581890ccd08a6114823315fa1e52231c549087e14ea0fac95d154d07c60f881f5010611860ff820688bf01cc05d445d9d4226a4751445b91c623a4104445983ba2b3c0f0445789d22aa2228caa909ae2c4426843798aea0de216fc2df07fd0cbe452832e888f206c102443d9dde15ec7784439935626b455b43af92620eba21accd719d9080e69082031a4510ce3638324886324bc486442f95421b243c9442d8ff2279419a44238a0e0ffa20cc2291541104e2aa81e0881b1a5c34743af8f7a0eba204caa9099e2c8426943ff899e2aa21f1ced104363b4a1efcaf704510f7671783c71c610f6e5118b5114510f661fa8b1707e10d0e1a18aa887ab382470d42199cd2086473543c99de60f221e7c7e3154d0f3621f853086df0dbc77e43c986de3bea1dec9a313422ada1d9c6c70d6a0c9a1d7ca6b14fd0eb65298a4d156d0e9e29c8af50a5d0a8e15183a6875329b452987b914fd0e9e3f38aa6874b153c1d1c1a70a690e8639d868e872f153c29a4395871a)) (q (ReplayFast.packedGroup 6 0x18e03185908ac72aa417485628ddf04ec11346ed80920492371c30304121fb443446df880e0fca36ec7df109d0c064e483008da717f473e86cd1d163a6475446cd8b7e13141b785c105520f2416146c78d8e1b2c10246c599fe345231fc63f15511b0e4268b53109d1b062f8842c8d7f174410246bd813e101c1fb45cf8b9e03ea35dcaa9025e114655484e708a1158e554813b0a1e0ffa24fc563093d1ae641a883d0afd198655385a90cc11ac633c83b08d5f14bc2ba8a9e8d5b026404e81ec8d57279c26946a9840a1a1407d46a7837a06ec30846a58f361b243ca40bd806e034405e469d953a163c56e81568d370a6c1e083908847049c2114693955615d411c469181aa034c55a468f8db204bc28d468d955615d41d2468b8a362d242cb4689836606c430846878ac212340f6806503b507de54f81fd020207da342c6d70daa0812341c6d909a119ee09581ec8cf301fc29a467593be1c7438646738f621ee41de46718312147c0b785a88cdf0974119417190be218c0e181708cdb1b4436782048cd7174407d46698062117a083c1070b2518ae04c862a8ac30d7c04c85608ccf03ac09085928ccb2a7c0ff807b03e5198e10483030fde21a2330caa70afe16143ef86a10411197e4a389490409194e3eb859e8c93139431f4641928e1902323c5750af615a2322c23d013e0684119464383da123407145a9934a269c10441f98c6216a20fbca9f03ee2b540fc44978a9e125c2a2461585ba027430a46418fb216aa31fc4d115d6136228bc4410a2d117e124845e84b7096c1318ab48c47188c30d806f072918f63d8879906b118ee1478286824b00c404e8125005918e615d8286874b0e9455546378b2a06e454f462f955615d4297862d837a06ec0f6462b8492019c05d462985260a1a313c7b10f2e165a311c17702f60c6a12ac24104aa165a30fc1050b25187654e84f701f20534572814e8c3705dc0bd82068c3301cc1c4456180fa019c23a4497892e15845534617953a0924075814e8c2b00cc09e802c8c27192c29b461185de0bc40f6460f929a253c102460d929a182e3f9859e8c1338e41ee460795421b243cd8564862b2a8436b865d0a35087e48c821f0f4e0c52302c4e505ae13522dec0cb00de02fa163ce791caa0b1a2ddce331c8516e67088e248b6f384471045b59bde380a12cc2591bb516ce6e38dda899f371c6f044c9899e132227ecd271a7913ce6938d42899733ec68844c399f6345a155c2ab19d9025e04b8cc887c732c466442c5812e330a15eccb119850ab614184f31be10a0e12c84cb1bb9096612c8283055a0b146c7425984b23722141c2bd050616f46aa42bd857a16ec69f42bd857a16e469442bd857a16dc68942bd857a16d467e42bd855616cc67742ab85420af466c42a1812e0aac6624135813e1b5c32f84df1535025e150813519650186108809700d206dc03043a18e4a063427e42cd95421b5c3da864f0f1109ce36a894904261ad434c83a0848b0914622827309863162150c24505420b34623437f87c60dfa2e1c3e30b8516fe2df85c28c073a7c75746019d3a3aba2ffce9f1d5917f674e8eac8bf739fc74845f99cfe3a3a2fbce4d059517d67168e3e8be738ac71f45e19c5a38f22efce2b1c7917767048e1c8bb7379c6fd45d99bd237ea2ebcde91bf917561608dd2848f352412345d39a96091a2e6cd1d1a65172e68f8d348b9333d4683400b801633922e3c00b19c509162e382451845171e60f8c3485333c0414c42c39dfe0a62159cf011e090aa677f8f0484cf099c666428184ce332a005c2670016333a134c2811969099e2e382a905860acc134826718f9171e1408cb88b8b0a0465b42999e060a621b7cef506dd0dfe772837e8b873b8c1bf45099dc214222e0cedf0a110f8e75d83e28b7f3ae41f144db9d6e136a262ceb509b512fe75984be8597396c16542c99cb20b2210cce57043213147314219843239ba279cdd9099709646e242c19b2a0b0215fcd93057d0abe6c882ae899336341564259858a13242658d8b04b2366a265c4cb1b5113262648db6848f356c12342a59ab20a92144cd570511133e6a98282858b16f416284cf1aa213cc6b044cf899e35ba2decd3b0b7734942dccd0f0b6f33e42dacceb0b67335415eccc1055704d465742a198ae09ca09ac4c3026a0af41558c7518aa0a8209ac1351941130e62182cd983e30c203acbb300e90a7e5d8807485330b3414c829f1e1d0a6614c8f16859b0b34261829f1e19130e14c8f1487c70f8c76784c31d890f8e1f18ed889b7136c76684c31d85136e1f18ed6897f12fc76584c31d8112fe1f18ed485970b2c2628e668597086473942c98592131473242c9843239c2163c2c7098a3982163c2191cd90b0616082c704b2368a163c4cb1b610b062648dbe857f0afc16082591b410b062658dae857f13246de42af855e0afc12c8d9e857f132c6d642af899236ea156c2ad055e09646ce42af899636aa156c4c91b71091e12382ad09e635a2156c4cf1aed0a9616582a509e6359a152c4cf1ae90a26164828909e63592144c4cf1ae50a0e163828309e6358a141c4cf1ae10a0614082c104d231e41574281826a3292139c273057e0ab41528c7684e704d46514075851212fc03a828304e60a0426d4445888a252c55345b19d8e279c76445af9272) (q (ReplayFast.packedGroup 6 0x19021f1c5c507c5231652b854c9187113422781ec91831cfc2a248bf955611bc29848bd88de0a1a45dca39155522e607c8a9c916f392416448b58be21c22458c8b1154d22ce024802c89f313e42c540a5814a07b2458c5a90d42166a2eac5d50bf10aae15082ab086a1cbc65f405180a2014c0ef48019c6a08664008e450431016602c805f03bd22be02b805b03bd1d3638d874c8f9b008400f86fa8f2f2a9c7408e871d36180c2df836f0f2e0f242e087cd098916ee6f58b131bd90b1e2dd82c6888f207422348ad925e22ae2f8886291532a6c49785349143345469541e58abe01cc0f24893806e05ec0ac446183fa1182445c03d049202e2440c3510a9e14ea43fc6b313ca1c2c5a5870e8cd3101c04e866890fb2a8404f815290f7226444e820490ef0d242ba8462845f08bc56b822690bb068423b485b85720d1c3144639889a18e242cc28f0611215e0f6809b0059215636585149017093c11e833186622a823b2cd210eca348a0c9ca9d0482163a027c3051015012e025804f0171063e0c78193156920a625b8207136620a2427ce391d52392474c82c9109b1ffc7454847953a04ac417479d8f3a27142be465b8cba196c102484585360e2a083c139020d210e48d8913071921060588550907f0edc58383b487170e44568838a906b20d4553483d933a2d144cb4837954e28e44a28834905f2a74277882e906b166c5a0857e9063000c1e88206905f00f40a7482b8d922a72414c00304111fde3fb859e904f2534411482581d609240ed48239036194a408caa10e7e1e6c176480f831e064c05447a38f4600e405c4777954e08143078776901b2514405ca571455202632a8a9a8f3f1e6c3cf858e8f6737cc27547198f661c62403caab03720bd20cac345013e109c3bd418d99a2334c0c68195040d02160a780850b1d021e0ed808703bd20162f8851e90070d1c15d863a8d4b1ed435243af80fa0eba1e6caab0a920f32137caa709ca09ba096c12d029d1eae61f82448da30b4c36f466b8c9e1b442f6866a8e2f2794192871706690e1e3d583868fa701cc3e9855f0f572c541c447a98a9e0e22198c65506611b4e10b82088d9b183c32945f585461ebc2cf45b18b621b4c3d58df91c0e37cc2fa45f78b621b322eac6d30bed0b1e3d586d3058d12fe2d884be84331b4c10c45c58f521712264c70309910abe38182ae857f1c0c15f42818e061752134c7a90501025e3d4826880eb01d43d4809684cf1ea413342838f521c0c03a828284b301d43d4870304b10ab603a87a90e060ab470142c580ea1ea416242ab8f5201d415542a18f5201d415042458f5201d412245c9801617222dfc5b10b7d0dfe2d8837e8b8716c42e144db8b62136a262c5b1098917ee3d585fa8bf31eac2fc42c98da60b22165c6d31c9e0b2a400c7ab1cf51ffe3d58e7c821304242c94041829e01040aa44df89be2a823fec131153a04bc55447f38282050c0f64769840634ba3b2c7690eca08223f6c2090b521fbc4cc47e9953a0904097814e8183030456480be8e231fd438847e7912a225c102475194721d423f2c0d9040d187654e803d049218723edc34506360e523eacaa90a1e04f41ff4033881600cc05d43d38be2279442f43cb87960f4c55a47d380e6157c1c34285880e0a120a9caa1047a054a1d1caab0aea0e8a3e8c40707291cde70783dd0e6d1f3e4a285a90b091f3622e8ea88f9701d43d482a10a3210d23e4c4d1164a134a3e3c8210f8b24a448647c380da07fc0f144f781f213da3e0c03d082e117a390c55f0e4113de01e84f702b11efe550851d0aca193c1b247bb865a377c6e08dca8e9716c474d874b0c06170c26287b786de17041e487968f5f204c40b82048f270b74205835786ae0fd22e3c427068a0ec2005c7a90b8e1ebc65f87ad0f26002a3d7c28100151eb63978caa8f572aa473a84451ced1ea663880b118e51e5e78382988f2709a413347918ca217ac335478f8a3232b23c6ca9d0062139c3c5c0f9029d061604f86de808b06140c08534805f0114017802c8f13105420d8ab48f031cc434d82068eff19442f580fa8ec31d844cd477b880e0ff23bbc7d703e91dc6326865104091dbe018802c8ecf1a542c04043805e010c01644579396115a19dca9d13921a8c19d445788ae2a9a3b1c07d00c11c5e3fa820480f31c5c359870a80c701e403147618392264a2b3c5670a7a14ea3afcaa9025e1d7627384d08eb70ba43abc42707e11d562f38a9a8dbb0c0c36e82088ea7022c10345f59c0a386471385f48ea325142b947018e02214a377caa104ba1bba3a6c71704111c6638c870c8e973aa475583831d263a5a390c0730e411ce62ac858a8e6f384c39ace231c690916617824483a7074c55b429f807e02ea13bc0cd04ed01d614f803f00e91cce6e58dde807702fc01d80ba8e6301bc1e283948e5f33440bf8cd28e5738bc1eb8e308e532a74103861b006e1a72393ce871d2d1c8e668872d19a51c8607c81da8e3b152c29d445b9c5e116c718471381f2123a388c7d50b3d06d60da81b703d906b60d581ad03d91c16668872519a51c0e6c382a31b111b4e728841d1ca518263f189668beb17d430485f71c9217e416486d28e032cbc42846ff8b5e218c37ec5f115351bee6298c510df3032c06882068def162410246f582622a72379ce271c71) (ReplayFast.packedGroup 6 0x2c40e682e28073070c451814b0e862a7c0d48361111e03fc554873f1542083c0c381c105ce12ec272829d05ae001420b87630e62145c0f687f30c0a279c3b086b70b2603a410382cf00720c220c3c9e50fde20842f78864829b1184103807103c5052e07f888f06c22a7c0d481c1082e01cc4718aa705c60b9c4d280b1153a15fc12487c3090e00f427d895b029a013405c40ff9146070c54f81a90382052c1ba814b078a0d8445181c3153e07043b1818701fe1d0a0c3c88f03520014039823d102a2aa40c3891b0db60b9c49884bd0fa603c42308293013600ea36dc23d00e62a74097872109022a9c171831b134a02c42bf84570081061e429885108ae00fc59781870fd10dd6550873f06ca20741ba85d111de21421bac073153a0924243872106362a9c1718037134a02c42bf81db08ae0dd40a6804d01710b9e55389a51069061e54e8161816203e4171414b80e6223c1b081c3153e070440a814b03822a7c40a8aa9111e0d840e181a9000a05841ca841d10a6214422b803f165e1fa407c8a9c82c32a9c17189a5016208f42bf883508ae2a743f480370e9e20f20a5caa10e7e052c1ca855f083a262c4298851165e2a720a5c1c3038a2a9c3f7826481ff2aa44d8881d041e228c1b081870352001428b814b0d8e057c36d8161153a214427388eb061e0b9c0e680ed006e03fc2c9414b903a228c1b0814b0d962a6a0a5ca9d09ce258454e84e7103a228c1b088eb135a00fc0a581cd061d25864288961029607344f289ae93631d3c17140ff81fe081a4d7c7ef10c926b640e877f153526ae1dc8ad5077520f623081e2839b2a740d482410ec61fa439080ed0e86083c17341c38386073441e42e385c62a9a105cd210416348a0e7c0f90f8507160e281cf10791f0e12487c2933f16bc21389e50fde20f40e688609337105c471499798a63144340867f156d265622b84d28f572aa421f864881c703c407141cb81421eaa0e0c1c1039620f2435c5f1126621aa4c8c2c91bc50f362a4843f079a2be429c4713954e139c389498b81f2236a4c2ca9f027e04a43f7883d0b522a9c554857503521c724c1c57506920e924c0c1ed00fa0ec238ec43f06ba1c724bfcb2309391b2e40e86ca92fb04bc4bdc4ef09a525be09d866e92d326645ae899a92cb02c407c81f492c704e409e82fa87eb10041fa48e3853a1f4a096ca9d006204b2369c3d111c61b4a4b0c03f007a21424afc2891a5635024aec34703d91c2e4ae856880ab015410347038e4a1c2a144c7030511132638184c8854b1c0c15245d38e06174a123c703048d0a0e381828284b31c0c12c42ad8e060ab24aecb4f0a99256e103831b052e0e3a4a8c49f0a991b4e369820685630d1c1588286929724bc0b8494995421b5426e4055877601541d84943847619ba3aac30f0eaa198a4a0caab147e221c2b9493f85d2143c204493d955629c444d856892772a7401e87e89273140c70f49318abe076a496c49f1476076a222c4451551249655484ef025e134248bc5f10f6a067248ac2031a55243e41085ef10bd24267508ea3136a12e2482ca391019160e5978582920702c44a2833291ff1e643d08ab68bd317a438d870c8d4b29c439f86a491f3022424848f78c6a14d2206c94f081923d610081fb15691d0e3a1874504091c0e6a7824f1a99099e381826711e6331a133c26719bd23ce6688cd315de32fa478ce0106c237fa25ccea109723a8a37bc60f0ded23b61a886de91cf2a9c35187e311cb15445b581f491bf127c51c838c91bb19dc33e82088307060c0cd82048a47127c291856c8213068c227810891b701cc12481db11b32bc40ec48d7953a00fc1248156818f02d4063838e91ab244c48d884301b20e22168c1ed0d5a0b422e7c81d0b9d1616553859b16aa1612468c64b0c9e08120bec17d02f22ad2457c90910320fca028c8af00b2014404a42d5868a109c16a48cf995a0f8c54e8cdb19ba1cbc201ccbf05790f7e550809f048208ae55083df04550b5616a8402919b2a8411d81ad083119be0d0866e916338d471b85031c3e16da44fcaa1047a026c20c488d954208f404f84188807100c1fd485b813e1e4a0f0c1e115a6078a1c8c38f15a60e4242ac55d0b15172e2e58d0d1a311ffe5538a3b03e91d9e489888f121910ce4f284328d63004400b82750572109c1d84673813e195c2ca46718ede2a74107802d040a00fc3b345fb953619cc33845f98aea1ac2114c2290b290b2e16585fa855f0b2c2fc428985120aba134c26919bd1c0e1338ce08bf71ffc2fd42c18ffe3a3215fc2bf0e060b046ea47cf857e3742164c2bf1b9d029672582c88147028c05246598cb22a6a32bc65715351e4608e88b08d9b04643664751954208f40d6853e85cf0b9c0f6851710b51d063e78aa68e7b08f404f813b0cdd18662af86188d971b2c3c844f7849213da388c8130e211bfe3a88aaa8d5f109c37f442388462aa2313c73f15561d0435746258c4e2a82306c89f0c19184e39e86250c2518f631e8aa090532aac51c8945144118163028aa8887710ec15d86288c932aa416e864885e70bcc5534827880e0c1a16dc2db089a200a39dc8a3104d1a562e88854897312e441444bb88820d1c14984ba845f08bc5504107889e041a0dbc1b701460d7c2d1468b8d162a822c4c73b0d2a1b3c2c44641911a)))) (q (q (ReplayFast.packedGroup 6 0x12b44128453098e202435683fd130b16bc3b34983925e0f4a4c0c7cf1bc525fe01b815092fb2a8409785d2847304ac11c48238cbe208c102475582561d52256c54f06920de2042c085040d0b0e52b84ac85530aa4161416582ca08224b4cc5311ba31424b0c2450579256e6f189439bee1b8a1cbc351072d24fe01e840b017524ee2a7807303bd24d640c83569263314c3488c50925b09cc320865a90ff38a471c419199a2064466946c790fe33422e9caa1035e223215fc5d3057d091e12382be8503174c140436f848e0a02159c36f05650aa61b782a88bbb1b1c2ee48e38d8e3862371c6c71c2d09a613486e284cf099c37142a59a8e0a9236dccdd0db515ee2bd8a9e910b20544714637835218da28ec51d1541167e4a3859e8c1722143054817806e0344061479193062aaa23dc45708f507360d381cc8e7b25f455443cf89de115c27383cf06e51a9632a86a48d9b24fc554466b826e1e422fac119023617d2224c1150d9910ee0d0873c81db112407642b185160ac21a3c8170cd5060e1a3843a82c7058c0c1491583120c0a3f6cc5318a21fb437d4905849e09042ca41238246250a3b4c071012913ce69584f289870d943b44435886a130a467c5eb0e1116360aa8ac90b1920ee46786da83a720ec0e9471d9bea1c722a1c303115908b621a822d19a5103e27a8543081e094c2c5485198a6314433f8681075913f63ee886d10a108b6656822d1539132627e84c88fdb001446e4121934a1fbc4ce40ed824203b2094c147025204fc3f6474b922a2a7a2d6ce990e96180c7438e8308ba16b2478c2c11d3108de11b823289fb142427e48ef8fea0f4a3d9c71d0f6523ae6ef887881ab314c06a8c5091d3195c04f851a91c724bc3b887668b63375c27585b082d32aac2b88168845b10d4050822d19a11b4e6a282a487af0f5c36948c199b61b6a44fc275130121fe1d08cd290f337cc38e4193807a064a430c20700da0762427c9a313422a6c3da85f10a3e0624135c26b0b5120f615e843490630d743ab45f79bee177c36385d51c2e17f471385f683bb077456d81de8fd710d468047e981d6055a3f0c7b51169142621a84ca879314241e447d99b9a377a369c8e90da51f2e6f9871d1c251cb66688cd3031a085439645b19bbe16c22fbc84f0bed187e71188008513350414445e3886a340468a45ad9d52131430f42018342155410085ac85730ae414344a78ff60ec207dc8d1040a17b407d40ed837603b2188c4a70621173e2f185ce8c2708142dac6350c2514763da84df169a1472141c1f90409096612c82830b6a0cb61968dc08f8723440c442ad855a2a9a3dbc40f0b151e5e2078ab487eb16cc2da43cd887223842cc41d188420fd20dfc1bf03a108365558351079907de690820d1a4507c60fb81f0886717c4219478f81e2164a289c2710412179428947638fde21e443042f586ba0bd2162ccbf058a1d8a305c7d90c151cae47a81e2877b24dc49383bc87a31cac1038e2f07a238c23b4c88712091d8e21a878f014115ae49a856a88b738bc718872b1062116a3b0caa70fc205822cfc7d90fea167a392c72510fd1cb6392872d04111d560758108847303ac2c9416986ba08e20b2c16502d21c323a7c34504f9170612c85b48a7b0c0c3aa41d390ca2ccc43441d183a2074a1bac5c107910aae29e8543156902861ba80a1055510f621e87968e9710f43a545b191e210f42d8474386ea02843e545f7887a17da2dac8f10b69177647885dc87ab23c41ea4075814201d212cc0a106ea0962162c0a105890a8605082a0848b0284122443586ea10d22e4c3750b91002e1ba800b19ea34221b7c43d06dd0f2621e83c88e3b23c470246e386ea33ca36dc37519e11b1e4788e068d7724cc2f386e28a7324cc2f6885e895b1fe44ce4311895a0c4419f4531955614e457c85308cf71acc4d38968855b03e42a5848885070dd447880a1050616d424882ac8c3f10f42e187b68c0b127c03983868b7701cc49641718be206240b844f389e60a22297caab1476230227dc0f1126111ee24f847b0fc615fa278c2bb076912ee54d892f100911fe23d847f071112c607c8930892316ec6eb443d887a2a7a243cd1b09e10ebe34287b50f2908361068a9e81db03b430f437599ce06a46744367955213bc31f4309953e343468c8768835306a454f42e3813e102c1f942cf95560d742ba8aab12fe14ba14ec7b50f7d07362ba871c807300e454d41878d2a0d9201cc039030e2aa41a281c307e21d6c40c89e50fde17c443241c18a2e13420c3c5f1133d05364268e9881d3207c4108204807300e44c28aaa80732aa401c8a9f035203a44c2854d14e22a840e081c300e608f40a68457030e2a6c05882e301e2073425d89e5102a22b20c3c93102c1053655081c1000a0534550823d03820b9c2af8931016203c40c381cd0882279425882930921058655389a50afd053654e816102990736550889f01360ebc3f94187934a27244b34133826619ea0a6ca9d025e08ec020814b890e053207fc4fd099103a607487430fd60d9a074c73f0e8a070c54f81a9030e03fc55481150976052c55480e91541052e54e86c70ba226b207fc1c10e9e0b8a030c07d06960182074c23f0d76110c04d403983862a7c0e08361114603fc554814b0e7e1d0c550818700722a74277893b007a) (ReplayFast.packedGroup 6 0x1fe41da481d928a2a9a406c74705f11ffe01d831a8fab25fc103478d8d461ffa2d5c305040a0cbc2d5478b9476226c40644d588ae135239ccaa10d0a1372239caa701f211ca37ec8150ecd0db620d836c8d2701bc20a80c90171194e2f888a8829f02c4127803f0de2053a321c44f089a1ab230ac457066513167548385898a0e12309caa9024e139c37e460b8ac21d5430841098ac2042430845c39552049c28084e109a516c63d7860a8b43375c3e785b08b232aa422684228b1b158427a4583926618cc465456b8b1a2a722b1c445087e15ca2aac64b0d1513d628b897288fb2aa421b850709ad0fd66e083f4870b170c1ba82a8816f2a741c286c9016e23fc2c140b7953a1b241c280b688d31fd4329406b80d616420c6c18d0a322a72232c6ad080e0d141f9440d9556295c49e43f98f162a721c0ca9d04921e321b8c7f91266217a1b6c4f50e710cae32b809f06b100be174802e808f011c55342e59392212a130caab14720b92024c555065500be0178a9f0092158422089c51642143c269402f953e00bc1308561138d0d6e4e180508567138c12682b285cb183c2a242b98ac227120b6c8f9091101260248a9a81670d942a2404985722a9c02480b3088a2aac51c816d057226f4555416d8a8a2072059c16d05722aac0178615153e1584059426186b60b92059caa7128a2724130833306b602ca130caa7139209821afc249127d0c8e1ea85de85bf11bc34942b982da0ae4229845505bd0ae60b6802f084e0d7420583fd057202644e342df884e0d74309429594b215aa130caa70572240c321416d9536012414a816d04c223f44eb426180921954489892f121905b655389c912261f8c130888f1122197c0b64295954e0124418875715560d8451c8295088a151440e8a9a852b1d5c1ad835f138d0a363d0857c84d71ab41f9416d95560db455387e30529056e3a68714809301241a240e38396273206bcc530cfe3142024c049155629c4174875680930d74024845508a61ab417484270ef502de47f85a080930124174850f07fe258c3ea8a71005e0b943178a9e816702c432140479496011a024c35d0eb500be174802f1535011e55389c911cd00be023815b08d2119422180e3084e2a7c05788b31556143c21d85610d5a145c4e28049005e00b406b84610166024c22c81a9016e19543da868a816f109c22183808167223c44b889506c219b41fc89bf016e02ca0adc8b301c6056c5558aa7147226ec40e415b916626f455540e391662aac538875706e1024e555873f147e26ea02ac51f031209aa028c46100a2081a023ca9b11662aac023881d116626f455540478a1e272c54f843b153e10340478561008e0a442b14047953e22cc48f89db0aca093c206850f02b6136455589bb147e158424f842708e211f404989131556015402380e282b72a7c2b089d081c7295c252409388fa11c44898561084e191c023c50f05be0c8c4e3804702b605b41468461023e2182047c1a301c5015619189c70d9a011c0ad816d011e024c1468461023e0152299c5331676149a4e8c9d10ead02560368094816702cc0ec49db916626f4555497383da123407145638c2a07b2206c8b3123e2aac1518aa7106e28e441489450ada25cc20687e70ac60b324eccaa713921a5c4a78332923f22cc555850f14e21f541ff813904ea1d5a2bec91f0af9033e0678206903b0d1c388836487030dc41c082930d5a0fe22beca67146a15f2130c81d04c1184e356840b07f90b861708612938b04f44e243238546143c26c89c708ae023c19148539d621312191c323102a21d442941b38366169a028c06d00a122ce45980af08aa1ab4174835d084e1dea4ebc9130caa205448648b391660d743498a9e874703642304295954e27244eb8697052a0e8c54f49d796c622440ae844704c109ae4d089a304d525ee093897a93ab093c05d49d399fe2286450828893a3024c4e349cd87c6146446040d7816a035c19149c383fa270a4e5c13107fd271e28787d507fe271609c81ec938703dc22c461580921852459c8b3153d270621383fc91670ba40d381cd154e272403984ad088a02bc29584550a4a0ccc35680b10d46076c213856107fa11bc05b813d116526fe39f879b0ac926f644783610ead1c464a987109377151c5b785448acb165459d8564854b34ac152495b8592256a2d8cde31c3e16c24d8c1cb13611e7e0b5879e8803100421083f693730d9c3c9845308aa1ab24dbc01b0032007439449b59bee17722d8cdc109d6372c6fb85dd0b6126c61f188c08327064c54e484b8fc6212a3dbca9d049220ba172c2e505710fd66eb84eb07e907260e4859a8f1709243c541c18f260b7404c809d03811bf6177844109a1156e37e88a88567156c3db422d953630fc116429985660a62263ca7108610ab654e84c7154e10fc27382ac93172a6c3da88151536195449788ad0be22452404c81909a1131e55488091316131c22984550d5a23b2360c9330d8126b63fc893307a5267e2f88188933b1ed436a868511a223da4c5ca9f095910c632a84308cc70c0c33185e7061d029671a80a4925b26fc4d0857e86cf0b741b3480992262aa454e8a9f10120f7c40a892d153624bc4868a710f21233e3da88ce87bf2a8409783de90132aa454f8a9d034e25f41ae8073102a1e4453884070a9e)) (q (ReplayFast.packedGroup 6 0x145c3244711911e216a2f2c9e70ff60c7a172c5d105c914be3c989d10d59082e55589450a5d000e3b28a9f0006082c10343b58bca1c6c17b42438486162a15bc2b707820ed237ec4070fb51bde30886d08ddb21ec1f541238246195c3b987830dda197417482850ddf16bc54d864f0c9617c438b46ed8caa2a6a354c073112115161a4854484c32aac44a826085c70b7417146159392185232ec657080e0d5a329c5010a1a2ad2328c873061d18c63ff838c82472a7c32b81228c5f0d444594621813e209a30bc741041118563c68aa683d3295c0f48b4f0ad117e61ee8e348beb0d143bd45b5955224a42da82e90be916d62da8aa1125217bc0ca842c8beb17bc21645b5904229c444d865d0f8e16d454d87f9022a044408980fb107221822ddc29309e916d608a81110d09076e03981db0b76153c2a6458183521cfc1fe456580f61da229eca9d0cda160229bc5f113ca0c92110c24f04420d621d4c9e1075114ce49786fc89bb0b741f044cd8236045c05880f90dee2a9a258c949065d0ea649b83a8854f10a415343fd84921c820bbca9d01ea05dc2b5437d8c4218c429b42c583960b12050c74301422a7209fc13f026e25a454d423f84062a7a0fac4550a5a114c29586ad03ea0df430841f583ea205411f437d899a169a11fc45508a61ab4476419992e225ac19a418b8332062c1be41f58962115422986ad087e1494296852b088a07d454e823f07fa101a266c07d153d07d655387e31472011c4e481f5080e019c05881db047a0ff455044b188aa114c356852d0a56101c1fe8aa10fe608f420c43fd87e60ff432a8a9a87fb0fcc1fe8a711309129e10285eb0d510c7e2d7831f066909a61348cd104ce025c6568cab15da334a24dc9b9155107060e08aa888d7267454d446989ce18521f7c94708d10fae4a387f687cf26fc55043e192f62aa21cbc39715550f6e4968aa686cf0d9c55443b987b62aaa1d8c6d510190db6129836c851b273c146408f8886023a1bec53315350bae17586ec86c71594550435b912a1c42189c8890b6908e6208846a8423273441d41e9918a2aaa0ebc01d003206320dfc023003e06320dbc03f017506d655081b50ddd051624f8a3b00e6209205ec3c1072202d41dc4077828a2a6c3da865515520ba449785f1031212ec24d81bf103201dc1f383e107d60fbc0308611047a24bc53886550ece16f40db86a5153a24bc2f880bd13ca150c19a82170ff623240b141b780e600ec07382070636031c36089aa82c70c6c4d54145837e01dc55482e905e20bbc1f383eb07de20640eb81450aea2aa417482f105de01dc0da83e707d60fbc40c816305d20bc417783e71032115444f8a9b0ff6260a0b1c53b02c61fcc03e81b7076e0df20b1c1b5044e2a6c12885f1125e0f4c3fd87f5113e17e41098770828b2a6c2f8892f07a61fec3fa875104a207a40da86ef13ca17c449783d30fea1d441288211028a15ec11c864d0ca2241c485816306c508e60c4853d00f2233454e4211925e252c1928771031107a644f83b104261dc433c41d78d822a6a0dfcaa905e201dc17483e707d6206455588070aea11bc03e8a9b125e1b0425383d280ef2aa417882ef07d601dc555862f0ac211ba03bc9e9154201dc4a98955037e229419786850a2a1a5426641bf93d22a8403b8953037e2aa417882ef07c20fac1f781d68083123c020815483af2a8453882ed128a2a9c5b7895512a6111424681cd0a8e1d640eb88851535075e1278aa70abe1a6c0eb8aa10d92271c34a836505da093c039835a83af2a7403984b0837f1d240df407787c20fac40c8077114611a438887f50bea1864553407793d22a845388077114a06fc39c8a9a837f1a141b285150d2a133203bcaa905d227944f48aa114e20bc417783e707d6206403b861706ca0bb4323890f0422184426e8b4916962a741898653091a182c11c86b71332264c0eb89eb037e191c0f489bb110106fe0df84ba89bb2a84538861706ca137454d49eb915a2a6a329c7fb0ff2194a487c6171552081410985610c21185e4f48aa10dae145434a84cd953a00fc1f083ef08bd01de4f48aa114e22aa41f383eb099a130403b87fb0ff2194c323874906ca1a1428a8695007e158430b861080ef2aa417489e500ee243c4978a9a80ef27a45508a7115520bc41b282ed049e27ac10886110a2e11bc03b8065154e16ec05949eb9552081410985610c2127a655086551535276e1d385468ca70ec403f8a9b0f6a194a4ebcaa907fe2b9c26c4661954e251451d866093a32aa422086489397251446249c795421e6c3138594858b0b1441e49bd815e1ab2059c0b315551c3e35a870e92ff26ec55549739032239a49fc54f034e01cc1c4838d010e0364028429d853a2a821adc03b06b511ce553855f154e0a4c239493d8c2223b242ac4ed10a9047e0fe8177023d236607c855f11b212c23a0c69f0e81247e0938a9c8ea71cfc51d856c808301043a9490385460e3a038c07111ff0f141c648fd83521cfc2408a9e83272a74277819280671ab401981ec8ae71cfc51d8572917b22f40f642d594e20b5218bc697062d23e624f854f0ad9239e22b84d09167127c51d8530915304bc36c8aa08a8720542a1483d997e2a746558519107922460d7854f010d1fde3eb87f690d71b2c1d9820490c3279443548318ff6) (q (ReplayFast.packedGroup 6 0x2a6c12089250e7a04bc27f850b04561a940e98241025e20bc03284ef007a14b429581f50a4a114c119825304ae105c030881f03ee215c015808484232a743528210879f216c55443b7842208c61208582842334e42e28267195608440af82470da608d441e825d027608c21d7c6d3048d0cce2518246859b2a74120858e855709142e242359a0a34042434229953e343410183b683a72aac3528a9d013e1f020afc00b1a0a172a0a7c56f11e904d6017891e81f7251432840df953611ec3f3869707e603ec50c8a1d142a223c5b28897112a0d84554815f026a049c0fa84d10d12037c54f413582be13a42f68aa908b21b5c3da83af13ca1a3c54f82f7119e15d412782cd0372279436b8459026a1004119825f04ae1ebc0fa85150a7600fc0a7823505561614199897703a5057e5548ae709da115c27384e1154e1ebc0fa87e30afe0f6c0af824f059a04d454f81b9046610042ba87f70a8214ea0afc4e7154e268c277845715ce0ea42f684590afa08a40af83cf0d86247425985fb0f6208e404f85968453241433986370451037e08280de89d3168c554447b953e084c34b83f301f628644478b65112e22541b086e501bf2aa40e68aa7024e0ea42b087e30c2207d420183db09a2239c1bc8421085213b423d89650a82268c27480df000e12ca372c6d50dc91c7636a84de8dcb1ed429b4697955225f407d43f381f62a7c1f987e715362aa41ef834687e72a7c4ec81cd155103ee54e80fb155227640e68a9e81f71f9c54e8897112a1ebc2e880fb0fce2aa41f9869681f72a8433680fb15350fce0a08a9d153e15840e68611154e1f8c1f946978fce1a5c053823d035e116420c46978d2a2a7220ecc530d02314205fc41d017d09fe4f3850704fd0b0e0cf82c28cc30cfc55b89dd10d106c6039854f0362209217ec2dd05f916e603988248b470d743ad445995522a6c32a865708b223441ad82850b4623b222cca9b0caa195c1ae821308b21b7a034c35d11da1a9c03445a385e2101c1ae86890a9e01cc1c6839d073606cc237888089d307d41ae81cd06f2168c2a08a9d02fa049c25ec8d7079e15aa22cc35d0c221a2427485a682ff02c4093817f0dca139c2b5408d811a11621e0c3c11089010606d8040891316e4458446186b6081206dc0db091101b60108019047a118403681a109790f86554850707c118b632a8a710a650a5e2138284810b2a7414b84ef010917e627381270a21079607b846103c916ce70785b90bf115965538a3b128a19841048b550cd513e60ff83c50ac90fbe40a88a307dd124600b800f00262aac237862c883f21e438e84910b65094e20f825309f1168e1a389d9040901a617786110d5a01a42d1458b94ae15ca202caa70d2e20d43eb82048497157412584050b1521065538a3907b5060e177818288ef01cc23b483990320ba44d647b9953a045408889c90ba214f214ac9e10f7229bc14a44c5909a13122c7ca9d024e00f427784dd02d6163a2c1c12f0455135e65f8519104d128e18486d281bf11b455a84d701be15aa1f9c88f06c2027c17183f3082217444e4837286fb234c2c14321877e0c8419a42bb914a0df201ac50711860aec251402b805600d42c742c5858a132a294c4450af614a41dc45d9880e09aa2ebc5d70bb212446f14805900a2a6a415c5f113ca1b54342892f0fea03a442f45f783960af2164c2c90bb6378c1ea85f68e9705fc38a42898e960a22201c61107e10eee1228402816b02d406c83ba904f331c4604821881609aa2a5c54b154d207e054838a901b279c37a480780e6077c49d89508fff251420645bb8b7618623fbc25704be2ad23f8c445128a201a263c8e5154d043640a84c68093043447a8048832f065c38f8a9c8f8f195c124882b04411ef655087b5085d18b6555862d05e90ede68c8d2e80bf375c27588ea80a7014c02f83b682b71b240ad45878b0e2a9a302ca390c091e9e23784ac82c70d140b147838f062aa23d2c49f00e60e223c6c3ad156e28b451547838a1e0b5c1f0405580aa2a6a215c42b1569161e058884116da161a328c57b0aea15b22f3c2f51555156e21089aa84cb179c32841c5953624ac3da89ad0ab617c4410881f0c6a11ac29b820483871fc40e281c304c91dce4a2812087ff2aa428282e907fd1da606880b88ccf1acc4674105820a199a376c205088e1bb22a5c57f1686161a291c57b0a450bfe24f854b12fd032e2a482fe80df032c03780b88ecb15241a485750a751d661a2869a83d30c140f44551939215420b2c91702c91d0e03f874195361ed432a855a8deb275c37a83fe8e4315243c0471b935216120fbc06f11fd05be0c4851f02de0822001c1f70005131674c85ff09891b7620d88548cef19dc33e86dc8e03206407483568ae316bc49783f685ff15c417f4521953619544978188836b06d45544341880e0a7a0dac9c90fc606d4208840b06e617441d987e6836b251444783610d4628ec29089c90fc6259c4d089a30e361e6c3d387a51542027c3ad835707ee2a6c40c82f105de16bc3808a9b111e0d843ad8aa1013e12cc1a081b5153d1c06380833f068206d454f471b95361c6c1a385d106760f7c54f471b87661f9a1a0c9e10be20f4c3de897706811c460d6888c8a43223c44a8361112e0b741f98a9b0e222a8439f879b0cda195c3da85208c93) (ReplayFast.packedGroup 6 0x176c1ea85df0baa095476d8eb11a1a1504369871b1c4e38e445b884d1d32180c6e08e931a6e387c21e838504323aa439b8ea11d46242402f84b7136604fc6e580030906228212aca9d024e1c720bfc2550cae0a5a076c79f1536062c55380df0dba0d6c5548a9d0e7e03b459d88d113ca17c434282f90d6a05fa076c79f0e7e2a6c0c58aa701be1b741ad821c81bf15145548a9d09ce049c54f879f0aea037c0fa80ed081e1b6c19086130d4e143415686ad0ace14ec200817d082d087634284de83172a6c3cf873f14e2195431283c10eca18641d4892f102a062c1e082eb1539062e132879f14761e94187886f10da21c419f83110bf615941d6818b04390bae3cf8a3b0e7e25145388a9b06aa0bac10588a511461ce2175c40705d613a455446198f3e0f0439f8a7115522a6c3e2815104162294451873887832aa43cf8a9b153a2a9c3e28127018618dc03986fc84ab2a7409380c3080e0d1415a87310e521ed412a4151953a139c09383490a920f0420386190c462b240a847c58caa29c4299471b9b82375c275895a87ff0d141ff842705d2190c3bd417f82fe1c520b4caa70216004400a81690e351e7e54f8790859f2aac35382ce8c332a7409389b70c311d96534876485db1e7c1764483848a30bc1f1415b8d66056a20bc4830ad50cc620b878b07aa0cc23ddc3bd00a91ece18189af04111e2e6eb89810f150f1603d83c5107d15161ae836101250d561aa85448ebb34541f1875d0fd51ec66e68ddf0f65170627585c0873f0e7c3d4479d880e01cc3e8879c8f530a1404c84028ddf1584377458b955625142c547a58be22a6a3cec0731206095a3c6c5f115351e2e4a184ea88fb11fc23e47819552141c21b83208ecb2464130475d837e1fb2274c2e90ca213a44e04753987e091239ecaab14ae250209acaa9026a1b321a6caab128a0d342c546a5880e1ab417489c08587107c709411d823a1a9213fc32113ca0c14161827e8a1f279c28788688e6b1cfc55544899a1a122454f42c98a820ebc36982c88e4b1cfc538878a8ca30ba4328463b90f2128a16cc2d90c75129e4c084a689131fac24444358fd610d2390c0a90fa1070655484e503811c76554843f0dc61b6a385caab0fce024a377c18313891b8e35387648dbb225c04946db955210fc3ae46c78d421612166caab128a0b32361c11d026e1a960a385648d373b7422c8eda8c1b204c3064697953a07b4099838087f70d741fd46898f6a2012303c7b50c0e32b40e544a5894a037c5154025804a2a7c0e68aa68ce7086470f873489932a7c68682030991129e4a187bb094d131610189d289133454101895e8663389c2f08e390baa22dc262402989120862012c143154218240128aab14e20cc454d402580520094039840713a91036222840c84db2a8432a851c82ef01cc3d440c3953a139c0bb40bf84da030c05f803f10951946554850f13ad19362a485308c6f092407c84e7024e224a2a8c551154d10be04f8657085d118e1a484628c332a7427381770e4116ce2d98aa7039a2a7a267cdcd099d16ce2d98a9f095a115400086ad00d116ce3fa873a891312242d9434b86962572284c0a10a121f34363460d8fae183230ac6ad0f25182609888a91539059654d85f102ca20122fcc0990da1135e0e584d7195917b628c89610a11137665f84dc80fb04bc11d823280d701f41a5806a8bbb1ed43648512844f09443da82268baf06e443b45c5880e117a0e5c1cb11821b6c47985f68b63127c51d849c868301cc1a042e7954e1f7c17345ad880e18622d1c38d00761f9221ec2c10b5a10f215ac427003a0ad40b1458f9246244448645838abe236a2bec3450f0115ce4e4860882d3251422281688adf027c119454187e60c22296c5f70a11124e494889d1195123e47384931329104e55a88f50825015e1a287db0d36015c103448b891e2c0c24545258b6208121b9c95712b20dca122c24511821b6c4798960805700ac3c88a9e89d3026423744dd8556331c36d84d7195a2582266ca9d195614644d840858b9202121d7c3eb07e6172c18483ae899725143c64075855601d2253cdf90dc5128e6fc88e288f737e42ee44178f9e175a134c2691a0510161348d04801709a4005426784ce340a1f9c2671a090fae133800a8143028426543e3814234020e5c1cb07c50f6e0e585c4848b09141f140ef884e1bba024c58f155100d60778048802b005401a41e983d22aaa1e7c4050b09044e08984cc876f234425343338e3a2a82190c5f9155106561748194863f272c55542f585ea2aaa15dc64d05750b5e3ff8aaa859b1d4c55542bd94721e92065c34901950986524879c84af1854553425382320982126c24d0db9091e26e8aa8846b15cc555422d8e162aaa110c9e7064104160d181048423195c11041f793ce0c7a0b2c18902c9074e40a891302ba10c20c9c81b11320faa0afc8150f8900ae554802b1542057c3648193153600ac5508a7102be1b243cd87b506561e4a0c9c3e71535057e0af81cb1075057e5548cad012e099c0158d3702be091c3698235185e2a7412481cb195a08b415e858f197d00ae0158a9e810b172c199402b95520f3c61f8245153600ac2f8809f076e1cfc3528a710f6a195454e85210d1e064c4f28543059a1c92015c09f15520f3c61f82451536084455482d7079e))))) (q (q (q (ReplayFast.packedGroup 6 0xad20bfc34f05b105ae2458aa680d7069403541698f922aa209cc4ed049504a63a282ba823b04541294117894e1e2a085c1cb07c5018e03181ec8187030c554407580ea2302084c3d50bc102b643980ac8187000c08482e90216030c229845506a21a94084410b9556162c39283610ead04260018a9b0d81030e06186511536000c3fc89e50f4a03b6499833481872a6c0018a9d0f361a8c3dc80c314960c4c01789330cbe1fe42b985250b121e944b6833481872a743cd86a30f72272454d8a9f0006101c08580ed147625140398109153e042c07680030e4a030a084c34d0b16045c08d86cf064e0d8429e87a508fe18fc40c82e906e225b44c4896710660422085ca9d0f361a8c3dc80030216101c54e86a313922a7c3178351098e0a8c0bb410b95560d342c589450e4a084c1b0839f0f3904264998866820f0a7c19d402b805612ac37d405f9b96017c70940ed95560d4432640cb813e09f2056caa70b521b1c18140039552000c54f825d02761912032c4e30ab2106c1214057868a1dec03b828480571bec2578930802b098c15340038f3e015c00a86a314762a7c0018579155200ac3778169057100ae554879f153e000c00a8057015a29c40158407068a01cc3518945147615e423e825702d20a8c1c381c703aa041c08485d880571a8c4a28a3b008e06d42b9802b00c902b602b879f15361b241f3406592ea08d202bc34500ae2aa43cf8a71153a000c54f8065089e113430585d880cb2a745548003153e182c21140579536101c1a28aa9153a049c00a800307fe1e3402b8aa900062a7454f860b0845015e2258643059a15c44c68987066900560018aa9154e10dc54f810b0af2141c0328139027a09d402b84d9002a1632032c50708120bbc178858c802b0054238863880af2aa409e8aa7153e0bbc2c6402b8306101c1a284370dc6032c0dd826a80071e7c39f8aa91536000c015879b00ae29c43c986570f79015e54d879f00561b241f3402b800600ac749879f1a6e2aa470f8a9d195a1cbc093809700ae11740328e0f07ba03b453882d51c823ac424d879303823b6c61f8e81048a30bc1f9811d195a0a8462880ad009104763f584870da6122419840ed80062a7401e80ed0cae1712076c00315521e7c39f8a9d007a13bc09382ed048d01963cf8aa900062a6c3e280650cae1e4a032c00315521e7c54d8a9d09de1f1416e80ed00ae049c08e82470f061e4c1b3809d0f4a04a42d783f104ea01940b5856a8253299c53687e3128a28ec42786b90a9620b4187411d95521e7c54d8a9d01da015c4a287e3108228ec093873f0c4a12945268a530966098455b811d0f3e2a6c55480030f8a0b742a28756823b0d6c19f892703321b7410e40ed8c3a000a02bc0030c3a2a9a001c00301da27243cf86a314762a6c1a38057153e2aa41a28407023a1954325865d05e215842dd861104261dda08ec79f00062a6c3cd873f0f7903b602b8a9b153e2aa455380ed0caa0352076c0030f361e7c39f87bd1535037e47788d081ab101c1a28561011e1f4c30882930bb1030e2038345087e152443b86e303760fec232862905260e641c540578f3e2a6c001835b00ae0ecc468405795361e7c001879b0e7e1ef2001c18b1552000c1a2875b187e32b470f8d37153e3ac4061845d00ae091404b8dc11d263a0472083dd1c1e375c27582c91db61584256845308aa1ab449e40038f3e015c06189450fc6210451d866b0006299c54e872f195a2a6c69b8c3f048a279461780df01aa13ac6eb8d371b8232b404b83eb031630fc12283f30b960dbc2ed879f0186150436980571d0211747588e411d262a7c55485a11db607d425640df89120a844b488510ee503560c58aa90eb60d1202bcaa9153a2a7c309805681a71fec0b140c395522a7454f8aa70c26015e54e812707021632001c18b1c8232b404b83eb1b822a6c749879f0e7e34dc70f860707e6172c1b7800308ba037c70783dd00ae3a040698dd709d6176c1ea85df0baa17f4061869b0a821b4c38d8e271c7222dc4268e991d523ac41c240c39d26000c22e80571d02062c72080df07ba387c7078d371b8232b404b83eb0f3e1cfc54d860707e6172c1b780d309d6375c2ed83d50bbe17542fe8c3f153a1cbc2a086d30e36389c71c88b7109a3a647548c2f018612246e5805f0e6e08647438e971d4a136c1bf829907923ac425f40c3928a0a846298c51027e137c4f287070185034e0c58aa9068a1d6a061c129023a237202bc18b1552037c2038c3f07ba383c0018d371b8232b404b83eb0f3e1cfc54d860707e6172c1b78e41153a049c3978e93153e387c061817f04aa375c76d84eb0bb6150475883d50da6177c38d8e271c7222dc165843d04321cdc02f8dcb091230bc1508c5318a2035406980d100ae119c2a985590ca60c8206fc0030f3e2a6c1ad80df04e6234206fc79f01da0d6c00187e3128a037c420873f153628ec2528a53149a2aa454e81270c4a12cc130833f156e249c0cc86dd043906663f1879f128a2aa40fa87a503320c3c4b9854a81db062c2a2875b1551037e3cf8a9b00060d6c06f827311a1037e3cf873f0316037c54d86dd06b60872001cd371b8232b404b83eb0f3e1cfc54d860707e6172c1b7818b1c822aa47498a9f1c3e2a9c74180ed1c1e0f741a284070e6230fc275817f1bae) (ReplayFast.packedGroup 6 0x15c0328aa9025e1c740308aa900ae2a7c03281b90482027c097823304a22a9c1ae85750fe216c454d835d0be2279404f812300ba062405688ab103220540c24107953617c44f2866311de1f0a032c05700c22a7c55485d7153a1e6c553823d020d015e02b8064825325d42bf4065832a2aa202bc06115561cfc54f8aa9013e0c4c203812900ae0d142d7842908422a6c3da85f113ca1b9419a87fb0fea1fbc46881650cf2062436487850dae1a1418c870b008a25fc105849f154e01942be8217131624d43314129880e0184554809f06262a6c0cf883906ad041e203809f00e6041a030c0611556174c5548143153e018455581b905ea15842374061813e2a7c030823d045501865548a9f025205040a1809f00c21bda094ca9f0252027c11e822a82532aa40ca87fd153e2aa404f8231153a205418989e5013e015c54d85af059223bc0948542838b2a6c1bd82270269067e54d8655038901e649785f111de0f4c3f7877100f105be3a68209033e09ea03cc30f00f205ba194c6350dd90c2e54e8cab0bd90a7e22e82b480832a9c27380f900821c4a144c9e51315063e185828882170a7c08581bf0e0a1fb2032ca9d006e09040978065031e1a72162ccbf12c20b1409f850886170c2c38285e2864f2a6c497899e825304a443543219c3e0f7430f4313955210ec54f431180ee2a7a061c31b01850c2e61f82450eba2a6a182c23b025e15ba17cc4f9040d0b0e3f9822a855b375c4c082c284c322dc3e58304814b0ab471186f30baa2004052823f82760be41308e93070608fa182ce2310020b2c17c400994a60022130c25704c10be6478860104320aa40f282b505720b84393426184320ad413042ed916e0bae0a682b485c31174741400b805a002a16cc269001500b60168404857f1bcc1118503057d0b5654d893302c90b0e15384ea8583375c3ec82c08543133c1614247854224e412341cd9bae0732167c74b0e110b361c18e930e4d0b2625a8b3104e10b0631d84ea84b3096427542bf9c1e1f2a15dc3dd0541040e0068102805b0f6c01680cc85733aac42942b59d52214a0eaceb103a908667588218848f11ec12342ad87aa091a153c9b50bbd0a8623d85e08217042c243429f8fd6121a14cc41f09450a5e20f8e1484b321e470a41f1849e08f42ca415184b205420dac0230369043e28281f0806b043c01a425d857e0972042c08504b90a564f389d684ff33446698191095105a655484ef026605a203ac075019909f630883d884d71c6c132ce1f07ba1bca129caab04a615a2131c3530c2108d63af868306b1047e11a898d066902ce44b80b28203040408f42559556295c4a28a39110e0ee2129cb6d0a8d00e601c830a847f117455342378fee08dc55a422387ba21fa08fc0f3023d08860ee838d07460e2210fc23f09e5086e2e7820883e3279c33d41eb80322a7c010866515c607c200ac50d002901c61a2855f00e21d6410341e9997e2a7465585190a5907363d88e12837b2794192846080f3279403c419984a210ca0b8c6b30e05032e1a280ca82bf3a2412a40a382821fcc051806a82a3375c2e0413582e22a6a098c45d04a503b6550823b0445035635b878e819b0f6c26b40c383da0d2c278409380e600ea02ec5af125e0a12027c0cd00b900b607681ca800f24c410d89968007001c001802d1106013c5558a710125013e0618aa71552073454f4007805a030c5538003000e2aa40cc843f0e69001e0278a9d005a030c553800312521fe4554812709ce205454d829501aa29c444d873f086214441b685010a1a143c4888871000e0544554400792fe0e9c0398007068a1c8206ac0c3154e2aa41068a9e809f2aa40278a9b0f36035439f802d14e204c406186cd154d013e00180d514ae00b454d86550e7e226c53880c3154e101c3fc85b5153e013c31285d703d218d4249834504c5013e00180c3005a035454d8655113629c40af8911043e20542da87f91256101c1d48a570e7e2a9c33081eb146204d402783510c6a098c24941359136087c2c7833913b503b63d6882680eb09143d6807481ab030c5538aa9041a2a7a016c0c3154e000c5548a9b01aa0c4c0168a9d0f02139c0de873f14ae221c51f8563026a18fc190881913ce1fe429c80ed06fa09fc35d41bd955200b454e812701862a9c54f8aab059e1b6a016ca9b000603541898aa901862a9c3fc802d04421cfc1a3830506b61cf44b181bc844300b41ae8aaa837b0d1c1b4836b155224cc3cd831305c219b410982fb0c221ab42048343044219c2016c0031552035454d8313153e030c553802d0e7e0d1c18281cd0e7900b60018aa901aa00bc3fc879b15360c4c54f80c3154e2aac21f87ab0a62179c24882cf037a0fc431f83ab08ae11e414388bd04d6279435689c5124203b41df802d007e0ca4336867081ab030c5548a9f01aa2a9a131c073078e0e52130c1e50551092e300825307063a4a09dce87049504c609d813106c509766eb85db09d5017e6e0805e84af0b042ff425585823a6a129c84d0bfd092e4268e9a848f389c2f942438b92173210ec3eb0b95002e00585ca84333b6c2df41e59db60dd20eacedd0b7d071e76e8374838329c455541bb8f762a6a0dac01b03c9069610e8aa08207004c2fc4035820600d200ac5770029066621f840c83171a2454d41838046)) (q (ReplayFast.packedGroup 6 0x1ab41ef8249087e2aac538820f00460cbc54d8815154e10c40e9891b01250246553855f154e139c07c80db0e2501f655385610a2d01b654e817d02a5018e2758dd71b82387c4c882a707b9014e447809f06c2014c36f4059911e0d841f8875b112e225402c809f047a25bc54f40598d0a279454d87b5116a016435a87ae80b32a6c3da85af01de06e2029c0531536206444b889500b2018c44b889513b2051454d4063953a018c04f8213076e00fc2e240638c22158454f405986c2223c1718aa70fc60bc417781ad1032027c11e8b6501da21f420c8751153a1fcc12889d913920c0403385a702821f9c05f8a9b00fe17bc2e882e50cee08e4293405385de014c3f98561153d014e17882ef061e225c44a868505e20bbc0d6823d013e08cc12889e5153e10ec2b08a9b0c22145c06a88b480732aa41a280530aae146454e812f00b2334c6688197153e00e404f807d04be1574200823680b3068454f405395522a7c28c8a9d007204e4097840705a201cc04f8cd319a2065c11e80570342191446d825f08ee07740a4823703ce03141a980dd04f900e601c805314e2016c5554053813e2aa428c8a9d04622a7a01ccaa900b62a6c04f805d0e0a065428c8a9d025e2aac01c81ab153605dc44687470e921ebc08340398a322a740ca8039154e279402981ab025e015c11d819119a633440cb8705013e22341198059153e2a9c2218a9d025e015c11d806d05fe010202cca9f0402097c2b0898b0c2206ba01cc053105200e2029caab0356146454e812f00ae00e411d819119a633440cb888f06c2027c1198401153e097c2b08053154e020c308818480a703e41598412807300e40d08a9e8073016c555834500e6015c28c8a9d04760ff455380391552018c24f840711be014c02c406395560c7c44d818510722a6a029c8df01b20af201ccaa9068a01cc02b8519153a08ec12680cf0a322a740c88cd319a2065c0fa855700a600e43c48577153d00e6029857b03ea127c28c8a9d025e075c0df831b00b62aac02b83fd154e25141a2807304760e3c1518123000a269401c8161031a166c25084950932115c0588593025a018c04884d882471c143918209042a048a067c09f080e1af420080e103d500264f1800880a707d42ab849f0a322a74126812f03ae06fc18d805b1556015c1fe8aa7128a0d14039823b0322334c66881970e0a07840eb81bf06360d141178519153a04bc0fa8557049a0d140c88cd319a2065c3828053019e0a24446422f880e0e420f0c1e1016208bc2ab8519153a09346698cd1032e105454f87f7060908be1c782a30b36269439680b5019e0a2444641f583ae06fc18d834500e6101c1c64053816a014c0c641238a322a74097888d0a322a740918cd319a20e8454d87b5064d07ae214827e80b301640c640e18aae077c070838c83a328b455541af86ae07443cb41ab83422a7a0cfc89b063d06662a783490719033e212842a813715ec0f5406381360d2c03140b9882a1a4c06780b880f310cc03c415388da15aa088c153022206643b8417784a21ed411741538cb219540a9416f93ca2a6c2f887b50a4217720b5c38d007601643f241458d7e0eda02dcaa900ae06bc11e809f028a0d442a78407127601cc354862102ee016c2d14145828a2a7c256414583ea0d7454f868c8283051c09b8aa7025e182454e869f02de154208ec4bd153903de3b082f308ae03f2044caa7011203dc0b541199556051418f41118cb2195429f40f580ae33dc54f8c3f0556099c11482031a1a08f415286c5013e19bc26e40b3928613aa041c083153e027c02b823d153601740a0864504a210ec0d5888d080e01cc07382130166192c46887f5032a1c040cf40b393ca2aac4a28a9b0be2027c02e8141035622342038073042608f40ca834501661e1408e40b381661c043a48045092e18c2059ca9b155606ac0dc88ef0ef21b243428a9d008a05144bf4083953e05040d5809f080e223421d86451536094402e80830f0e1e144f28195068a0472041ca9f1536027c02e81410c8a094421d81ab111a101c5558a390426020c4a289e5032a02cc08c88950e02167a059c0f5022202ca08ec8af026903d634287010269020e3be811d11a10206041808103c1022e54e8aa709ce03d42b5808b066d0cb62af881d11f10c661a2875a8627093c11e8596861f1c44550430b880e0e1a131c2930b5904f604f8057047a01cc2038345050a1f4409e8357073a098a17dc09f047a101c04942d180ae06ac2dc4063835a018a09ec1ab09f501966eb806480870bc409e8042809b18ac16880b9026601343f44093812601c217ac0370ed101966e085db00c90b3636486d90f6d0aee54e84e707f102365538a9d08e61a5a044c089011905de20381768007015c0018aa08573041417d422b92861f2c115429985322a7a150c2b5059a0ae2115c2bb044608aa14ccaa906920a64256845308aa1a9214cc2990aea069c231429980ae2a8414486c30f2109ee31d832d0531098665f830a84831ef454d422b8baa22dc2fe814d03aa0ad40e382a8831f015c5508003197e32b461f896109ba34dc686818e844f0a8419687ca83732a6c3da8134833f0f4c54d4143953617c402e8915115502b640c881506ad019639984eb06461c6c379826080c320544ef88711159015e5548195153e) (q (ReplayFast.packedGroup 6 0x24741e684b28123195c0538aa080b72aa402d8a9e80e32a6c1d483bd109d01be54d87b513ca251452b812105a901b654d87b502c9003e007801100d9016e1a8805b0ac212b43d3845308aa01b617885d880b7016c5508459003629c454e85610f4e2a6c10785b306ca1b2426f4067810e05aa030ca9b0f6a12ea020ca9d04920102009c8d111ee0812006c00d0026026417e404f953617c4306846a803f2a6c54f843b1542013c31680610352000c54f8561080e0d14033855f04c613d44e1801f00e1019e553804f00c22a7c21d8aa100362a74033804f07dd019e1b2834680c32a7c21d8aa100362a74011804f14e21a2c3da8a9a809f1e4454f402586ca2aaa011c65900362a7454f85610046195454d40239542008c11e81a1153600040884023954208f4161401b80360f7c54f401b953619540378aab14e2006c3da8023088a251455384510d1e1602011c02300de2aac5388a9f15361954048809f00ee0fb456c809d0132092400d874100fe0c440398025154e082c03e8093035205cc033874100fe008c037801b01220c4454d8655155629c41248099013a2a7c0398025154e024c0b981a9041604e404f807707da2b6428584ff0a0a013c319819314ae0ca408786850386086a027caab00e62a7c03e8249030601b4103804f0af601841dc81fb0152237a027c0370b8e20fc186831d101e013c054406793ae026c1f68ad91556019c08c89bd0579026e0c1806d040e00dc04d85290d62171c3fd88230d96013204dc49f057a02bc3434093955629c41058a9f04a60b5c24b857b11b61ac407586ac804b145c01240918036109c18885f480fb092407988fd092e236a030c57b0c8e06a4403401b953617c449787b50caa12ec0378aab00461d044f282490036024410b8335021a19a43fd891b00e60d1417a807d07d20182048ca9b0f6a19544f283270a85006e54d87b50caa0c9c4f2854313ca2a6c00d85f10f6a20ac0ce407d8c6a058c54f40778e8e0cca037c06f153e1e42037c74100fe01bc22984550a561ab40d981ed00621712037c01b15361ed432a806f0976092402d80230e820c4403b880d00e604344c5891b042e0d442a782f50636210a03bca9b0be21ed432a83270b4a05cc3a380e9052a252a037c06f08a611541ae86a480df12b454f4061880e01cc060807306221dec203801b15361ed43a0807f00c21d0403f81b308de153c1bc8a9e80c32aac0378a9f08ea145c553807700461d042138a9b001229c43da865500c220ac25d810d02e61a0433f8919099501de4e082890be227940ce406f95560c443bd80dd00e604e42038a9b0f6a1954011874100fe2a7c23a807d15ce138403b806f101a1bd40728427131612ec08682170b7a205c34882070aae235203ec31100e61d0454f807f08ea1a0c037812f09a101de03980570c8a21743fb406f95562a6c32a8a710036137c3a3874102e606a413683110046101c54f8025154e1dec2d7807f088e00ec0db87670efe0edc110860f0002112424f854d02661fec2bd88c70b8e0712012c4e711b21a0c02b851c80471d040c08901120e23ec00d8a9b0f6a008c03788a3004a1a140ca89e5026901be1b0868d153d008e00d8a9b0f6a008c0cd853680471d0403f818100de2aac14c81a9062201dc3a0807f030201bc5558361041e008c54f4077840a0574000840703620e5c03981990d5a0e6c2fa406f95361ed4480890711f60d8444788a311361d1c1b283b7080e01cc2f5803f049223f428f85c500de0bd41f480bd040d01b61e281ff0af6201a028c669091a06d2021c0f90b05008e2b082de8037006c3c88a9e803f0274021401b868a01cc20380230036155c049401b803e00dc0bd8a9f049201cc09c801500ee006c04880510a0201f43294051824e134a00fc023003e0d1454f80030cd22a6c124807311b22a9c4a28139080e014424080e106360e44151809b0e8e1d242d5806d080e000c039824909020c6c1c882a30442127c03b856101d625940f68457015e18fa036c14b00da031c2ad406d802a000c124812703c607ec1a3806c8137008c1a284070006007c54f807304920144240831b07220884334856111b22a9c4a28139002a01dc538832d0a46026c103828b016a07b421080eb0b861caa049c3c3071902460bd824909c211b403ec25b11ea09da00dc01d003602e2028c34514e22a7c0018a9b0046092403988d9154e2514203843b0352014454f800315e206a4124807314e20c6c07981d9004a125a028c38d092e009653887b5062a12c2011ca9b0c5900861248127090a1f5200fca9f003e2a9c00180f90b05007e00f81a703520b5a00fc077003e0084028807d000604e42038073003e00842e1824904aa008c1a8893b0a9e0e94012814f0062027406280dd0ef501f60018249080e0d4449f807d013202743d3407d806e101c22f40518ff22aac16b889b0b6a1d1c3a488228047190453885b5098500861248127154e008c07c84e70c36056431f803100f9007e00182490032007c01081cf00a22a9c24f854f155629c4033c19f1555009600182491556009445f846f05710096555806706d602640d981df03de1272011caa701220f7c03e802507020bc422084430d5a1dbc1df84e701f20924018815900461b3c26986ab02ce1c7c3874023812201f455384410886) (ReplayFast.packedGroup 6 0x22c553800d13ca04dc3348473005a00dc18188ab01560172016c4e71032040c28b81331011002e005804700ae2a8439a80030d921e6c54d85f10f6a0d1c3de81410c96017438b400b995a0134006824900e62aa409b840700ae2a84005803b05ea00dc32b818b002e0d3c2d784028017002c554800d026e19a446180571542000c01689d713ce2a6c2f887b5153e1d5416984030bb21b442d780010cae14d40c4807f00a200340238137001600b455486691186275c54d8a9f0eaa0b4c20185af0be207dc2ec87fb0c520a1c1518045018a015c55086d50d32031c0e48176808b04dc554800d0cd21d5416984030b5e015c55087b50be21ebc022811e80a304d4431846b0606085c2bc80c2805b002c554800d0c221d5454f400b800632fc61785f7005a2aa400680571a6e3a4c54d8c3f02161b4c03282ef006e0134035813715523a4c02b8d37000632fc61785f7187e00b454d810b0da6019417786c1030237046eb899108ba13ac005836f0bb600341248e41031e1ccc31d81a7153e0144740406b801a2aa40018a9b00ae04dc7498d37197e30bc2fb8c3f005a042c369806505de04cc360806b001a2aa430880eb05de04cc40c80031536015c55087b50be2011c067827313ca092403984070b5e0f94083803b042e1a840b8818d0dfa05240aa406b850a06046e08dd7132213ac005836f0bb6018c70f845d1c8202ac74085d50bfa016c15a814d116e05ac0c78732809b02640358a9e806f19a41248073080e00dc0268a9c81570c6c1a28073080e0aec2af80ab07260a6c17c8a9e80cb04dc0018a9b0d820d141ee81811b82375c4c88e1f00ae2a843da85f108ba27942758d37197e30bc005836f0bb600343348047018a2aa472081030cba0fc42d78335031e1fbc3fa80650e6601b4707863b0d0a029c0d3876b02e63a020c0c00d026e19a40398aa9080e011c02b8aa109de1f0401e82dd0356222c54d865701320b4c20188210be21ed42d788590a3e062433e817f088206644f2876282ff2aa416e817f0bca275a08fca9b0be2011c02b8aa113ca033c08f401380262a6a0bbcaa9001e015c550800302061b7c461865713ae279c036417389ce145c0c0416b8c76065a09bc00d00362aa206fc057154209cc0b9865a808f2aa40238a9e80d316bc0dc4047808e0a641a8800f00ae2a844f28a9b0be21ed42ba816b0f5201a42d783e501320cd433c846f0ff620c409b83771179011e14c8177154e0d4420380571542195c47683f7103216bc1398a9b00ae037c550400d953e2aa4006817700ae2a8454e879b036a1cd43de8a9a801b015c5508a9d0f3606d40db8dd700ae34dc6558097000632fc54e8519104e15043698aa70bee12244c08e81155213ac1d785db053239041a8800f0306112c2378e93001a011c22e8dc1030d060e54e81b506a2015c550879b030609020dbc7350f7a2a6a0c3c733030d06d60018a9d00ae2a8432b86c91536193c3258b3b0be2017438b41099c1e0f7408441b3995617da0d8ca9f1a1a13120d7c34f04c506ae54e824901d6211a0c3ce0f030d069e03182650baa069a059c5fd0165069e2fe81a681670bac02d402f8c7602cc3998e0f005e375a0d3c2ed00b501f6039807d1555019e03383888307189c02b8aa080b7016c0c18218833f08b40ed8aaa82170914085419d954e185c555402180422a720cdc2c503d101de5508077155503ee2ba80fb155506662b28aaa832f0afc132419380ae20445554191844e07320c6c6c31555016e15481e500b6071a029c0531555024e0498aaa80e301c4555406f80de2aaa0c3c05b045500260048aaa8307016c0ea4181846a2aaa0bdc1bd155505de02d820c82e70fbc555416b80b612420b3c587155505963028aaa82c71f1c55541618ee62aaa089c113155505761088aaa82b70ea455541598a662aaa0a9c3171555053e14e8aaa829723f4555414988d22aaa0a3c3b1155505061958aaa82730d6c555413780b614c2096c8371555048e39d8aaa82431f9c55541198f7e2aaa088c63d1555043e02d83a4821b0d6455540f3949a2aaa077c8a3155503a64a68aaa81cb254c55540e184f22aaa06ec8971555036e4528aaa81b327f455540d58e922aaa067c945155503365198aaa818f253c55540c594762aaa060ca67155502fe4fd8aaa817b29b455540b996a22aaa057c747155502a61ed854104520334133800319ed029e5558749112e25fa04dc13309ed0166370871480a72aa404d805315361954299405390b60d6c054805300b2027c04d835708222a7c21d8a9b13ca1b2437287b5122e0d1c2f888d1014e0bdc3ca851306061ba4373833c81530d6c0544083953e1584041861080a7014c54d40a98efa061a029c35b068e0d94174835b10322a7c21d86e50d9227943da85f1028a014c46883b504e207e43d9409b94e202bc208876d0f0a1dd41958aa9013602a43c38b5106ae2064178835b00a61a544f28a9b0be202d43d9818903f215c4102821304e902d609b814702b502be538876d0f0a1dd4195823d1552026c4f28787080e1d3c1ab881915360d0427e81430be204dc0ad40a993ca17a421d8a9e814f1b94141409b95520652049c6c90f6a17c433a89e50e321c3448b83a90dca0a341a3835b037a0d943f388d10f7a07e437486e704120c0c3ee87ef1092)))) (q (q (ReplayFast.packedGroup 6 0x3a4038830312ce20d437886e106e61674259400b8012216c00540138012000c54f80a3068a01cc205857905b60adc30a80e702ba0082005c0a300262a7454d86c90056024407987b5023e027404c85f1000a030405980b9018a007c017864900161b842b9402f82321f8a015c05d0145004e54f8009014600f427780050fc6030405c80bd13ca03142b0805d013a024454d85f10f6a00ac051800515361ed42f8805d01221f8c12480b30172012405b86c9002500ae0158a9f01462a6c3da85f10122158405980b90d920194009402b835609d420185af00aa00ac304805701fa166a015c0a3010e01b43f78334802703cc00f8118800f1b4c69b812f01e900160578087015600240518a9f154e0acc68680c3153a32ac04b82670452033469b80e30da606c4042898100260054047852f153630fc6e084eb005e30bc05180ab016202bc0438029153e3a0c4c08dc10e66026c2ea87b50be22a9c05c80bd13ca1b0405a8265116e014401680ff0142314c62887cd027e107406b896901a219f425c8303087200143f787dd034e166474983d711c215e40158035000d004e54f8087015e000c05580a30052030c655809704ce08a46868a9d019a34dc369851901c606c44c080850d9215847418aa7197e01fc3ec8067013617544f2801300ba139404e8a9b187e145c61782c907ba033c05780b101562a7c00187d9154e09640a8855f01121fb2067c223116e0144339808715361b02009c029010e028c6e083f502720a5c11188b700a2004c01640cd80a6028a061c003154e010a05bca9f0ac2023c30981270c22163420481750249028e5548009153e2a840d0809f111a004405140b184062a7a057ccf70007021c00140ab9bae021e0048aa9063101e61228075195a314409f867d00f10206066855480fb0994006404380862a7a03ccaa7018a2724173815880d709143648cac80c3000c67b808506121b4c0148a9f07ba387c19185611d021e2c13280a5001a017c30588c3100605a202dc0090b221192014ce4100132aa440a8a9f00122a6c55081a1047a10ec04f80ed032a14fc54e825100f1008654f82070df213e200ec1290019006600c801d0041009e02f83208047230c211401f8cae23a405e81ba802f01ac55340118022005c17786d080370fd401440098046007c00d8009015e2a6c03087b5080e04d454e868b013e0c1c37c800502dd008e0118aa8803702bc554805b0036016c01380df154d006e087801b1539016e54f805b00462aa202dc05b0f6a2a6a02dc05b0e8607f403980e501aa1a140048027154e02bc0f8851b03420204043849f01f607ca02dc07d00b61ed454d407d80462aa202dc027154e00240578a9f018a0c4c039849700fa021c0b08a9c80132a6c02d8a9d0d9202ac06681a9004e2a9c05786551016111c0a286cb1392039407087d70222163c00480b1019e25c41e740b18276048c058814d018e030c4d080b680b7006c5544027804e016c54d80f080ff2a7428c8cf71a6e06cc264405b80462aa2014c191005216dc12b82c700fe016a033c27b0581009e54d855f00e60c2c0578aa900362a74364880b0caa043c20387b50abe01cc1498163068a019c05787b50caa2aa400d8a9d021e1b240b1840703521a2c06d8225032a06b417d89d5004e085c40a840913ce050a0b1c6ad11d206a427d416183520684345401f803e2aa20afc26309e9057637c87a281132a9c0b680890522123209ac01b155103c6057813480d703c4221826e80cb01ac032405d80d60172020c06b0081029e03580a680df01ac037405380d6014a09cc06b0271037e03580de814b01ac052407180d601c2041c06b0105013e035804f155501f6035807c80ef01ac03b400980d600220adc06b047d0566035819c82a701ac12a414f80d605ea0a6c06b02cd052e0358164829301ac0b1414780d60582089c06b02250506035815c827701ac0cf413780d6056a09ac06b02b104ce0358152826301ac0a7412d80d6052a091c06b077104860358146823f01ac0a0411980d604b2088c06b0245043e0358192821b01ac090410b80d6046207cc06b0dfd03ce035811081df01ac414402580d60092075c06b021903a603580f281cb01ac07740e180d603a206ec06b01c9036e03580e081b301ac06e40d580d6036a067c06b01b1033603580d4818f01ac0e840c580d6033a061c06b0199030603588ba817f01ac2b640bd80d6030205dc06b017d02e603580bc816701ac05c40af80d60702055c06b015d026e12381088127375c6e084eb0e6605aa010ca9d0c360082045c13b02620a7c02d407f82be0ad2035ca9f06ba15d408740658f6a1b241da80531552024c372800b0e3e1bac04d810d0002234202ec1c10f25015e16686c9117101467418aa70276092c150805a809b195c1af40479a6e06c2022ce1f07a21bca020c8bb014d004e54d87b50be21b944998347002500de35680ba805b0fd412c8320801b3a0445b82af1d262a9c740845d0165002e2f887b505ed000e00180470016015c550879b0d921cd454d85f10f6a0d1c3de842f0c96017438b400b9536002c5538aa9001a19a42af802d001a2aa40058473009a04ca016c02d042a01040268516805b0134554800d00162a9c27380f90492055400189e50cd2015c55087b50be2145c0b88aa90016) (ReplayFast.packedGroup 6 0x2c40578a9f1a1a32ac12286c5036213cc69b843b04c1004e05187b50be202041a380130409002e00480a300161b2454d885b0f6a001c04085f1003a00240518a9f0006021c54d87b50016216c09b89e50be2006c16d8007010201cc2b0811b022a1fd406e801f049e1e843cc8033002e068c27d87af066a21941de833f018e0f3a00fc0a300122a6c3da800b0d92047c3c9401d8216004c10283468037002405180af010e002c364840b068a2a6c42d87b5187e0aac133821d0be234dc4f280b5003a1b4c12e801b003e1fd401081410ae20cd2010c003153e02bc0438029015630bc1ee80730ac2387c01981a309f6039c3f6807503620ab40068265022e383c09c401f8012028c54d87b500161b2442d85f1000e02040858013040a0d1a00dc00901462a6c3da800b0d92216c00380810be200040858013040a0d1a009c0a313ca1b2435a80590241002e0018009015e00a405580a3010e2a7c2058c3f0556099c54d85f107ba01cc42d8d370ac2387c16e8007153a32b40d5808d0492010c02684ef007a09140108077006e021400082db051e21640a5887513ca06c4156800d04ca045c70780a7034a1ebc09688650d5e012c0694007800e2a6c2f8800b153a092400d801f0092004c00180a300120b7408181ab153a010c553866900de0b4c0f688c307e205fa00fc087187e002c6568021000a383c00f826b0156000c54f80290012021c057800500162a740218e811c1e007c70f84eb187e0aac133821d195a09141848dc10502176c1ee83230baa0d1455388b7001a022c3058321030a011c02f402181622a7c05782ab04ce091418486d3054a34dc01c843b077610d200fc0870d822a6a00dc0030146002454f80af010e30fc155826700160c240028a9d04922a6c03984071c1e02443c3804d002234dc334803b091a021436984810e3604243608003014600240148a9f0086011432e860b0019002e0438a9b0d82028c54d89e50016001c16487b50036028c0438407013e1e1c05681428037002405880af0156000c0438029000a30fc155826709ba0c2468686c5054a383c009871b04ca087412e8e1f07ba0c8c45b82cb1b820d140078cbf1a6e06c402f801b015e000c04380430556099c030401b8e66029403f82e10035004e0588009015e02ac0018029010e00141a2800f07ba387c61f82ab04ce087426e83091a1a1b14152825d197e383c065899b1a6e3a040d88061022e01fc0e680a48017021c0048a9f014600a405780ab187e0aac133821d15361ed42f88007000a383c21d8d37185e002c16e89e5016a0074369825d0026021c54d86c08027387c4cd83dd068a017432e8aa706460fc40a4811f0b5e19e40c58013001a099408b81b1003e02ec03c401f899a01d41f0814712d1002e0438a9b187e0014707800b0d82007a005c0af010e02ac0148009153e13ac61f82ab04ce087421d8d371b820dbc2ed8a9b000a383c18486d30e36042400580af153e10ec2668d370361002e02f8223116e0b2c00583210ac20d140ad800f02be3a0200fc0af0156000c0438029153e010c27582ab04ce087421d8d371b820dbc2ed8e1f07ba0c8c00e86d30e36099400687550c16016a00ec0af0556099c114400b810e1b02003ca9b0006002404380a3015e1b24656809704ce001454e80430f0a34dc7078345187e003c03580070006028c3648a9d00862a9c499804e800f06c4030400581462a7c2b08a9b0f6a17c400580050166279400f8a9d04920074010802b06c2036401f802f000e1ad4167811302ad001e0588087014602bc0558029153e00140058a9b003e03140038a9f0012028c043801d005600fc01080d906c200140058a9b003e2a7409c89e50ac2139c05b83f90dca04ac46887af00d2100a003c0c1003a00ac01f8561153a00841b080d9005e03dc0a984eb1a1a090c6e083db04ce08a414085db000e018c4c88c3f195a091409c89e511a208141078c2f006a10ec69b81b10e6618ec132800d0c16008a01ac0a3015e00240558a9f005230fc12286c500da066c2d7821f07e21ccc305863b00f900be0048087014627943da85f10256049c20186e5029e199c2d787af020d007605880af0156028c0018087001600140a984eb1a1a090c6e083db04ce08a414085db1536007c54e800700c6264461f8cad048a03143f180c10166182436a86d70f0a043469b80f903621ccc31d8265008600a454f800d003a182c247402b953e02c405180af015600240148087001600140a984eb1a1a090c6e083db04ce08a414085db1536007c54e800700c6264461f8cad048a092409c80c513ca15843da85f10fc60304059802106c2036401580a3153e008406c8a9b0f6a17c43c3843b0a2a053a015cd3703621ccc31d82650056084c35a832508060b3c0898127016e16bc0aa800d066a115c4bc857e8057028c3d783b6804300240028021013e020c1ab8406804302c404380af015600a454f80a3000a02cc07c800b02a613ac68682431b820f6c13382290502176c54d801f153a001c0318991187e32b412280c513ca1f8c0608d3703621ccc31d82650042000c002800b1536007c54e80428043003400e860b131e123c09387e0803f028c09c80c513ca1ed42f887e3018202cc05c80bd0d920d1c4e48053026602d408688d1040a03e407987bd03f2)) (q (ReplayFast.packedGroup 5 0x10ec020800f01220692009c0ab015e021c6e089911c3e06c4049400f8022002400080ef06c2000c00784c10dbd003e05880a3000200440098a9f005202ac05780870006111405f8153153a049c1248cad1c3e3434121843b1a6e02a4369825d0036006407e84850b0a0f444ba8c3f048a06c44c082ad001a002c049400380220004051815300162a7c00e8a9d020a049c2b0861111ce004c0088a9f0006002400080210a02007400f80c5153a04142b08611002a0d8409387e312ca13441f884ed084223d445388db08ca0ac408e8557001d008654f801d153a04142b0861113ad007e05180130052004454f8001010e02ac057801d153a04140938cad09d6370421d8d3707b6099c10e836f0bb6006c0a980c51c3e048c05485610da618444c88063003e003401189a9134e040422d86f30c7600843994023800200440098a9f0036007454e8127018a04142b086110fc6239c2bf40218ea606c200fc0010022004c06287e30036141c4ba84d50afd007654d80068037005c0018a9d0085005e0038a9a8027004406080008023004455480071535003e54f81790c3605f403d83cb001d00460018aa7153a010a007c0c90129001e051800100a604e400380a300261b240984001802e002454f8003010e028c55485610002101c1ab861110320d140078011091a006c54d857100e6010c27d8a9d049e23bc36480070f6a042a00bc0af0012021c54f8aa90ac2000420383570c221d3c61f82ab04ce08a400d8d370da62a6c1a285710be210b400b401b80120d14554813d030a020c55340019552006c00e801f01462a7c54d89330be21b242358a9d00021d54356401f8146006c3648087015e028c0018a9f1c1e027c69b8c3f0556099c00d806b010a0f7470f8323003a2aa418486d3153a010c3aa86ad0362008200ec087014600a405780ab003a007c4cd8e0f013e34dc61f82ab04ce006c035808507ba387c19183090da600340d8811704c9007e051801b0d92000c01480af010e007404f8d37187e0aac13383090da6383c38d8265010a0f7470f8323153a010c006401d810e1b0454d401b81462a6c3da8aa9000e021c0578091013e03ac61f82ab04ce087454d8d371c1e007411486d304ba007c35680010036387c1ee8323004206c41228cad002500860558029010e3a042ea8aa71552383c08b8265116e003404582db004d007e0578c3f0556099c114809f1a6e1b4c00e8a9b1552006c0058017815e2a7c01480871d02383c1558267043a08a412e83dd1c3e0c8c2ea8aa715521c6c13288b7001a022c3aa8321002e017a00ec0030146050403981af02c5006e04386c0802f) (q (ReplayFast.packedGroup 3 0x18a00ec0af05b100660558732802b02bc134401381562642007c0b101fd00260048356801b00a42ea400b805222da003c0ab0bb50006051800102a60042002c0010022028c0a9800a800702bc0588011153e000405180870052054c2b08d0d048610ec69b80a90da60974001801b02720014012820f1186001c656800d0022028c000815300150036031800d0396004a003c001014604e40028025068e2a6a002c0af01622a7c04380290002004405181530ac23434121843b1a6e02a4369825d0006006c00280071535001654e8cad000a00f40188063118600340e58012800b2a6c0008005153e004400080a30272) (ReplayFast.packedGroup 2 0x2aa40008d37013e00840048406800300040018cbf003a005461f8309000a370414084eb000e006c74086d30026007c006800b000630fc26e80248017006431d8265001600440118017001e32b46868c2f015e066a008c08b0021009605781b08047021c014802c8043020c008401f810e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000a00000408000100000000400000008a000000020000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000a00000408000100000000400000008a000000020000060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000408000100000000400000008a000000020000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 85, 87, 91, 122, 156, 175, 182, 205, 207, 231, 234] 0x4800000a00000408000100000000400000008a000000020000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
