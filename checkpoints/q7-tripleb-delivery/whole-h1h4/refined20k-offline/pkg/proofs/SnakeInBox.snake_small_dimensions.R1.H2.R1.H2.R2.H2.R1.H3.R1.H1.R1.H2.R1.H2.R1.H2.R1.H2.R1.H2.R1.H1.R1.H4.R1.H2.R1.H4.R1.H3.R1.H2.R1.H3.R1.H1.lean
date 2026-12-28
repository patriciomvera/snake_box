import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0x1021f42e83d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb5d64234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xed5d3254)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x107607262)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc658523e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d88a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf4de2258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1ed)) (.fork (leaf 0x117195) (leaf 0x14167b284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c718c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x101dfc260)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc6250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c678c7)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4b81f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd8daa248)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10a60d418)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc9d8c240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x114e22442)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc2d7e23c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5d03a)) (.fork (leaf 0x1822844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf8dea25a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe95cb252)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x124818)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10960b414)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644a889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe2dbe37a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4e01c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12d8aa)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba16c2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10b13d) (leaf 0x122814)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe7dc8250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1378be)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023e470881)) (.fork (leaf 0x17e2844f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12589a)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1338b6)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1368bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc4581300)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfadee25c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63d479873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x145683286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb836e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a432)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x123816)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1422741081d)) (.fork (leaf 0x1111a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeb5cf252)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x11de34270)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb6d66234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee5d5254)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x150870))) (.fork (.fork (leaf 0xea19431825) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc758723e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xced96242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c7250)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x118e2a26c)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcad8e240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c629c51883) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c1380)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x115623444)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc357f2fc)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7506a)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12e82c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1318b2)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea5cd252)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x138840)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd7da8248)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x109e0c416)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x120810)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x148689510))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe35bf37c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114621440)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846c8a1)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e80c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf7de825a)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12681c)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda1ac32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1171a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x129822)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x20220438841) (leaf 0x126645274))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf3de0258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3345686d)) (.fork (leaf 0x10e195) (leaf 0x1428d4))) (.fork (.fork (leaf 0x102145) (leaf 0xdbdb024a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea39452865)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130830)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762744d893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da394668c5)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11f80e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfb5ef3dc)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc71873)) (.fork (leaf 0x111197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c728a9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x106605262)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x101153) (leaf 0x12a8a4)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x11ee36270)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xeddd4254)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x1328b4)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc6d8623e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744c821) (leaf 0x160eba572))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12789e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x10e1b1) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13583a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbf57723a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf55e3258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181ed)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x101147) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10d613424)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c718a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc638a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c668cb)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11862926c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10ae0e264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xca58d240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19222424809)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe45c124e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc357f23c)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b724c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe9dcc252)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x11c63126e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x124898)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x109e0c264)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc8589310)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe35bf24e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc157b2f4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf75e725a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1181f5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc838e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbd5732e4)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c470881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c8a8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x142854))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdb5af24a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10c611266)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1005f93f0)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc4d82302)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x110197) (leaf 0x145683504))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x123896)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04406)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x12a824)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x11e635270)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3785f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13a2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd65a5348)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758730c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe2dbe24e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x116a2b)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc05792f0)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x11218f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10213d) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x102dfe260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1f5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13783e)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c861) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f470881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12581a)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x133836)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c62ac51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf825e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13683c)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc3d802fe)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12e8ac)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdfdb824c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeadce252)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1388c0)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2844f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d264)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120890)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1322240c809)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe3dc024e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e88c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf85e925a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12689c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1348b8)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619431843) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1298a2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb155b2b4)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11d80a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x20238460881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf45e1258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x115195) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10c145) (leaf 0xdbdb035e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1308b0)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11762744c)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e639c71863)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f88e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e899) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd4da2246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x106e06262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xecdd2254)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5563234)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x11f637270)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2616b88be87732d8c5bc43b1975a087c5d743a390361fc21cac92f0ae218021c1c57307050e4e3df89c70f710906120893087230e744a0438385420dde43689e110e10dd62b9820886d715842ac4367926a26b41d543499b0a06846c34341932e09020a8c12902a10ca66a88d53111622340c242fb8d8e0bea193c277022d0c964b38110862f230c4ec88c886270cdc4d48332861f325c65643059a1a066c68743039b460c0a017c02f12510b961728dac86070b946d542f985f224ca180c87910ee250a121c9310486265411f42ff8ae221a217ec8ff0d0a244a098c92b0b4e04c42d242fb85ae1ed217cc30d133e0c3a17acd51072a354a174cd9907ce366a173c6c70f690b966d381a51b510b8e2f385e502d50b7e15088be85af1e1c16b42db8cb6276433042d98bc2177c0b542d78f0a05aa0dbc1b712590b4e3ab875912850b26164892e82a305440c242cf8e96278c3a442cd848624c2104c2a1041108fe11f89308597176c49b408d811a12dc49742c98bb60ac2124c24912610ace0c2829f0d761d420a5c92d02960f0c0f8413b8f6a04ec3dd42b18c0224ba157c18d0ba6157c2ac4215925e051410a42ad839e0922155c7710f690aa60d8892c854f189c14f42a58e9a27843a842a39252020412880ec854320ec41e816a853f1d6c3aa8184853b0bc43da429b88aa1d6c38a42918f8a1f240c2428d823604740b94213925e08544c3821285170bbc175815e851337246ec41fd83fa303a143c1fd18190a160fe8c0a850707f4604428183fa301a07cc0f9164909fe07c8b2284f303e4590427581f22c7a135c0f9163907ae0f58b1684d307ac58a426783d62c4a132c1eb162109760f58b0e83db07b457c425383da2bda126c1ed15e908f60f68af2847707b45784239841a2a4a11bc20d152108d61068a8e84670834546422383fe29c2102c20514c108861028a5e840f081c529420f840e29420fcca43041e07e451a4211841e28c2104c6c710d1080e29d853d12850806358887b0dbd07f66018001180907c60d6892c83db2bb40c68aee83d72c2c586814d925a05342ba892e83732bec4bf8afc82f72c9c594810382f624b207ccb19032a2c6a06cc0f91585002e0058ad31586040c005820b041a2b4c06c8a8315262a940058ad515762aba081ca9712ea2a6206ccac314f225a453d400b842203641068a9504162a1c1048a77040a299c08181eb03da07c40fe81b90016375c6ea89f68017002c50241b98372284a0fec201143907c60fe8a2a83db07c451d41eb83d6292a081c20314b10366106820b03fe08141038aa915562a5c54c8a9315062a1453c8a7314c2294c08181f903da28cc51a8a2f1446036451041039486040c51e4211957e2aba107c20f143e061c510420f83da288a106ca8903262a2a105c1ff041229d20ffc20b041a07fc0fc81ed148a291c51f8a33146a28bc51180d7144108361038a548417081453142098412081c1018a56841308145324207949a000c527420594b6062452e420383d607fc52441eb83e207ac51c41f183fa07c451441fd840207f450d42018402080c6ea8dd313e9080e0058a02840306e450841ff83d607e451b41eb83e207ac51341f183fa07c450c41fd83fa07fc6e98dd113e507fe0058a0083fb06e450741f983d607b451241eb83e207ac50b41f183e207e46e88dcf13e107e600589fe83e306e450641ed83d628540f681f11b9a372c4f641f1801627ea0f6c1b9141107ae0f581ed1b9e37344f741ed801627f20f5ca0b03732494503400b924227e2004c009136e002a0d5c009136a002a0d2c0091366002a0d0c0091362002a0cdc0091356002a003c0091336002a002c00512a6001a0cac00512a2001a0c9c005129e001a001c005129a001a000c0011296000a0c6c0011292000a0c4c001128e000a0c3c001128a000a0c2c927124624fa0b9c925124224f20b5c923124e24ea0afc921124a24e20aec00b123600220adc00b122a00220acc8f70015055e47a800a82ab22b400541539056002a0a8c6dd000d053e36c800682931b5400341478da6001a09dc6d1000d04de3668006826b163400341338b12001a098c583000d04be2c08006825b15fc003412b89a2001a094c4c5000d049626180068217120c001410988f6001a083c477000d0416238800681e311bc00340e588da001a071c46b000d0386221800281bb110400140db887a000a06cc4390005035e21b8002819f001c2188004819b001c21780048187001c2168004817b001c21580048173000c2148000813b000c21380008137000c21280008133000c2118000812f000c2108000812b000c20f800081270ab4002409185560012047c2a900090216145800080df0a24000406d82ba0012035c15b000901a60ac800480cf055c002406582aa0012031c153000901860a8800480bf053c002405d826a000202dc1310001013e04d8004809302640024045812e001201fc095000900ee0378000806b01a4000403380ce0002018c065000100ae030800480530174002402780b60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xba2217cd93085d125e6c8842e869335bc1a444099ada0d221b2cd6908110a1e6b28286850b33f4142428399f60a0a182ccf9060a0d946834305860a345224accb30927327c248cc8d091f31dc213cc61084b0f5c6264275983e09d2133cc1d04cd099660d82648847305c11e43d784460f5c2128c1508463092212c42518650f5e1eb8c4083fb2f940fe423397c608ca110cbe104410a065ee821084471234140842717b6088c5f54427884e2fe2246cbc509172ec4244cb9b090b2e14214cb7708232d84135cb4d04bb05c459c423b95ba06c20b8c3b502e209ac12e8aff15b608ea0b8c17116550ed6562828995362ac2041ca2f010508e65168082846f0a2411b82391b7d08de11b8dc685130a241da82391b790ed611b8dc486930d246c183b51af10d261a48d8c881310246c083b51aed10261a48d8a850f0a1c6bf83b51ae90a1e1a48d88850b0a141b28d0a850b0c1468c428385060d946844283860a345a13cc27906ca341213cc3051a2509d613a8279084630b213cc425187509d61eb8c4884cf099c13a8423185509d62128c3884cf0f5c623426584ca099c2118c2884cf109461b426587ae311211ec23d04ca108c6134265884a30d211ec3d7188507f60fe823d04462fca11ec427180108ce143823304462fc2119c42717fd0886142822104462fba110c42717f90846141821104462fb2108c42717f5083e107827901522c0c133420f82e22cba0d8c1b104ea099411e8b00836305c45964083846606c40418221041e084421444039af622a46be43b789660234255840886d706240458410869b0624244848481430624050808b00e10c9606081e504e20fe40c0824a85fb06341b5419b83361f74417400980120bf2156c93104a20ab2100c0050401009e0158027022d09164988241131609120d5c34d03560edc1f8840285b70c9408a419385b624c204fc193013d121e304892e8907181449744818c0e24ba23fc603125d11f6003869a88f716b44954309861224ca23cc0010d4911de0d088b2834b069447c4475800a1b7a239c1ab080503b6076892888e31974498446f8cb224c2236c00308f911ae0cd882e860f0c1c499430b861624ca186c30d12650c46188893288d306542c74467831201c2074c0e9125103ae075892881df03bc494402d830e00b20d9c1b312590f360d083cc835f06bc4964197832e24aa0cec19d1255067e0cf892a87570eac49a4465831a1562231c5a31255116e2d5892a88b3169449544578356242a229c8c3126d11464638936889722fc49b44498cbe24c2223c8c9126d11164628936888709144984247848e24c2220c189090909363308930846b196c49842078cae24c2021c04308b624aa054c24d01522b8456c8ad7024624a2054c23512522abc5598207152e02a454c443f839e10f6138824a887733141f78cc68333066449542bd857a0b0c0af4439926e176c20a4437817e02ec0af4435925a05140dd81b6886709dc028810c88630dc40af442988522902174c2e91b3d10be1748d9c846b08d45664083810629b20d8c1b114f90b7663982dd18e910b65d68615175d10ae66287cb198d10765d6861b175d09f6145834b0675088e5f480f517cd08365dd8bbd175a2ebc5d089991731082e639875d18e907fe300892e83db0ccc4b7833c81cf24a4074896b01cd07ae14b830883730a7c20e8184836b06d4496417b91aa233c4a140f98f8e1f0c4a140f584fa24b206cc31d0f9624ca037c1870889017602e806f02bd032e49785710c1e1812005c1b9085603e40f58205161207b4111817b001607fc105820d15d22b5c5758a97155e036454b8ad714d2032c49440d994e22a1406c8a9715ae03d453c40d995262a045488aa715760364567417b82f62a845578ab684472abc1118abb15a2002c575442b82e22cca0dccb47168a10ac59a81b9166d10ae1028b0504d209fc129c17116610816129842b046a2b441028223157910ae573823515962b0c5728ad912f62b5a11ac205156e2aba103c1f9153908160fc817b154507e611a842b085a0814103842903f110b60418a6e885706c453f4429947a016451f442797ea001c5fb4425985e001461843d7987a1b9c61f436599fe0d9468043b59ae20ed46b942e985d2366c1eb8d9885d30ba449b42399b7206ac6dd42379b8200246e1422382f62a9c11c81b104162a0a0bdc23702f6020c111417b83622a02041ca691252020c5354171964e05c4593817b12621654594417192562ca40b88934884730843648c22884324b40df804b055108c65d68231175d06c653c808d14f506b66368c81190631cc63a8c67134e317a030c92d035a01840d8441f832605ca20ec6af0e31106e40187fd12850e5e6a883971aa5106620b862905a5105e315862f053d105649b88bf13ce231a081c1030b2a24c20e8c1d103a6057a209c6c70f7d10460e9807080b3016449640af815602bc0af440f86f60de40af41518f7e05443da421b843605ca206c08101d1102e6a8887f1aa507ee0fb895f03f50ed61da89348813045c0c2800505190f66499832107b20a6418344078b7616dc4a144058b7216fc4a142e99b32366c17488dd1265100630e861712850ffe49886810bb619721f7c7db0faa06121f6c6ad07d70f9418443e3930606ca1eec62112850f2e44088851285)) (q (ReplayFast.packedGroup 6 0x152c25b420f8286083a2f5c143040902ae0418143015502a60a180a88423050c2a58083042109ae0a1808304d508f6041854b028608f2111c0830286152c1118c8e876b020c0a183b48513020c0a18289178d05c60a1808302e108ee0a18083047506c60a180830361127e005849e8813100c20442e988060ba224cc40309310d962018364899f153426744cd8a9a1332141c35905050a161ac8ced0509178e2a68d22855b153469242998d6e0a644994271926209c415645d99262091c4bb82488bab0ec45dd45d381de255407645538d86154a2e7c7790ef605aa2c4c8d70b1106de0478172835f06bc4c681b689e324ac020825909e117365d6822f175d1726499808107ca0c1a2e3c9370bb6112a2e1c5db125d170625587b8848b24c412882448b7324cc1a582f88b5f13ec41883768b5b24c42ed893107fe1a044e886568b5724c40bc826f048d16a64988271014a110a12ec08302862d2c12e45a784b203a22d2c6ef0b4720543f840eb925203ac4af80ee877f05041df455987ca15621dfc041077e068a2d0c2dd18ce312c629459f96ba15e42dc892a8b371b84372816a893b208440a83128017050c24e859f169216742cd800a8b3f083c005459d8af22cd22a6c93506e6346a0a1cafb02862bf2041c0831251152e2a5854d12650d661ac89288b3708140544037925600dc1d98199828206622ccc0b30a6113de0dd84f68b2f1a9c35c847882472b640918ad6828f051c438451b8a3624ba0a4c0530b2904de0a481370f7d165601b802c808f00bc023802c8b1f1b1c43a458d926205e429cc2730485051e0a388688a6f14e429b89428b1709cc496452f853e14bc0c241b9853e06e22c4c83108a515162a28718875b022c038423f875a25020a7c93104de08fa094c7b5029e1efc09481848b0f12cc3da45859a96135c2938d5b1aba0bd469e8d448ab302042ac41cb96ba072c5af4583829a121a2c0cbad0c3e2eba2bfcb4b07050f7e1ef847283632abc0d84239808603a2041c2390086020a2becc5318cd15ee5ae85b516bd00a6076802901d115e65ae81c316bd15262a4892e8aef0a441c987bb0d7e12a40c24575895e05aa2b6c7c909521eea2b5cd311a89158e129827e8abb2e0c5c54559828207d22abc273059915565d68623175d04b6240812d03fd154e354847885770b0415d815e83cb07940f3815e8aa307640ed815e8a9f022404f4135825a04d4435454d98220a64609435999de0d64678454b98221adc609454989561eec09584808a8f1efc09487b4837306140dc86af0a8b26f438b4543925e183c286454188c20a9229fc273021914f665e8cd28a77334c6734535896205aa11fc179047d015602a84f8829f1aec3df814f0ea514ce29982910f7514ce25585188a630d2c19a452f8d621c52296c899053514ae69a8d491ab507b61b081ec8a5303640b9452788120d94172849704a60c0c13f45258672268c19a452197162e8228dc6110956120228cc291030a1aec3df4517826a04bc2434515895e1102253c4a7125d144e05680b102bd144645483aa8a1f22a41e387488a1b15c4243450b8bce141428182e289b30a7c30e84d88a13081c4e8847082d305a40af43ed87da24ca283c26f049514162c9859102d5140e226806e8a0300dc20642fd8b220bf227fc6ab08f113f60bc8165125619ac081824c894f129c308848089c302cc27044fb90f621f40c243e3925a0f8c154443186de10c2206c92904b2103227cc0370162058c01644f7827a067a27ac681125d13ce33f866508e113c649583bf0282139e0cb89890331138e0dd81bf02e50f9e040830883d724cc1f3893305160d1c0f544e184de09540b0824a89bf00e40be802c86b30d64403893289bb0b14163815e89b7020449944d985a6185c14f4495906e1b0423c449380fa03b2248cd2d1a8109e668f8cf504f1123e6658cde891b328465d448b994232d2244cc79191d12166278c628847313c63442818502108a214cbb3178d109e5d98bcc884b2e1c5ce4411970e2e8a12ec25d16f102ae0558b5487af2cec5aa43b581562d3a1c1cb3b169d0d2611e8495199908f611e8493196d08f611e8491194508f6111848f1921088e108842718f50846108842518c908461a48211047a088c60c434987ae3142108c349042212345ef43498512122c5e4428984d612245da426b84d612145cf426b84d610a45c4426b84ba10445bd425d82e209ac5b24171815609745a840ab847605c459e4071831202ac03b81e700e107e604d8097070506c60fc8ac703620ed456f423b83f208ec1448ac885d30d24174449986921262204c4090931135e6a78d6089ab35346b044d39a9e357a268cd4d1abd133e6938d3a899b349c69c44cb99d60a12264ccc119b1131e6618cd6898b330466b44c3992e32ba260cc99195912fe6378c84897b31c464244bb98de321a25ccc71190d12de13a8c5a83fb2f4c0fe44b597aa07f2256cbab177d12965d48bbe89432eac5e0449f97022e4a005c00b16e112760058b6e83f312740fc8a9e893b2a6c55a42379b6208da13fcdaf046d09a66d88db484a736bc6da40a981522d62107c0a916ad002e054800b16b508161078b3e81531274129827f04d202a41028b06893b083c5a1449b841e2d0211bcdb3046d0b966d282e485d3365c17444999b2a) (ReplayFast.packedGroup 6 0x19fc041425d8baa19fc12e44898bba1222261c5dd09850c3e2ee830e815719fc055426b8cfe1754135423d8bba175433f866f04790ed633f83b4851319fc2ea828882e319fc0b841b18cfe06c21dcc5d50771127e2ea849e801717540058b8117290b966d082e48607368418146a18bba324a34fc5d516fd13862ea8b7c84af177464a41bd84ae06f40cf4419903e11843a4433d8d8e21ca153c419054e0b4a111c33512e60cf2108c5d50bba19fc1088489091e088a0f2c1e509c11a761d88b968d372ee45c184248d33235c0408932844f089c4a04427884e0882247c48f18bd177664485dd19121dd464545dd92660bc4645422f974e0832115c22f045605ca2eacb7303ae2dd20efc92f17322e942ea41d783be24c42ee81d7125d1a5e059834f06691a562f881928bb3334c2ec46938c363522348c6ed0dde05aa0b4c16f02d11a3e21482808d1b2e0c1d88b8b0c4d1a2e19d89a50671053e49883f9029d1a261b080a7066d1a1e1b080a706751a1633f8ac3024605c2310c16b0c4211e211dc23b0cff2a5c05b8a9885d32e345d082e88c470c1463545d98c76188a2a5c34b014e0ce226bc1410cb911a609f81f686930d6c1a28336862308845db8bca8507185c2344143839e1762022c309008a0c42041c66f0506050c2a5808306923392110c66f04410a063378280846719bc11944b58cde12d20fec66f03f908463378210844719bc11144cb816624a2201cd3d0c06352420184d71a62132c694840b1ab519ee05f8051005916f649b88db0ee2114a295c2bf09830f1c1b341ad98a631b40d684b9192a130465484c5197a0d6466984d10c7614ac26545ab926e24043c0844a8abb2eec106842d0ab915b61b98934829f24c42d5896d029d158e5ae85bd16bd124635d87c50f7d10be639876518e90ba61d88bb6850f19bc69e8411176e2f2c1108c5318ce31f46498ca51972333c31886031a92135c212842905021214244848b04f234cc6a28d5d06ca0ba41728563060610bc1438d571ab2102c694849088f735446a9888d0cd9116e23d89bd08b514662b685188ccf199c33989428cf300140c2421d80f603ca010c07b0041085e10e8217128111962b984648cef1e542204675926e1e24225467187d20f4c228466f97b209845eb40a981522d2c5a9466d9aa217e46a9466987ea0bb42984663849e03040b6843e8cc30fa446b830c8cbf0a541c7465d810209640fa865b932607ca27ac0f50496090c0e784f48c0f1fd43fd8607011e0c220a4c16f0291039e49483550082039a32cc4e509d205aa0e0c1c1037a250232bc7b513ca1eda328c7ed0dce0cd21a0c3f902f2092a166ccbd1a92334c31d861a84ab24c4059825512620d041664507839e141a325c631048310ac66740af9262094405782408c930a440c286bf0f7d133e49880c10b1912b65d6822b175d128625684a1175a2ebc5d28b9913322e5a266c7f50eee1fc2156c25103ba092a142c2850559099614284cc84430884132420f841e2daa054c0a916d90ab615684ce8c070ab469b42758506332c672426784ce152c13a8c5c8bc7099c62c430584ce315a141c3050bc5031e6748282818b0314063426184c224a205ac60b126202d413982cc8b870fe412880b302f2141a0f5c8db03d50f9e49983e507cd169e1f486028b1309cc2e144f789ee24aa1dfc259077d05260518148889f24a4226844f0b4e24aa2a9c6e10aa513ce2c4893687db1aa41f644df89e624c224ac78509290ae615c84de854724a41a582a282c701440b145f9874217e20d7c1af1259142628489308b3f167c5af43d789360f5a249c4931251044e04481128c87236c222463f91ae24da31ec9370ee2162231dcce7050518de3b887ba818f031c0af46358ee224da19fc361067d02de05b8928822b044c4ad811486b30d6426641638146058c2ca462f8c5e10ac4994633999e18c62f18ce30609153e5ae840516bd07365ae81cd16bd0086010801f0032086c2a7462f998a0c8c663462d997a14ee29d82828c5731cc3ae8c74891f31cc4d38c7484f3123c13c45d38ba624a2048c09102e518a64978b97085a189e5d08bb68c4b031426e423b92522abc11d462386ca14ae156852a834700f40df81a28a9f0a342a7421b8432086a280c929069624a405885008bc324c40598244856324bc25885e1056118863bf878302d510765d68baf083a18944a1423f875e08fa106cbbd041a2e5c5d045818b0215540c243919aa2354c1cb839089b724a43fa84da8bf30e7c0b9888b0bf1180e46d86028c370ab469a46158cde225c22b460b89de13b40b5410f821a25ac0874609811a1ed2303c7fb0fea0c32302c8150f69180e499835501020c322fdc099012a17ec49846018d0207fa026c04d05b517ee335850508dd17e600181848bef1b1423c45f5925a06cc4ad81b48be709640fa45f184c207d22e1c93101ea09dc2e185088827205420945ef841631f22f6c34b05e21492090c11f02422502024c36d126d00fe024803f03e50b7e16f89368477048c11d4585851614c22a6c4e90b26118428145278532166c23c440388061612102c143169624b44958b370af208145a98b668997100c293435986b2132a13cc54d06b209e2143c403050d0c161ac83048937050c24d42818a960a02132c54b04c9099e2a58266896f))) (q (q (ReplayFast.packedGroup 6 0xf82239c93705421052232c2a108c910be36382aa845b03d4116439f828a120a1c0c30f09890d460a4815e869319cc21741ad8a260cd205fc57b0ac6061201ac67d01f100c6494836d126e02fc3c48d631202336c4ec82bf05d215b40428035017e02142b6836d126e1e246b1890119b6276447f88fb1b1e0afc174852b06d20dc40be817902ca01b469e828b17862cd401d80311962326c2f5842b0c7a02a469485bd08a6002c5c183e9119a2e3c2bb84a10d360ec424b8b99174a2eec35d82670d921a3411083810bc606b4625834f0c4d00d602b8361014e1a241898349069e0d4464d8c4b06d234f4295817902ca01b46588bc3166a00d4087827704da09ec1c88472870335446a98381073e22340fb821b00061462364c5eb0d722d2c5a9469b892e24ba2e0c2610b8115de2bd85630a9e20442bb44738bd602a40058ac3036211ac5c884a105ca048c2158d8f126e24bc5cb8473174a114c2ae88d70d7634a418281ad0442130c12e8aae817f0db449b890105d20afc1b08333017e02ec21845158a2a207c36384af0f2a1f02324c9370bb611120e2c1c502e5190e2bd85630c91189e17489010d1110be401842e8bf324dc2e886428be315341f082e28b83196c2f845bb8a260cea217c8fb11a6115a114c22903e5052e13b814a80db05f4217406580ca01b42fa422d829a07c2114c22d045205ca2c0c46b0b3a1ae22bfc67d0891154e6b18364890707140d7447f88fe120c4eb892e83db0afc0f6435f86be0cda25dcb8b0c4e0882235c3d70afe13821fbc2a10bed0dae030836a82130fdc0528108855b0864156442f82ea057a156c13f03f504260bc82730559041e2dd8407020e042407c846a884f174433583a487c320ec2a941138236044a1d2c46f139a11221cecc5f097e12ec6398c75085e31ac3b083050b020d0e5db823285d30fec49a425b884a08ec0f140c5818a1bcc497869b126a0fec1f040c5818a24d2127c6db125d06f618286c8835719f4243414789661202062c36d126a24dc3b8892f126e24b41e183c711521bcc2ed892b0af22e5c59b85eb0152002c2798d631a5205041d983e11202336c1b781ab189632c424b842b0d8e2b0c2e081b107ae1ae45c88ba50942157425b856d08a60cf42de83e917060e3c1d2837103c62e2c2fc80c5086e109417485cd1786109c11985e3028e326c3cb849d0f7d031649583b3131a1bc412780c5034e06a4125855109f224a20d5c92d078624ac497893711521bcc2ed84f3076626341f0890106de05040de83c507820ad42b6837108a60fa41c7833d073a10dc1a1894104b606aa37bc55106811a164948aaf0d091bd664082568de724b4498893507f224ac498816105711bc6495824f0de107fe4208710824b07fc0928486850f317c1058488828f317c10584bf18d6320412b84c506b20a1a092c125028d1bc60a0819e8dd70d3c11145cb8bb6114a239c9370b9616f20ccc2590331051e43881470a2e06121f0c56d087102be2a880ae84d30f84239423784d208da374c7bb13be1ee21d1c901074502d641d883d01690a1e2ec828687770eec369c0410da50e8e27583a2869b333c0634143926209bc0a1433f869a05aa12ac0a7067d05b6498816d04a909fe2f18c6a83d3334406340a183d20282129c25304fd18a631482208dbf277c2e046dd83620e0a364cc6b0d3f32042ec469d9962122a34dc3f51269192e246864a89872e0c5c584110d9112d665f8cd288d7106c235428189da168a135cb8304d61a3c34e828084631f243de4227975a2ebc118822684cf12d413341fd83fa099a25bc4b5096d0b960fe84b684d30b94134425385ca094a12bc2570985198e12b8caa8bb3095c654420f841e1a7a054c0a90d3d08ce5e8823289c32da427041bd837a24aa2ebc3f90cc514ae29589348a4f027405c85268b87073c2e1454d8dca153217ec5d7106a15cc17e42e985d21a6a1cdccbd0bb10e661cc839b0519168e3fa85a2809b047402646db8ae6180236cc075014117762ee8d528c0324bc25986008daf334c6588cbc86d70a34088428980f20daa140c28905011ade35b8d508dab2edc21346b3996232e223ac29109f611d40c241439262093c0a143b98772104223ac6bf0d6611d20cec19f12aa0672102c20509c11a8663f86a08da70d3c16846d1958606c2214c4290501107e6a88d5306520e841cf841e8d9f09dc08646cd8c063522214c6af085117566398c75085e17522fcc88d0bf1078e59b892b125a2d2c2bc81e28bdf17bc35046cb98ce128a364c69b07622eda35dcbcf04651ae65b384e0894731f4350434d89460d320f1c383077107860f081e302bd09c649880a504e11ade29c8d528d6b0ee45c646af87721092356cc5518cd14ee63e86a119490a1e65e853b050d1aa611580050b011a6e5c68b970c522e8434d46a7997218ca110cbcb044114e61cf83a102e50ae649880c10a71028e02880a30571105e32c816b08c201ba153c417054d1a9601c802c887f0294128843e85bb0b74625447386a211ca244c48509111a8e1b689368a33207c28c45c18f9217021a1c35d06860cda33fc12b053d19be027817284572eb41158bae8bbb220c44489428bab1d840c244978d8e207c25986568607125c18141ad8bba36840d644039b42100a143cda10bba0a1a041c5dd0baa) (ReplayFast.packedGroup 6 0x1dc42f689328a070144496443d8d8e21aa1ccc39902410c9621d80030a51079e1fc843d064a079c26e858489f7146c14f4163858e058a265c2b50d2d113e163828a881b1d6c15243cf87d20f3c22843d1852a036418342a389960a8a086c1d70219081e22389d50895078614f84fb0ae221d20ddc63102731a74668406f80de24c449a83f9125a05e415c410d87a2112a037c56d0dde240427785a30f02140c206892912661b1c40a818701020f9428a80a7125a01bc17682eb065e0a2c14e867503c2043404685d10a7e04e434a406f8dde24043c084ef0b4a24a42d1850312660f94040840d0ff61b1c40a81870b720f9c303828f03c2020404c8095012e029c227806f082e117449685b701ea09cc2c482070375145604c8095012e153420b892b008614540cc892c837706ec49545b7814e1824146819507de1efa281c9010f02026404a8505125624d449489330ada0db422581d70ba206ea206c6ef09de0164281892b12021e042d289290b4624cc3fd818700de010c49a840d015a10c2281c5930a0509c6498850b131e09c22ccc4ab0f921dc436f86368ab324ac28284588013229c00443bd90360ef2004c825001106ee12c8558827b24ac09e81bb033911c6023815e82cf11bc238892d01ea015c0f8810302ce24aa2aac3b10aaa24ba291c08d0de501960328673071d083e1078b5d015217ac59b8b3513222d7a241c79305320c1c1ec86fa809f013c49441078b6e041a11ac0b304690a063b9828082030d8441086c7059d03de07b810088cb025c232442780da1a321fbc09d07ed0f6e40a859882b7056c291414b829624b20dac1b51259072e41981ca8777109c498439f873e24b21abc76d09050c5e15a83ba840f081c49842f3862e24da050c2f30141098e131835686930f6c495410d81ea0432160c89b069101561608054874b0e9449843e18ef20f82161c1d30db1052616181488a5314a466243c9813202e41e489368e270fd449a4711803a00640e2470d8046007c0e2470b89c606722d1c76d0b45139e273892a85b324dc16c82de818f031c6678cd10856327424546278c4e24da09bc1370309172e0ca843a83c307840e885ca8e1324cc14b83ea82db24c41fc816c8e0f1374334465f857e1a1a0e0c31f038111b63ad846c8b332084053868a8a7314e432f81728a53331c3178528861b059449541b787f216620c8c5d111b211420c7c933052e0f9a074c191031e03a2080c11b01fa040407f80fb004d013e499834b00ee1c142e9830d009e06da249c11b09251c16499834b00ee0c2237bc4ab0f6d08d612886f6840f08d44e98206833324ac12c8141033226240cb468786961a1a324c649126d1c0e49b89010f02192632489eb0b8d114e2e888d908a519de1b68934814301dc05045cb8cee24ba031c5cb126d017e02f81f300d6018c0d7402780c20aa401381728dfb1f443ec89428df70c644a046f988563272379c81505cd1826304811680cf3344318405f80be019c0d74351914a250a03ec9290376138c146807d0ba50af615e835087b705941ed41b5837605140da44cd80ee174a1dec6e309990d5e1ab83bc8b03126c4968b4b16a61602378cb8b03be2e9c2ae44f792560ecc0a084e302ca06721edc3b309ed08a61ed82288d9f0fec1fa84148bbb0dbc49a44f1886e0a2212ac34b04a9130e2ee8d50806724d401989d90ee20832201c81f09521f02045c08b0d9d06760ce892a841b15b41b68452806724b448082e91172363c019820d11b60fa43788928841b2f0c10684f112510836495892d126a05941e6852b0af22cdc2f58b4b16a61ae446d8d63041a088426181e3047508361058c5f1896314c63384a311ae082c62f8c4b166e17ac054892b125a15e45a58b530d722e4446d8b8317162e9c10686bb060a31ac64086630016128425b84bf04ae34a466d842b098e0d6420186c713ce1e5c3df44039936329465f8cd30c76100c3188ccf196232e2378c92b126a05941b780370aa217cc03a84308db701d42f9469b86c60d740e04033925a00cc494468d82be137433d4033925624d40b2890107660dbc0cc803711b60964410814107d20dc4218851300ea07d401d80330d16035440f8114876b2b0c09183b48c330da449a45238c3213621e6c36912690a1e625828685c30b841e6435386a624a20e5c6c309fd07165ae8b5f125a072c0e2410d811a148c0864677926e176c225467380be019c2fa46278bb6112a2f8c93103b609121efc1d7048906660cc892a806f24ac12c8036877b0ef41ef45a985da19d228ac3b31269142e4988251039e16a2073c929010209640734439955e24a4561812304d510be05b80b3032509a62828426806310e4134842f1252015c1b68031126e16241b0810f011a24dc2c885930b9e1b1c1f087b90a0a0b8c28a442f925209a4018836d126e10e42c4836100ae043c04687710d8e1ee421789370ee20f843a287370a06142c23985158cee1112241c6e30b4509a61b689370ee217c41b68439006209a21d7c54d02d509a649b8771088a14542a6847284bf0ebc1f8825f04d110e61b68937006202dc2b68439125e120c02b836104ee04343b886c7011a022c22584470f6a1ee421885e50bce1e440c3816b0e6e17da2f9c1410be515de09f81f2890700c41b684e509d224dc23982e30ee2)) (q (ReplayFast.packedGroup 6 0x1372379cd510d2e1adc1be80448c9f193c1e48504835f01640a681ae8a7322a41e3875284df174449b41bf837e14e2060c26f0182092a21bc43704da057a309c0bb0861178e49b82a10dbe1c822d9cc9d0d3d0f2e25185e282af1b1c35888cf0c2606941e581570dee0612078c0f10875168613f85a08773314c379438d8d6a0ee2078c5b30719038e07880e308c51bce379872e835b24d41b881ac8acb159422d473d89ba0d9a39dc36d12691b861b68934832324dc41881908bb326bc28841178112046c08b44958dc212520b4c92b02be05a401b45a18d3e16842ec44bb876212ea39bc3b1062118c65c1872a827304e4318473382fa24b2393c56d0b551bae33585c0827b24ac1d9813c8db31bbc5c186f08d57314c36c41a384b205041d981650345161e39389328847207c2c3424198aa108a09cc2410271155e01880551255110e49880a50aad09264988249131e110a24ac6ab092905fe0bf892c8beb0ad437545c7926e1e142e34583925a10840df80f50b0617d2234c0ad0b09086610c84688e630f5436d472f8d3e17642478c66809b0d84026422d890208b423f41278d6e049c1c845a3926a0fe42d1423b847613845a583828e2720c438989368e5b1a3c0e286ae8e570ee418882210e530ec438f472786960f9a391c6b90b3a06c2390c2d7040d0586357859d0849050e0b081428cbb0f9432e4231895208c21f8c92b11320fc20efc6d103bd06960d287d70fa6061232bc81f0cad0fc622683f0897b1e0c25e471f972e1aba141c87d0b620a0a27fc59b09fd1c765d08342836306c42708b4b0db91c6659a86dc890b0f5c35a84851669181624f86048cc7104436884a10dde1c62055c7170155176664185d88bc7320c33142579906095a1eec5e307b91bce2f18c6c860b0c141ee46d9860a31b2119cbb9046508865dc8220841f083c5c7400b841e002a054c0a9171d1b460548b90882302a4005425d84ba1042212c25d08490f5e12e8b8c847708ec1eb449b8476126a0d8c1b107ad079e05281e6899b005426643eb90420faa1e8c3d112650a0637182808d2b0da449a44c1898224d2339c6731261185634a8936842b08544974191832224da0cfc8d7033d124e24989288bbf238c30a45158f021452232c453126d0a262ef8464817702ec14443f781320fda16ac8a905a904362b6810c8b0320c403143f1925619ac1f8455d97862d2c107892f172e1b4411d81fd0b0215720f1cb4b041e081436c8bc303fa1aec0f186f28e370dc437d46058942181238cc6bb03f9181630281fc8abb157435d42b7807205dc15b867a8e2f06c424d46fb92660a2c0c746f397222e3411745ed925e2e641d885ec8ddf24bc5cb842d0bd91b7e2e2809b0b22157c23246d980162e44250455d97222e942ae46d1972e24bc00584a5094210b45c18b8e8d971b1c3df43d587d20f54179430d80620c32144c2ef0511116e22d892a8d8b22a41e182088d870afc344426d86c209b235fc36d12691ac61698943114a1d4a304c821022909ee1a782b5066d04a6082812882230444410860884db015c045423f84da09ec11f4241891a09020dcc57b0ac606e2350c3c310d1192619183068b1b24dc3b882f287ef02e416b83f686bf0afc1f9835e8273327424681388b1724c4052858c899b24a428984cc887b15c421e4105820a1d22253c92f0b8a1a0425344858af224b223ac789126d11ae25186a1091e1212185c68f04031c442b186a8831f24cc1aa818e805f00bc0af41f9926e1e1c32441cb8da211aa039c36d0b1624dc4188475126e162c0c48013057e0da437382b5053e0a94039845d01c6072c16b820100260b1c14584f1125d072e163828b056a1b9c0e5816b0d6224dc41881f900c6211418546b189e224ba23ac93311ae0bcc3b889368617212c38a4201926e07e442488510e2901ce14f8475056a0a7c4f0818504020fbc358800500260b1c1458937115224b402c86e70d7e24ac0b285af029a06cc271807307160e1c18546bf8a8a0d4c494807705f1189644c852e8b1724b44d28013126218940bc858b04850fae25987b680f324cc03c83ea85ef0bbc17b863f126506ae497815b03560b4a278c2c509e21372260c1650981188615089368c3f24ac04c8095113211342ac43fd84a60ff411b421f8c3e087c49745f9926e1dc42fc412f88be04bc0a840f3823a00f4079423584e608d2267c93107f2133a10ec11b0439181637886ba88071f2420142d580b20b541674035925e121c34180348b971b1431044d98b9614a21c6c38d198912f6363860489730d2c0d643dd897212f42478c6a870708ec1c1415b8eb21d5c0ad83dd09b11a765a986b88d2f0dfc6a84695906216aa346c3e50559119e03b8466848f075c2ed824687471b8c1d14673839e09442214607804205ca2f6cba5177516e662f820b0d9510362ed8450833f0fa434c830880d7117c206406980d201ac0cf4207840e24da082c1050ea504b64978681096604b22dac9eb0679070e0e185b5125516de49b85e50b55085610c8214871b1bf466341f5870e0e340fa452790761b0c29343d387d20f4c22845a5925e176c300450d925e187c28643f18ad215620f1c23b03c509a6134893082ab1d240aa8750829724b40be80510295098e1f882628b4724d40bc852a8a7f1afc3e687be8a2b) (ReplayFast.packedGroup 6 0x358c66d80631a5215b41b4836d0b520dec69e83db01ca2abc14f82ed054a11dc22e81bd087603fc2348264818724bc2e280cb0962150c34180cf01860ca43358d630bc611342c98131113603c429e863b0942101411b830306ca356c34986951a79099629e82648553314c11ec51b08c506ce2f184b105f503fe21d83290a7a08f2072c6c712660d2c49784ab053a1edc3ed808105f1021e49785c5126a021c072877111b60832072c93506da24da043c47d0a561b1c053892f126a24cc2bf80ff00c611f4295857f11f623fc4998cb10696327462f8b97125e10b45618717082217146b1893519b634a415a82c71896082c0d9847d0afe23ec47f8933010e03f40744087925e018c23e852b0afe1b7c49a82b50416312c16386e711f623fc4998cb1069632743638c5f172e10b456187170822048c0538d6319b634a459a81b10da21bbc25b84bf061e0dc41b4836d08620a2c69e807707b60be40728cc70f7e1edc26282d709560d640438aaf09a20bb420284770736094a0d9c92b166e04f42bc874b01fa06c469e83870da222a437781b316960dc41b68431096e1b741458077097e1ad41878477098a06f41ac853d0c761a4c26a840504a60c0c1b28d5b1aa21a5c1be830881ff0d9c298849d05de0bc414e84b105aa03fc1e188a90d8e24bc36f859b02520dcc17f40ff92561d1c21840fd926a0b1c1a583db05de10c2074c74b0a5615fc49a82c712660d2c053838711520dc4218828b00ee152c14480e901fe03f415443878dce1b1c49785c50ea604143ab84fb0cfa0e1c0ab8887087915fe024893488fb24bc2e2893508fa15fc3b888db041915fe49a836d126d021e194847b0eb61174043811b0c121d422b4c30304a5159e26a84a105ea34f223ec93502ea05f4053893307521612072c6c7125e17143ec87d10d6219f42a184fb07de0a9420380e508f9127e698849e8acb05e408183a48a1f317c10584be87370c0c0de839a87ff19ac1ff84e504d113fe625857e88c711a465c835908c608f6268863b080a1a4c11b8d5b04791386262853d06b218ec268869309a71014266cd5b04a608f61b2830281e324ac21d80f10ac9020e11e8cd1010509d66678274815702ac27044c98c06134a252c6031a95128630d84d2893f186c6a54499997e3352234ccbd0991118e65e8cd488231044252440f893e1292204c4110941002e00584a0880b363c20443fb9b1e1262181cd8f06050fc6480893687c7191c32743d78b9605aa019c5050065027604e84fe875b004c234437b8e4224da10fc5c5043d0de61b687268513004c2664143828624c2141c56705050976176825c8137026c14443278b4201f2176c23b07ad0a9e177870484ab0bbc1d641e1858610c20d9c92f064a14a43078582823b04740d5c04b02210456193811500b20402031c0631269069605586b883230c3c26340f1887616c4078406380c60fec1fa89370ba22364389845081c7207c16740a1903e1d42031c06306da24dc2e8863c80c70644499806302c606cc49b81e10f1206aa031c0630ba21a8a031c92b0ad219ac30f89330696029c0c885df125622642b4866b00c624cc1a580a70322028417682550b020f6c363850f0ea21d240718757114e06940be840e834b0de41bd840f084e1c1c281804307e20f8c2318405054e070c47088790349177e49b81e10c2a1d0c3c48335031a13c20d9c1630142103a0d5c1b3086106460d5836d0321160637386e3044506ae49785c503560db431e41ab814e24bc2c083fb0b8a24cc1a586c30d8e0da4031836d126e078441888ff11f61e2432883db0ea20b3c3ad875709f606ac33e83770ae2055a27dc54309f51606497860d0e0515fe629851b8b7232920d5c87910ca06aa071c75b01c61d4228ac4b10f6911de4978b97085a1c72238c07705f1066e29b819a88cf18b40decc4b18be082c0de4465955e0ed222cc12315860ed40b04453912a11da1f8c8fd0bbd0e1e34182d2850715c4141430187ea14aa15dc57b0ac6184203ecc5f04fe01f211cc2bb08e108b662a8c670bdd087e332857e83df03ec244417f975e087c5d640fb817a030c2ea4063845a183449b892900c624d40b2892b0ee224cc180834b010205fc335856902ea1e2405382230a96137444c8459008608e407780fb03de119a180c781126d08b630681e083670e2c1c3870480c724a43068935126e08b43b8893306961e2403181b30e8a088a116c60d03c324dc4188452836724dc2e8861480fb082c34f40738b0224da031c0631252029c30689370a2a15b42324063925e183449b88d907e224a4053892f0c1a24dc46c85d10e9a0d2c49a874b032220c403186c711fe23ec3c4865107b601cc454853910e604143ab81e1060219f428d407392520d2c3068935126e2364497883100c61e241ed80a7032219443638059045a01f40618073020901f62d7857103660614002807c87e324ac418806305fa1e1c3c283f10e851d3630689370ba218f4499474b86d224d233ccc5301ce312a308c6790389177e3fb85de8c1b0db449a422d925e17142558611045912f625884bc88fb199433e860d08f9095615f82548e8f0b1c27c430d926a0c34295474586e213c23a1c93710620b5c229473f857e0c4a0d9c059029a06ca397c46b19491c8e5a9872280e722a41b3837100e6)))) (q (q (q (ReplayFast.packedGroup 6 0x81c17481ac8143002440f86c70ba213a423086e5083202840aa85d90a221d5c174845109be05ea035c9351256269416282c703ca2f0c49a82c7126634a403582ef086101ae49a881f0dce01ac16382c5134a0ad43a58d3d1ac632c464e8c5f1266082c6258b4b166e17ac10286d100160b9425f830f103e1b1c1a58cdb06e20db4289868b01c2331c3db83eb098a12a40ef835906521aec06140e192660d2c218807705f224ac1d9816501c20c7419183850e15038649583b302ca24cc1a5843100ee1c1417c83d107120c8c3854071810e24d43518071107620f42a680ca80e301c4043881f0d8e24d449986a30ba20384178829d05d60bbc2d484af00da0ba41b3854d11520f0c36280e3025e21ca070c071010e24d449986a3036e03843c3878504d20ba429880ad016210c2070c93500e20db4499820705d214c405680b1086101c604389350d460b142a680e10a260634038883b019501c649a8049010e0384198807081c324d4024808701c20b1c4d2893306960ce4177843081c3153435180e1107620f406540e1865601c649986a30dce207c035854d0cd61b1c2e8834b01c21e1c3c282d70a0a0634157856f0102137417c83ef0f6e023425480710566147c28e824c81c31b9c40f806b01c2149c2c340e1903e1b1c3da84af07261534499834b019614140c682af0ade13741f784708197207c2ba82fa810f012449a80a7010e09b406585570861032e043893506c224cc32f82bf014e19a435185d106260ba42b68674810f021c49b85d1019615b42de40cb926a24cc065892b02c60384177843081c3032c49a892b02c6078402440cb926624d4070816301960bbc21840cb8ada029c06589330a620ba404389370ba224d4070834b0676018c1d981650e961b1c0248277079e039449a816302ca012413b80a7115210840da8431009d0396080833d10d201640d78117086a062c0df40e192660d2c0658087126e174405380e501c2312c1058ac30e2e2cd40d886d1081224d44998cb1193a032c04386c718be012413b8123014e358c66d80631a5220841b180e905e20cb417582ef053a04743df806d011a0d9c45483c107860b5408a8d3d022e2abc35b82ed045e12dc25f830f0b86097c5e181210d760c840de8cc509c103a633589351266032c0438937009209dc05380e90f0e1e1428281e10b0e061c0be8051008e0a5416b811702e6157c1cf845a81d3029c06589330a620ba404389370ba215b422540e5866e0cec174856d0ce9038649a8933014603840f0804881c324d417784308197021c49b85d1019615b42de40cb809224cc49a82c70c25030e0de84d10a7a101431d86930999021e1b689348093358c49a8cdb00c634a449785c500920fe417483f5178617e44998c9d010e129c34084b3049e04b430085d516961574240814d0936030c4958b37040a15e43a5816507061b4435a8d3d027a1bbc31483250d7619e4065856d078e171c22886590bd2059a065cc5f0d8e12fc187807d098e16e41ac8ca5096a18ec34984d5080a08dc18183651ab6354c19488650195021e49a804907ea24bc17485f91266021c32f85c50ada19d2065c45f01c5030e49b85ad07760ffc272883b07c5021e49a804907ea24bc17485f919622b0c2e28d6319b6018c065893500920fd449785c505d217e4499834b00c634a466d8d6307f2030c625808707b615b433a40cb92562cdc2bc874b02c634f4065893500920fd449782e90bf224cc2e280aa81970fe45e1871703621b4437786bb193a06f46258c5f0cc624cc10584bf061e0fd449b82e91a522d2c2b684310dba0f3c2d486b50e0a18a434b82a8815724dc2b683710862114403b81ea810f24bc2fc8c9d18be157410584bf061e2d2c33586c719622b0c38b8123126e2f0c2e280870b261b942fd8449043e036c557868302aa1d4416783b50eae02ac0bd86d1090a1144377862910be219c35d8c5300fa354c69e823c818724d402483f905d224bc1fa85f912660a5c0618935014601241fa82e90bf224cc05389a510420dc413e40c38cd61b1c49b85c5010e11342c985fb0892087c06d868301c205543a8875d0eae1d6c38086ff062e05ec22b813102ad021e49b86df0365012649785c5126a021c3408049061a0afc295893302fa05d427e80b70b09012649780870966171449a86c7103e1774061892f0b8a021c49a86c7049e1a0437384fb0142118402440c38e7615b41b885bd0a2624cc14e85308093207c25982fb0091021e49a808701860db42fc40c3810e029c49785c5126a24cc0658935010e24bc2e282c701e224cc07e8935018605942bf8087125e171407285430d0603a41b6893481d303a446a856d08a1039649a80c302ca0b1c373893306961b1c043892f0b8a039414f85390ada10c414486710b521c142a5829501ed03c6499892b04c60ecc0b2834b0ada10c433885a900ee1c142a582f907120a540ce84e3063e1a6a065c6690a6215b433a40c3926a24cc1a586c3056a082c6258c5f196232740438b97125e10b456187170822336c0318d29166a06c436886ef096e12fc18780cb0af62d2c36e86b508ee06f4234835901860db449a40cb993a24d4499834b0d86317c15a820b18962e5c497842d15861c5c2088b3503621b4437784b7097e0c3c2bf86df0dce32c404381230b8a) (ReplayFast.packedGroup 6 0x5de0bc892c8183030449a410982ee24b2060c0c1125615e449640c1925202bc17485630af624b4060892f02120774080892c83bb132c059827b10420adc0ee89370f120764145853312650426496892904a202cc1398340818324a412880af05d20302080c929015e0424080893681930ba432a80c9048502be057892c811f1984047819e815f02bc49a42cd919624da045c08b06560b0a057c2cd125215b433b89370b8624bc49980b307f202bc13682c7058a08d2168c781126d0b3649482cd0cee1dc449b42cd8166170c497867707f215b405741af8cee1dc449b411b857602fc08d86bd022104ee1db813a8183073c06040af8896189c1ef4015801a005405740c182f20302074c38d01d1040e206893680c324dc3c685e70895017e105869e803f24b401b801f126900de01b8928803f24a435f8081059a24042ed82d1003e0fa43c08444803f24041e380570bb6008c00f84f70b12017c0308103035d0b462ed82cd120213b427787eb05bd0b3649a82cd0bb624a415f86870ada16a2166c93501ee029c494428f8db21aea12bc933051e161a080c2e91202162a074cb8306860404074420398be080a023c2c702fa011a10ec411081210b45c180a881d7029c10e402b9256096401e802b01d5080e62584bf04ad00de1328037126107960f0820303c90ae61328931006e24b2159c327091e1a7a129c265126200dc496423784a60ba411b42af8d5a0aa610f82dd0a7509b63c0826c853b208440a827a84af15f41058381037a14f412b4289901e14fa136c7890a6102461a1846701210996132892c84d70db449a42558302060c1fc80b30b0a095426e40878a6e021a134c6dd0441024649a83590121099649a83f902f200dc15c426380de0a8212ec3ef07d5055e49b878100de055a048c69309420242017c02f084d095e31d853b04c5078e0e48cb90a7a0d64319834d093e095a048c1e103c6024212bc25d04ae0bd469e4263997218cc142825c84af132412b425d8d9a13540ef8253060608be0f081e5045e15aa12bc1df03c215a2100c3110402088211ec2cd03c108ce31d869303c108be2058d288017083c0054221871a07be39b871f0441031e65880c6837714f40a3842b03dd031e0dd81471972031a116cb99125e0ec420841378a8e04da0ffcc5f0d5a07fa10fc2410e5d070621581c081cb317c072420385ea34f42b541ff84160f2a0f7cc9d0a7507ae00683ac8093126c024892c83d324b438b872283cb35742a941e39ab60fea0f0cd5b0aa5077e6b18404839b1bd423441c9861e11a20e3c6f50989070612b84c6837f11ac65341bb8946329a0d7c26104a211ba097c12f126d05860dd81ae82ab055449b40b982c224b204ec0b9013906ee0228484836f099c28741b58c0a143a041ccb1010506ce24a83ae808b01144964071996201c20d7c6310af20452062c38b0189065e49b8197089506b61398340834b24dc41888d70ee20bca071c2e91ac6038a0cec3710e79065e4f58444831718cc37c848d0375051e359849880e30d3403881e88157207c49784b30d8e1edc34085db0b4a0e540a3867f015504062e6810082f72e0c59a8b97084a24bc495830b04d5001e1c88007098505d641086ca82e31e4423c4157897a0b62078c933052e03c20aac5e70f0e112a0a6c4330861051e0a3892e827b0fb42fb413188be11b2097c2e308e504b63b88797093a1b2a08ec1c905c104565c18b3504762e2c495825d02e20c442e68b830e560c44080c555057503fe2b9812481fb0ba426082bf126903de174890106c21cfa015c02b032d03c61a3807881d30d0c394823281cb08b465240e39a66129420584c909a5038669984a48187210c0ff407180e2136203cc93305de01e2050c0a1126d02ae259881f0ae60bec372854081431dc4222409186060ff203bcb5d16be07340e281c700ed021e10181848093012411d4077862a0c6c4a0407183de122a033cc9d126618cc0338cc5198e18bc245831d0e5a0a1a035c5fd0f690136053804c806f00dc49a837906da09ba031c6c7084501262ce869c808b06c42ce81a4806f24d401b80450ba21dc446d820c808b24d41b68936806f24d4499834b0d46174401b82bf00d600dc49a89330d461744043866b00920bac177806d0a56018c0224049810e24d43518063009101ae495856d0dc205941d984c100aa098c1f982e906e20dbc218867507a616ec03b870506b60be414a8389033a07042714063907a20ec2a680ca809300dc49a8933010e1a8c2e8866b008a24d41a5852b0a4a05f40568430808b168c49a82e907ea0f24022878704d1011649a844b0aca0c0201bc56d010e018c499893500e224ac40f86c700921a8c2e8806b006e24d40b282ef0b520ba41b3843105aa13e201bccb100c60124043807100d624cc49a892b040a082c3a58d3d166e17ac1d98165103e1b1c62f86a30ba20d2c64e8d6319b634a40db8bc30186028416b818d06da0dbc0d6851305d20f3c22881e3097e0c3c022893500e224ac0b2803701c1011666387b7098a12a4259835903be1aec071893512560ecc499834b06de06b4174836d02ca04f435185d1052e010405582d10b4e0114023809081c706f429e863b0d261354202823706060d946ad847b00321bca061c0630092021c038806b126624d41a5836d06de)) (q (ReplayFast.packedGroup 6 0x7cc0eb810d007624bc5cb80ab02ee1b3c0d78ac30c8217d410781710a1a1bc429086050a660a7c35d820308aa1c3c1888895083905de0bb8936855f35446a986b707420072154c6350ada0f520f2cd29093e159c0f2813a853b10ac36b42559962071a0d5c14104b2196c2f9401d803a09dc053828d0355064621581908347068c494418b9972062a0e6c3cb0375071e0e381cd085616ca0ffcc5f03fe1ab40dd421d89a208720e4cc9d1962072201fc03f0ba508f64978b990975004e2908012846f00dc49641e7966a24ac11d838303cd08ce49982eb04ad08b6302820b097d004e18886d51786004c357421d847a04ea0efc35909a2077a0f3c5210401017e1e5805f0afa32740188c5e83bf08cc09d416184a209540f3413b846e19dc0ef413184c203b2045c0ad011500ae0158928811f0a740478936825f0584496406187e20182057c2c7015d041e0d385b68203090c1e440998552039204bc2af01c9025610e822c8067094c4968097012a026449a8187125218d42a686e5125609640a083b309ce15b4218804307aa1b6c20b803302190336363863500de098c097813b0dda0402043c81f0d8e033422f8455020e0b3c09888a5010d03a65c180e8820f041c4078406816b02d41ab42ed814e24a211bc2ed046d0bc641087e7066d083e5a5892d006e2e0c107426584ca24a2129c25312510bb633b8302806b00d449b42e3801624da170c771126d007e00f893681ff03fc49b40f381e624da136c26d126d098e1318936836706cc49b40ab815624da07bc0f7126d032e0658936806700cc49b42df87ee24da16ec6c5126d0b661d18936833f067c49b42d78b6a24da164c527126d043608689368583166449b4009801224da15cc3bd126d01be03789368137026c49b42b78ee224da158c771126d0aae160893685430f8449b429d8d3224da148c661126d0a06158893684fb16b449b427b8b5e24da138c2fb126d09ae16b89368413082449b4269859224da123c785126d09161558936848720ec49b4227917624da103c787126d0776469893683ab179c49b41cb906224da0e1c8d1126d06e647d8936835f23fc49b41a993b224da0d3c83d126d066e2f2893682f32d2c13441758bd602a42f686f100c6072a08dc0a7053903e63cb817504f9024607c86ca806b24d4005c7710016046c49485db125e170c496400b92520ba449a892d02f2002c4548367058a0b1c11a400b969624b40cd8901126a170c31c86530c8a10bc1288037170605e447d88ff05d209cc1a081db03b2186426e836707820f14005893504a218e43298645085e09cc1a081db056e10c2005cc4b1a7a19dc0d28d290d8e1dc4215892f172e083c0058cb101562b0c0f486f10a4212dc1ce8035126a097c66d8821101e127419b8c9b068a0e040038227012100d628a8034833724d4018892c832732c421586a6807b24ac01e819882ef1b2c3e187c7126224bc1608505026a00d601a859b0dca0dd209ac931114a229c33389430cfa064a01ac6cb0d8e24bc2ed875302521d642b88135006905c65a581e882df1b1c1c9416d801e004416384b8822f14b4297410b83ae075430a40b5816a042c49781170bb60db449b4117926202dc05a81d707f20914496410b816a075c08584eb029e24b2085c36d016a09c415c80b70fd21fac0eb893709de0b8c08b810b0fde03ca08bc92d06e209dc000893306961a3405d8431005e109c01281170d82149c0b980d98b9203643df413b926e0a84223412585c624da08dc26b06e6112a05ac7eb0fde0db449b844b125a02d449884ed09de0a82084c28b04ad02d612883f902f202d2080c1710f7d011602284cf125903fe480828100de03ce1f0812e819300ec36d40c182821972057c16f01621652023c0b1008d017605380f2808b01141b68936808b011449785db06f10116022873312520b1c1b783710a26140c2ca4045925205b42b6836d086224dc0e989010f02081c39840159586048c0224013925a004c49480af05d22d7433b80b3126e240449a85e10be205e40ec84dd0486069c1b34013925202bc1748013019219dc49b8929016604045ae8b5f0af224ac2b181c304a202bc17480f50c8a13d42f085f10ce604242a8805d125e021419988210029004e00981d70c9a1782009c01302ee24d2009c929016602bc1748b5d01821784009824303b2069c39e8934818319dc49b80af05d20324080856d0af224ac5ae859f018223ec47f80ff034e046c2c640ff925202bc1748251016615e44958563020219dc49b80c90a9a2d745af81c3049603fc2e7851882372d745af85bf119a250c20d82d306ce204c0cd86e7037103fe49a81d903b6137405782e9125209440598507125e15b42bc892b0ac60d9c30c88a901fd032633b8937125202cc12880af05d209cc0648177126903262838443125e191412382730cee24dc49480b3020215b42bc892b0ac6094405782e916ba141c12580c9126a24bc0ec81db035e13741b38619086222a40d48187024a15cc08d83e1067d04062bc892b0ac62d7c5ae81c31252094405782e90e1a24cc49a81790cee02cc2e18937125e04040ee827308860d0432281d903b6137424e826d0b0a1524028813b017d077649480b3015e0ba432683de8203040449a401589660a4431b4013925202bc17480130029) (ReplayFast.packedGroup 6 0x28c038401d925224c405380f7035e06e4140892f0596121c363834b02b6166c358801d044e0da41bb401d9252057436580910dfa054c2a282990b910016494832900ae24c400980a7050224bc165848717862b0c38b80f704a62e0c05482e9169607a436c86bb036a24b40408c5f037232c41a5812319b62e5c2ea843b030a0014041859301ba035c06d824d04c200a455781e7013e08ac22c812f038e1a3c0ff863b050a007404c811b0c4a037c143818b03c9026636382890d9604a40ac8134811304cc40787410e4a114c200401d9252317c3568cdb05fe0b3c2fa8c9d050e0072041c6c704d605ac17580830e6a165a041c13702a211e439c858e80af24c449782cb049e0224494893100ae020c49a8013057e0d2c1748688811309f40808658810702ac498407192520ba400982b503d610c2037c573054205aa02bc933092e24ba009c013125901166588255039a077a01dc92907ca0204249802900de05ca00ec0990272122c264827901c204ea009c93500260114495881909d60b4400e8157125e00dc13782b905b21534499835309b60f9408386cb00e2032c08082c903ae01fc10c8172802724a4009803b1266055c497803707ca135c495808100ae24a40838935078e055c497803704de051409f82ad0dd6075c0e781010c16059a02bc01300ae00ec00e817300e324a4499829505a220541a586c701b1015e494805702ae24bc13b8089021d00ee0098935006201144954013925209bc49a80b5125200ec1058cb118be055c5cc8037170624bc1d8840f18962b0c38b80a90bda12dc25f8aaf002a14841a18623038e205413b812305a2007449a8933193a02041f2834b03562cd43428425002615f4073853b1972170c5e1868f00e21224142848b0d960f4410d80830d8e205437182d1003a055c497811903ae042c18581e510ce09d408284d8810734f40bb82750c5e07145a5808280df086c2bb401d9252006c0ab892f126a0dc437182d101fe041c363806f12660d2c04080470516007406583ed05bd055e13782cb060a090c0ab403b807624bc16583791269066e38d89288233084c04687b4807724a401d893306aa020413b81c10336075416581d704de1a44168806f04c60c3c1eb8523014e0fa414c821506120c1c209807f063a0a340b9804b065e046201dc1c103aa098c33b803a83830de449a410f86c2043a063cc9d012e1ab40a38139018e087a079c3cb038101fe499807f0c91018633b8060806719dc0198657095e03ca003c677000d0aa633b82a8863f19dc019400b8cee002c49b42b18cee0ac207fc67701fd00d633b8034854319dc15041e38cee078a0d3c677034d04d633b8135126d0b8633b82e0803f19dc00f41038cee040a047c677011d080e33b820284db19dc13642638cee098a0abc67702ad06ce33b81b2832f19dc0cb40e38cee038a055c6770155069633b81a481ef19dc07b41558cee0552096c677025a24da050c6770141032e33b80ca80e719dc039431b8cee16f218bc6770b190b7e33b82de85bb19dc16e41f98cee07e216cc67705b1041e33b8106833f19dc0cf42c98cee0b22086c67702190b0633b82c0801319dc00442b98cee0ae2037c67700dd0c5633b8626820319dc08042f38cee0bca187c677088d026e33b809a856f19dc15b430b8cee16aa155c67705550a4633b8290860b19dc2d543038cee19d2180c6770c790a0633b828085ff19dc23a427d8cee09f213dc67704f50bee33b84f285eb19dc20a42718cee09c2135c67704d5082633b8208824b19dc09242698cee09a2123c677048d091633b8244848719dc12142278cee089a175c6770c410b4633b82d085c719dc45b8936840f19dc10341dd8cee0772165c6770595075633b81d4859f19dc31a42cd8cee0b320e5c6770395070e33b81c2853f19dc31f41b98cee06e20d7c677035d06a633b81a884df19dc1f8419b8cee066a117c67704dd08b624481be844b0c143558254837732c40dd41c18382072210fc28502ed004e5c1892f17320ec400941e788ca24a20ddc20b037506fe0df818a82ef1b3426a822f0275039e62f8c4b041615f40e6409f8c4609fc62580e7013d038607081e081df068c59a40df9896090410f81bf193a00c414340cd82f6312c1058488813f027c01b892c813f2e0c0f34075808603ba030c9290b7a0f540d5403b902a0fc403080cc800f24a403a89350ada0dc41b789ad086205a40368187006203fc15084dd0a26049420a86cf07560f1433d80df05e20cdc1ae893505c62f0c1558253170618d4173808d0d961f0c3e58c5f0d8e151c65881a51252097c07f8cdb041634a4215856d06d20bcc1ea8d3d0f2e326c00386350ada0f5436385470c861b2459a803b1259001e00386350ada0f5449a82e317861b1c2a3864304a62e0c11e822100c62b0c4968b4b00761c62003c92d00762cd42f580a9045a0e041ac86f10d760c9c29e863b000e1a4c0518567086204ec03a809f03c1001e1298b8318be32c40d28d290c6a10ac62581bd0a7a18ec0f286930326159c29d813b0afa078411e8007035e189a04fcd51072e0e4423d8399044a027a01dc6350d9615b4179879719361e443c7893506d234f41718bc30556094c5c187c30d8e151c658892901fe336c150820b085609640a081630862062403a86db0356))) (q (q (ReplayFast.packedGroup 6 0x24c449782cb003a24cc1a58501076605041f2801f125200044958259069224b200fc01f1252029c015401f803e029c494401f8ada10c42d4804e803b24bc49882cb0ada0bd2001cb8300022cdc11d892b178624b42bc82208003015c5618b97125a00dc5c180010a422d2c0f44001925a00dc5c1800100ae2f0c18885cd0aaa0aec0f78b4b03cd0006129892d000224cc49789310596015c49a8003002e1d2c0188ac30e2e2e0c054856d0d9e2e5c02b8ac30e2e02545e18c4b05ca082c69e8001193624cc498801319b632c42158171051e080a00bc92902ca0ecc0a08259069e0ad415b8041077e0bec07584e305261b4c049838f07d20832001cb4b00ae2b0c59a81b10dba005c69e8931000224cc4978b83126a00c45e1805715861c5c05481b519361b6435d807d0322317c0098cdb0596000c69483591a5224c40008933125e326c0098cdb17862e5c160829d0c76079434981930ace025c09d81e1065211ec2b185cd0851005e1b4893480070adc17d4001926a24a4498834b014e24bc16580010102000c0fc819705fe091c28280171132007400f8103059a070c0cf829900b624a4000892f12620b2c001819705fe004c1a5801f0206067c14c80810522029c00b868b1042091c0fc8195004d016e14680750262112433e868305a6174c38a85590ac2166a013c89905fa1b1c0b5859b089a14b408b83ef0ded007e0e58002803b24a4165819705fe023c0e58102802f24a4498834b125e000404082cb0006065c16782ff0e11000e494892f000224c400980a70596000c15a892d01460dc437d82b701f20282001cb4b125a082c5cb805715861c5c04a8bc318960b9449782371a522e0c05480030db21aec29089310026336c55781e704021aac112805f06b234a449880131962336c00b817f0b9a1554256866d064a14f431d84a102760784349874b1a79005e4948b4b00ae24bc11b8b83172e24b422c8c4b1262004c12f80a719620d2c0918ac319b62f0c347824101be06ec65c863b03ca06fc3198287198a18bc00f835f00ee14a4077821080072b0c5a581e88003015c4988ac300020074496400182e224c40008591125e000c2ad809a800724a402b8931014e03dc1298b8317862b0c38b80a9036a1b6435d8605172e14840018d2905d200040c6805d069624bc3638573034e016c00b82b1062e1e5c3654017993a005c1b48d3c802f06f4498801319b6082c6588c5f1896188c0e383591786005c18885cd095a11ec192821c802f317c6258623041632c42be8203008a18bc33640039262000417e892e800324a402b8ac30e2e24c400980a701ee094c5c180a90102317c1748cb10696336c5e18b97125e24b45a581e90db2148430281b50d760074625820b0c46071c1b48d3d000624a449880a701ee0ba449780010eb6009c37382a506e20172001c003002e039c26c863b03460a144948c5f1896094c5cb8b8300ae2b0c0f48521125e2f0c59a86dd040215f410589311962048c0098cdb00de24a46258b971706015c56181e90a4224bc5e18b350dba08042be820b126206bc0dc8cb10246004c66d81a500ca327429d8cb90c66038c13c848b019a2aba037c1e5045a05ec557402792521b1c174834b05e20a9413685150b3500064948bc300ae2b0c38b89310026029c07b8253170602a45a581e90db21aec0da8b970a4224b4363808118be0d2c66d892f003a312c31180010416000c2be802700b61d2c194827b1a7a34a4022406583961b1c6628cc708761f443ec887d0ae20a0c1a8887480bb24a41a583db089e127202cc0591251016e494892f095611fc09580598f721edc17f83da804f24a44978057158624c41a580a701ee094c5c1808105d22d2c5cb81e90a420004001892d003a2f0c38b80a90db21aec0da86050ae210ec00b83691a79005e1058cb10026336c165801704060ca41608c9c800724a40f48bc30622080435486dd166a096402e4001925224c402b892d04a62e0c5618b4b03d22f0c22e856304d6000c000802704421b7459a81630861009e49480571262004c05380f708ba03ec05e8c5f17862b0c38b8253170602a45a581e90db21aec496801d1896188c0da8cdb125e15f4013862f08f61a5469e80451a5201cc426885b00b21ce429640598cee0b5a013c92901f624c402b801d014e03dc5e18ac30e2e094c5c180a903d21b6435d81b50c0a0ba449780270d2a34f2013ccb10026336c16580170406354c64e886300de009c1794001925224c402b8013014e0ba422e8003017a0014497800101ea190433e892900b224bc05386c708ba09ac088811f04be0f94174892d010206bc0dc834b059601b402d84b10882145423f86e90f32208408d880f0e6a05641e8894306d6068444a83c509060a6a02dc92d05ba0d9c0f8805b09b9009e25887970dd1007649480a300e1005e62f827f1962312c101857d193a01141808d28800b24a40088017058a1612001c92904d602041748013069606240f582ef02d60bac373813c800301644988057125a1b1c1348281011a0014001845d04d605ac17582dd00020bcc2cd82c9013a17dc00e892907d224b4040834b014e1e5c153830700fe0f64036831d063205cc013823f00c900763df8741079a0822002c929125e24c41658487125a06bc0dc80050a2e187430b8089003a) (ReplayFast.packedGroup 6 0x73c496814f126900a61d88000802b094c5c1401198be002e4968001125224d400a892b0b8624c40188029078e0afc00581d70ada0c0c174802a801700044948037126a005449585c3126200c4016893300520bbc03683710a2608e417f83e501020d2c005868d0022086c0b981f7071201fc0b74029801a24a40008015125624d415f83c70b8624c40058037006224cc04083e5005a161c1b885130a620ba41a5835f0b760d6c4d68035052a097c1c4837f03f600a410d4035925200042e1893103ae04042b6838902aa1bac28283a4805b08cc494402b801a24a41b8893303d600ac1b34015926a24a4016893301fa0154000803702860b3c00a402d806e004a014c11d042d008e35b8044802b24a42b6810d0e6210c2005c00b045e24d42b6831b004624ca005c0011252003449a836900162f0c69e856d057e2b0c38b8aaf002a1b441b080a7024601345c183b104be1bc430286bb00520ba41f983a7006a2cd408a868507ba00ec02986a5005a0b6c625811f01aa049c06880d30d561a2c17f8315173202e43478241001e04340fa862b1a52011201dc001126a0dc41b78437125900d60008929126a0dc41b7856d02920af40e882c30db60bfc1ea402980020034494893506e20dbc2b681ed05fe00a40a482bd03a20f5436d4029801a24a41b080a7126a0afc1898933125600c44964027800224a41f2808106960fbc1e88606803b0acc00dc00f03220a740ef401192520f94040834b07a21b1c1c9400586460082001c929000200444988935000624cc00d82cb003a142405b80050486069c32c834b04a602ec01383e501021b1c4968371086209dc213818700a205ac13584b102221ba406983d1007500760008003126624d400e82c7017610c200ec929001a000c49980050696090c17481a7126a00740f58431030e14d413840279252021412b401b800624cc4958253002724a40608000800b004449880031266001417982ff02060ba449a83710035001649480010022000c013892b07d224cc1a589310596004c494800105c60ba40018933126a029c05d80051259004e18182370a12055405b80130cee0f8a009c08107ce112417c829504c217040768029027e19ba002c00d00021b1c002837100da137402e836705ce17fc009402b82fa04240364027800224a41f4893304a6135a011c00d12520afc053868701ee16a200fc2ff00c5006e494800d00020d2c2788222800724b416784970005004e45486a08007004c008893100062f0c000800f125200dc5c18ac30e2e02a4053812318be24d416582fb1a522abc00a86f1036a1aec2b68369041a0f5469e801b000224a4007803717062b0c38b80a9002a1bc435d860502460dc415a84dd0116074c05d804b04160ab436d8c9b196214a408a8202803732c4096842b000e018464d892b166a04545a5827f0566078c27f80e50236190c21c4013802224c449a82cb0ada1b3a001c931061a0ba40014011800224a449a85c31259002e494800d00020fe428585d7087e24ac0c1800b02c224ca007ccdb001b24d44948001002624c42e1892c800324a40008935001a24b42ee8234801b007c49780630d8e24b44948001126a0fe4163818306ce099412f8027027e0044007800d0046006c052801f04a209cc2138051078a0f04088812101a208a2013c9351252009c000892d0bba08d2013c027125a24a40288001015e133c01a892a804f24a4013828d12660a8c0004027804e007c0868929000202940158273125900ae4948001126a0fe4499834b04a20924125801303060604002815f052a01e2013c929126a00040528251004e06b4496402792520ba40008933126a029400f81d903b60d2c26e849d052a1b1c06c401f803e0b84499401f926a24a400083f901660bfc168816d000a24b449482350001007617482f105d900065a58000800724c4165856d05e9000649480a7125200044958003126a0ecc01e892c80070074000892b000603f44964003925224c4009801f069624cc5e18001166e17ac11d86d10db21aec5cb809504ce0e0c129800307ba326c1a78c4b0772064449a8b8319b6317c105857d0a76051c31d8285005624a4000801f069624cc49a892b07660074174803f125224d4498800112560d2c499834f06a60ecc3738027033224b201fc92d02ca03141d5402b9a5207941b4864b1a7a0a1c34985670276078412d86b70b9a1a3a013c929053e010c0618316803f24a400f80270056007c498892f05960ac417d402b8716161a013c01f126224bc17f802705ee01ca013c929000224d4042837102d1007e00f89290002094c49a808505fe24ac0138931126a24bc16583e90419009e01383711269009e0648168803f34a4498801d05d22f0c0008b370bd608ec36886d90d762e5c04a82670706094c00183dd126a004c66d8525066a317c15a827f1896082c2be80f307960d6400f802707ca326c29d81470c76064c0f24027925224c4009800104a624d400e82e9066a007c15a8525125605045e18b370bd608ec36886d90d762e5c04a82670706000c1ee8259004e01ec01f40279a5224c40098cdb18be09fc1058c4b0afa03cc1ac83cb06d21adc69e84d102760784349829d0c75007e49482c7125605041d98259126602041f281f308620ea4034804e803b24a449a80011256)) (q (ReplayFast.packedGroup 5 0x2c00184971732103c5e1800d0d7606dc0048d29006606a400d8205037a153c00b8b350d91003e00a8bc30046003c0098717125a00544948001000600ac40f80a713be208416580a9000a326c5e182cf1a5215e413b8113055e1d2c69e801716961a7400f400f80060b3c0074023847a2d2c0f4401f802a000c00586f1036a00c2009c003000224a400a8bc312562cd401b892d03620b040098821103e029c13b8113057605e2009c003002a00dc1608b3503622f0c49582cf092202fc1108b4b0db900160028934801f1b1c00f4005800202ec0028187086100160158003000a0a84092892d00061b1c167820d1252000c00080bb014e1e5c3df86e9104202340a6400584a600ac009892b0a9a000c015881f059e1b2c15080cb0f2e069c1794003925a00544948001000624d42e18bc3000a08f45a58048800b004400a80290002094c494800b001e24cc00280bb00062e6420789350b862f0c00686bb036e327419381c904fe32c4009803d166a028c07384ff0c7632e41428001001600a400a800f158632c40018b99126a2d2c0a586dd1a7a019c0bb4005800224a449a85c31786000c00686bb0009003610785ec800b094c4998013002224a40058029002a003c0008b35169624d42e18bc300062e6420781fd07ba327419381c904fe207c6588933000a24a41298001126a0dc449983e5005a1b1c01d808106960ad40c780f1052e1bec17f806d060e1a9402387bf01b20b54191803502e6043410c400581ce13fc31d8cb9050a02ec01e814b1a7a05dc0338382800724a4000893500062f0c2e1892c8007000c002857912590016001892b000224a4496857b0ac61c34388803b12660d2c49a802d06e202ec13b802702be109c01283b70d8e0162001c2531266000c009800c80070054008800b193a000c0028221041e1bc40da86bb064e07240058011001e3274193892d004624a449a80a30335008e143820b018e00fc69e400d966a2d2c1c1400596960122001c00b002a094c00089290022003c499834b126a0034694802d002624ac59a85eb015202ec36486f1036a0884074827f007e34f4363800300b224b41b88431084e00bc01c8c4b0046000400289288047082c2be8022800700042fe84ab000500fe0008935126602ec0a58430801b00341298013126500361298b3512562d2c0068438803f00042a3806b00050036494800d00560bf4363803b126602041a589350d02007c001868b019e02f412e82910366081c039403d886224d201dc929016202b42188934806f00540008929166a06c411e8bc30b8624b201ac2e9033900c635d81bd003500ae49480011262) (q (ReplayFast.packedGroup 3 0x60028929000224b42e18934800b24d4496800506d234f2002c00f001a001c59a8015001600444948001000617ac05484090d8e001464d8bc3059e34a40ba86bb036e09fc00e80170056000c0058d511aa6222444682ab0032107c0098009010d005e23d8403055d004e000892900060b3c05382770042044c3e588210d95001e001802b059e001c2b683d4800f0004015800304a624a400381aa801f00041298929000600ac49582a9000e06aa006c74b002a000449480030056003c561881f000a326c5e182cf1a7a1b1c24b831f02de0914118823d0f8e1f0c3e584af00420bac23d82f303ba24b400a80290056) (ReplayFast.packedGroup 0 0x400181a50055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4004800080a000000040001000000000000028084000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4004800080a000000040001000000000000028084000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004800080a000000040001000000000000028084000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 86, 91, 99, 101, 156, 174, 205, 207, 215, 231, 234, 246] 0x4004800080a000000040001000000000000028084000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
