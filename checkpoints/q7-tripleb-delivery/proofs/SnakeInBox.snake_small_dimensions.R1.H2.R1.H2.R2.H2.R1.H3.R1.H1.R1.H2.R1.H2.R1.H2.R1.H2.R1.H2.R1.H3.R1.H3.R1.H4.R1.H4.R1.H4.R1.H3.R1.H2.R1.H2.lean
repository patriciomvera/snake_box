import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19431845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x128820)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12581a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbc5712e0)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf25dd256)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xeadce252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0x108a0f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c4e89b)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfb5ef25c)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe75c738c)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be33c4f88f)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12d82a)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd65a5348)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2844e81d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee5d53a8)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec578ab)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc758730c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x16629451883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c72869)) (.fork (leaf 0x11718d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcd593242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe65c5388)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc4087f)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11d80a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e1258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd4da2246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2844e88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3945a8a5)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14585a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11f88e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfc5f13e0)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b435863) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3946686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x138840))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ea35469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17e2dc4f897)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12689c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394628a5)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf8dea25a)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b23542c855)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x85)) (.fork (leaf 0x17a2744681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf05d9256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe3dc024e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2344580d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x120890)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121812)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c668cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x123896)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12a824)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f636c5d89b)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17a2d44e895)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124898)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x13a844))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12b826)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe618c29833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xda19416825)) (.fork (leaf 0x1662ac51883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xce595242)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17627c4d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba3344e88d)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e639471863)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbf57723a)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf55e3258)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd4254)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12781e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc6d8623e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfcdf23e2)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca29451825) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd1d9c336)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb255d2b8)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35462855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12e8ac)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac32863)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd95ab248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba56d236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe45c124e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xffdf825e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1288a0)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12589a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12c828)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x123816)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c4f89b)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc4581300)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x122814)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc32835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de33c5788f)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf75e725a)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a22c448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124818)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeedd63aa)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4c821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfe5f525e)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x7a0d416825)) (.fork (leaf 0x15629c51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439835) (leaf 0x13783e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17a2b44e88d)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdc5b124a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11d88a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf4de2258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c234467891)) (.fork (leaf 0xe21b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd55a3246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xed5d3254)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c578a7)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe0dba372)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc658523e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfcdf225c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd1d9c244)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c4f897)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10218428821) (leaf 0xf95eb25a)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7)) (.fork (leaf 0x1ba2744681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf0dda256)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da394668c5)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe3dc037e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121892)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a452889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce39471863)) (.fork (leaf 0x20220438861) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x79072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf3de0258)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c678af)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x139842))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c428831) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394568a5)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11f80e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4e891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219c32829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x129822)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3544e895)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf85e925a)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x12e25449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b8a6)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe35bf37c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x120810)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15a29416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xced96242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2bc4f88f)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdcdb224a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbfd782ee)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf5de4258)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd5da4346)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d5254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622bc568ab)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758723e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd259d338)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x10716f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x14227c4e89b)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfadee25c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac33863)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x13a2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd9dac248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf1ddc256)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6589b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe45c1380)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xffdf83ee)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404e4dc8504a02326e4281500f93760162806c883150e221a805c9810f4623ca804c84711522202803c9c10d12294c34350058b2a267439b50039382114c800c62f0d0d3ffe4e1844905720c927fec5f50bee274a7fdc78b120a238a7fcc053009e01442eb876513813fde3c589050f793fd67d48549107a14f27f9ccc5198e3fc63d282bb13853fbe6538fad19513fb60c089c09fd709d413d89c10c721bd27e4c08300f13f0e1828e7506193f161a883a305560e727e9cb13011e2c527e7cb971f562e627e5cbb50c762eda7e3cba5141e2e9a7eacbc31f662f127f2cb8317022d5c5038b589fd3039c5b64fe79fce2df45b68fdb1fce3f7c7e88b7d1fd22cb459e8b4f1fce3f447ee8b7d1fd22dfc5b28b6716ae2d645a58b3b1fca2caa7edcb41140a2d0a7f4cb6d164627e45924fe79fce3fa47e88b3f1fbe2cc47ed8b211fae2c447ea8fc71f963f3c7e98fc51f8639147218aa09f873f0c5574fc59f8a2af27e9cfd3158d3f3e7e78ad49f973f2c5724fc79f8e2bd27eacfd516053fa67e88fdf1fba3f5c7ec8b5316aa2d0c59e8b2d165e2c9458e8b0b15fa3fa47e68fc915ba2b7c56c8acd1e122b2a7f4caed0b9e2ba27f3cfd11fbe3f745b48b6b16ae2d647f18b4f167a2cbc7f2cb1b162627cc58a4fe396b22d5c5a08a0116853f867f08ac91f4e2b2a7f0cfc915993f465998fb116693f7e7ee8fdb163d3f767ee8fdf1fa23f347e48aef15e22ba456e8adf15b22b347838aca9fbf3f6457f4fdd9fae2c327edcfdb1fb23f545804fdb9fae2c3a7eccaf71f5e2be27ebcb051f522c1a7eacfc71fa22bca7e3cfcb1f8e2b8a7e5cfcf1f962b4a7e7cfd31f9e2b127e9cfd31faa390c7208a9e9fab3f0c5564fd39f8a2aea7e8cfc71f9a2b827e3cfcb1f8e2b427e5cfcf1f962b0a7e7cfcf1fa2390471f8a9c9fa33f0c5554fcf9f8a2ae27e6cfc71f922b3a7e3cfcb1f8e2b027e5cfcb1f9a38fc71e8a9a9f9b3f0c5544fcb9f8a2ada7e4cfc7157e3f247e58e3b1c722a5a7e5cfc315493f267e28ab29f8f3f1c7e48e3d1c762a627e4cfc3154d3f1e55a8fc593762ac27e1c9b715453f060048a4900153efe0048a4700153ef60048a4500153eee0048a4300153ee60048a3b00153ede0048a2500153ed600289e3000d3ece00289e1000d3ec600289df000d3ebe00289dd000d3eb600089db00053eae00089d900053ea600089d700053e9e00089d500053e964de89b9139d3e8e4dd89b713993e864dc89bd13953e7e4db89bb13913e7600589b500113e6e00589b300113e664d7800a9f2f26b40054f959352002a7c9c9a700153e464d2800a9f1f268c0054f8d931e002a7c5c98d00153e26499800a9f0f24c40054f85917e002a7c1c8bd00153e0645d800a9eff22e40054f7d8f76001a7bdc7b9000d3de63db80069eef1ed40034f758f66001a7b9c7b1000d3dc63d780069edf1eb40034f6d8f56001a7b5c77f00053da63be80029ecf1dec0014f658ef2000a7b1c77700053d863b9800a9ebf1dc40054f5d8c9e001a7adc64d000d3d6632580069eaf19240034f558c8e001a7a9c645000d3d4632180069e9f19040034f4d8c7e001a7a5c63d000d3d2630780029e8f18340014f458c16000a7a1c60900053d0630380029e7f15d40034f3d8ae6001a79dc571000d3ce62b780069e6f15b40034f358ad6001a799c569000d3cc62b380069e5f15940034f2d8a76000a795c53900053ca629b80029e4f14cc0034f258a62001a791c52f000d3c8629680069e3f14ac0034f1d8a52001a78dc527000d3c6629280069e2f148c0034f158a42001a789c4ed00053c4627580029e1f13a40014f0d89ce000a785c4e500053c2627180029e0f13840014f05800e137c0024f03800e13740024f01800e136c0024eff800e13640024efd800e135c0024efb800e13540024ef98006134c0004ef7800613440004ef58006133c0004ef3800613340004ef18006132c0004eef800613240004eed8012131c0054eeb89860022774c4c100113b9e25f80089dcb12f40044ee389720022770c4b500113b7e25980089dbb119c0044edb88ca002276cc46300113b5e1ed80089dab0f640044ed387ae0022768c2c700093b3e16280049d9b0b0c0024ecb85820012764c2bf00093b1e15e80049d8b0a5c0004ec3852a0002760c29300013afe14880009d7b0a3c0004ebb851a000275cc28b00013ade14480089d6b0a1c0044eb3850a0022758c28300113abe14080089d5b055c0024eab82aa0012754c15300093a9e0a880049d4b053c0024ea3829a0012750c14b00093a7e0a480049d3b04940004e9b8246000274cc12100013a5e08f80009d2b02bc0024e93815a0012748c0ab00093a3e05480049d1b029c0024e8b814a0012744c0a300093a1e05080049d0b027c0024e8380ee0002740c075000139fe03980009cfb01c40004e7b80de001273cc06d000939de03580049ceb01a40024e7380ce0012738c065000939be03180049cdb01840024e6b80be0012734c05d0009399e01580009ccb00a40004e63804e0002730c0250001397e0028023000d39760028021000d396e002801f000d3966002801d000d395e002801b000d39560028019000d394e00080170005394600080150005393e00080130005393600080110005392e000800f00053926000800d0005) (ReplayFast.packedGroup 6 0xe0a900c4f30b7d47fe4e3895712b221448634ea1938206047508182a3fb0c0417f8382a3f73e947d88fa2a3f3271c4b286af12ad47de15982d7053147d64e3883b237547ce3e590baa3e3471449a8484a3df1c14381906ca3db152c36a51eb9ef63dd447051e98af213cc27751e79086151c29e51e5a382478e2bb85791f4147862aa85d91e761be28efc9c10d0647648eecf271f49476e4718a7d11c947664e0917d1e9a1a0a8ebc34f068a3e8a8eac9c10eca18cc8be51d3812e3e8a8e8c9c7129e2a2c4ab51cf8902271a8e6c59523971d842eb4ecb872a3b2c1cd51c9887205828e3c9c11e963d4c34051c592ce125c4e351c3938e232c4a98f4311c147062ed9193237f179c7d251bd836e06e47cf51bb92c623044ac51b9885610d44e851b78e821d0c4df803d01b946d64e28439083d46ce2e289bea36327d40fc51af826206340b251ad842a04c40fd51ab807a03928d4d0571f4600e407251a7893208640fb51a588560d0c18651a3837201e28d0c215036e04a40fd519f882a105c7d1519d817602f47cf519b87f20fdc7cf5199885a10dc4e85197938644141975195938a1f3416d89c2a327176c79885d6a3234124183518f89220f9c243518d842e3e8a8c5c08d01b54626300860313a5461e4838903120224147d285fb0bfa274a8c2cdc11212370a8c1c87710f23e928c0d049213d45fe4448a65111545f633f89c0a2f727142128a2f083d45e613a823ea2ef253c1a9837f12ce12544ab50db8956436a8bac99d10a6166c4405173919a44b28b8c5470b7d45be4e089c32216114486e832503023b248b6cea11f45428e42990a2a2d71af435d91698f8a3e828b2c85122c9459e31a8fa0a2cb1f1444151638b06214c44151618e221c2c4e9514f8892453a8afc687149e1a128aec49f06f541ee4e0907b08aa284c0c2515b86c215f489151598652270a880c8b12201455e6048c1ea2ab314410d8c52a2a7194c84251518bd217ac87f514f85720cc28a6c9bf0b9a17442e250a58c6242928a5c5550df144e631b9138a29329442f05147938a0fbc224912ca28b24ac89851438f46249c8585141938a0fbc225912ca27f1d942ad86c521a144f62c18853111143264bc90c8a27714fc855510d913a443289cc98320de44de47b8a7f11f544d632c91338c321842880c76d220144c64e2841d147a1082897c87313a5400e2289002a25b10744e2512b930241bc47b51299bde3eec6f85111913a4442893ca1f047944961f38484a2471f0444451219ab20ea46ad50b78e8a42da88fc35308fd44761a98480a23734dc6a251199b1e3ee46c851099c22442288bc3ef08f5445651a8482a2270f9c23e51118afa1f04444910f951e42ea886c589133a1f04442510b9386114419450d9a1b2386a884d0d91c31441e481890113a5441645b83d31385440e2be85c0a11b194c31a908ca203265c4d850ff92fa25dc4e950fd890a287423d50f7a1ee177287dc23f143608ea87cc9bf0e8a15ec2e050f7949e177a87ac99912fa1d8c4d850f391ea2a5447c50f18b42169c2ee50ef8aee14f2876c6211f4943ae24a90e983761202873c6b10c21439624a8480a19f262486750e38b12267444350e1a1ba271286fc6550ea61a3c34350dd9382114483c50db8376121a86cce151f7a385a86bc63911e543563b290d0a1a71b243638fa0a1a3260c867c6390de542fe42790bea19b168c2d785dca197175c52f85d8a19325fc4e950c78d8a1b0c7d050c5937e1d142bd85bea18718e44e050c1839e08ea85fc84d1f4142f60c489c0a17715f485cc8af110942de3a790b5838208f27aacf3b1eaa3e92859c67f14de1a02858c9c3102e2a0c40a5095937e1d1484a50af8f1e258c46f50ada0de402a855c8530d8a160c29e50a9908e22a444550a78d7e42964c186f2a14721447d050a19386427c5158328a13f0cb44e1509d8d7e271a84dc275048942661f383ed2016271a84bc47f138d42564df889d0b1216fa849c2cf05963e7a848c9c1028e112c7f6505f85a6417a847c9850de542367d586b70c2e1842845c96912a1422631b8fa0a10f093c0e08240a10b270431a867ea10706d41225081874e0e8c7d1507fa0fe27440d4818f0d0141fe0c981af0d0141f6329905ca0f7249c49490798306270283bcfc1132e248c4be89b0a0eb271c4af897720e141ce40c8a7f103941c64e38957151e254a837c8cf11a23e82836c82510463e92835c1d3047541a64c089c6a0cf0f8424350658b8626fa831c86d10de3e92830c5c7137d417e1688f9ea0bb18d44688610a0b727043448a6b0d0541661f383fb12ea414a82bc10702123e8a82ac4ab08f5414e3c6890511c141461af835d1f3d413e40d89c2a09b26fc1e0808301b5412e1ad83591f3d412619983391f45411e71b8e469fdf3fbc65950459fde32c2821cfef195d41067f78caca07f3fbc6554fd59faa2f3a81ecfd5179940ee7ea8bcaa0733f545e450379faa2f1a7e5cfcb178140d67e58bbea0673f2c5de50319f962eea817cfcb17713f3e7e78ba2a05b3f3c5d0502b9f9e2e7a814cfcf1739409e7e78b9aa04b3f9c5c950239fa22cf2810cfd11675407e7e88b38a03b3f4459b501b9fba2c6a7ebcfd7161540667eb8b089fb33f6457e4fcd9fb22bea7f0caed1fc23f3456f50179fc22b6a80ac9bd0f4d)) (q (ReplayFast.packedGroup 6 0x3f3490d8d8c9f9b44646cc5019a032486c6c55019a232365a7e9cfd32436361a7e9d1191b2540a68148fd31fe633427e9d21f19bd40a690e8ceca06340c48148ff3199d40a690f8cdca06348746755033a06640c47f98ccca063487c66d5033a43a33a281dd03b20663fcc6655033a43e336281dd21d19cd3fbe7f7903b248e325a81dd22119494116822903b248e325281dd2211945410e821903b248e324a81dd22119414106820903b248e324281dd221193d40e681c903b20562eb4819503997a22f5a905d20b207240c48148baaa4172f445ea501da03a482c7e990191f9a405c91153039bca48ec6f353019196186c35b9290a5ff3ebc34f8ffd0a1a14d283dc92720f54bf621089c4a5f73eac0a08126a5f3093409b81f8a5ef3eb43e4879f0f014bd67d485430a794bce36e86db11e546b67d4808100f147de7d691f6a3cf3ea48f351b1842a04c48d891aca24b271c2489124a3d33e9c8f451339f5644ca8c3cfa9013601e28d1cfa9234546ee8dd89c6a31324044819189230d4bc67d4808306aa01e2880cfab0286049a8b8c9bf0b0245c27e0cfc12201450e8a189c2a2a7454c4e050ef9f5243ba84cc3df213142ae7d490aaa1eb3f0487a52ef859a0b5480489c29fd709c47f552ed8ed609f2975c24f21053fde7da8ff6a5d3271c4b288c912a141767d5905ca0fb3eac83e52e78d3206945c18b810be617b49248115137d48be91789c4a40b02fc7d4809906aa06fc90252e58b361acc7fa52e3873e27dc1cc52e1937e170452b9060a5bf220c531888aa5bb05845058162a5b71db47e0892d116a26c2846c8d12119437e86f89c0a5b33ec405852d78d12270296ac483138d4b4e23d89c6a5a312144e34fb79f6e1dd2967c68513814b3634389c0a5973eb43c04fbd9f7a2642964cfb50f794b1e40a89c29f7f3efc25d52c581be26fa961c5bf137d4b062e089bea0ef22b483b52bf9f5a0a6295ecfaf0a6941ce83989c2a577207c4e152b9903a270a95bc81713854ad640c89c2a5673eac09352b19f720f72957cfb30ca14ab67d48078a55703644df52a981c626fa953c0db137d4a9606e89bea54703844df52a19f4e00b294fc18513814a767da82c8a5373ecc0ac5299884a271294bc41f13894a5621189c4a52710844e252919f561842947c32713854a367df89aaa5170cbc4e15289864a270a943c953138d4a164ab89c6a5073f044d85281929e271a93fc959138d49ee4aa89c6a4fb25444e34fdb88fa271a913cfa90a7949867e084c4a05740ac9308b8b171a2e0c5c08fe5244e49845c58b810bda2e0a913c9bf021e2db45b88b5d244e3f5e5a08599168549869308fd716da3f6c7eb8b6d24fa498493d922716be2d1480e920b1fa640647e69223202e2b5c4f48ad8a4fb3f5c5b69261137e2d645ae927b244d3f6e5ab8b5d1fb6489a93dcb4101722d0a93cc1b524ef09c41235275912e1624806527385ae0b647cf5271937e1d042a79064a1f326fc27f90f8a4df22045428886a4db270409f818d217949ae6018693180949a61f58f9ea4cf3f04262500193821a3480052659382416c8ec86911f49488e9118aea9faf3f5c5ba5217a42e382a931d2171c1149867eb8b769fa73f4c58b520ba4162c9a92fc1950d42270292ec03b1cf60c1a92dc681138149660fb8a1103f5495e68c833b1a354956628870918a5494e6ac88711ab5494644e916511061f1c7d0524f9382146c490917ca49b0c147668306a497465444152498d3e06b47d28fb51f45491e646876b1915491662f8c511446314a921cd19104e346a920c56301361bca91fc9bf01b627f406c523d9f5a0d448fb523b88a624a44e15239861a279c1845237854e0dea91ac9c507e648ce225922ea463061c4e0522f884a28b420e522d937e038c4f380dea4570934121508f8ac2423a914c451084d3f864cf8506a04b094c11e4fe984a608f47f1c1d503a63e7a7e8c5610bad43f687e89c69fbf270431c917c9fbb04e412e815e9fcf186430e825d0062057a810c32b1385408e7d384ee9f9f3a747618f9e9f9720f441c8fa09fab0e941d089d09f8f22145448880a44b48947e38fd51f9640b45d98fcf204640847f38fdd1fbe3f445c98b81172a2d047f18fe916862d045c18b8116262c54063859f137d3fa658d8b2f1fd22d0c5c185cb16493fa659e8b2b16762d445b28fe916f140868108b4b204a3f945b05023a04a3f948118b6516f63f9c5ca4fc797a22f6a912cbed17d648947e38bdca44b40b45d79035207a3f665e88bd8a05b40b47ec8fd716f648948118b669fb32e447eb8b7516da2e3c5c18a0917013f5e9128b6316c23f8c913d01f168d489680f90211699407e80f9225244e3f5c7ec92231fc1489e7e98b18a44b482c5945223a4462b9c28f8ae8a447270c9118ae90a3a2b9a911c9c115d2015c573522199323edc64d521f99a63ed466a521d99c24654671521b9b0644146c252199bb6110c6ee52179c0e4714702501b9c4e3efc71452159c5e3f047185023a0422d44811920b1fbe2cb2810d021242a3f4c80d5215a4162caa909d0a31f421f2444052118c721d6c37d520f98a208ac629520d938e431c851894ea4172c8c2b18b24a4132e045c186050bfe3e92903cd131a4a349c68c8d1b1a1a28c468150a78c721d6c8535205810a01e2901c351053e) (q (ReplayFast.packedGroup 6 0x515660186991809514e4c28561211e3d3c37c4f199e324b32a1cd33726c24ce46b7933b203250e2a28c5630729511e3809446a7ef1c0c9fb544f97062e04a26c11502323e8aa25d2911f4151267d290630f2e21aaa23c70713a551166a094439aa23582a20c07b255950fe65a82a9196d50f613a823aa18309c4860543b938641b47d28797257550e699f8da3286a36b4a1bcdb91b8d50d6989921b21b24c5481e9109206950ce78d8f250bb145e61299178a8631c147d2542f84ee2742a16c6530cae3e82a15cc31188950a628d9142a84f1c142ac86f8a84b22cc2b0851b0bad3d5e46f8f5711cd508e94e8fa2a84318b438186faa83f3d747a886faa83b178452d85daa83713f42f391b2a8332714219917aa82f17942ab85dca82b271c0e09413892a3f6aa07d40f138950462ae9226a81f1144896540d8c7215844c486f2a8171d149f854098fc61fa44734f219e4a3c849605407937e17942a59064a75f4e7c9d754058e7e4f3c39b5403a4764a4aa00c893113e441a9ffd23b08a24b1a9fec78925ed4fee21c803d06094fe67d093db20454fde31886faa7eb158c04c85d6a7e71cfc9f8c6550e6d4fbe91d9292a7db05845068166a7d748ec22492c6a7d3231c94b53e7938e12ac87e53e5823a046c4e853e3938e12ac87553e18aaa17942f153df9382249c7ef53dd89ea408a9edc65f0cba3e829ecc563013a175a9ebc7830f224b2a9ead1930bb63c949cf53d384de091a8efd2c7256a3dbc8ef53d1a28227029e7c65b0cb23e829e6c5550e1a1bd29e5c4f720454f261f283e31f3d4f1e2b185d6a78b04ac9e1c14325654f0609592b2a77f3ecc84053bd8b2a26fc3a085e50a96227483253bb9e663cec2ee53b992ea1e3c47053b78cb244ca9dac9bf0a9a179483253b38b2a26fc44b854d0bca1d1483253b19f4a41b43cc92baa75f239c472878b275b188c7d253ab918623147d053a98f0a4b2a9d3c5550e0a4e9637e8a6d0df14e464619390a74712ac2589280a743065c0ce9080a73f24149cec9071f494e6e3c292f6a72711b49c95399832200ec96e539793ea0e029cac4952727471493e53918f0e4bda934c3e924d1462e4df825d23154e3e14f92bea71b04cc0b2538b938e125436091cea713271c24a81c9239d4e1e24a808506f543ae87589c6a70b271c24981c51fb54e0e15092bea70306340c89080a6ff0504959537d887e04dc0af537b831a06447d15379811a0dea9bbc491090d4dd61378253048d468e04d808123454dce12e93718256057a9b7c03325414db62c69226a6d723244658fa0a6d323249b3c79d25954d960e3812b03e54d8e44c8895112e26fc21c803d060d3dae7b38f6b11e54d868908d60a6bf08a40f84fd39b3e35ec7e9535d9aba35aa9adcd3b1a9d4d6669d8d4aa6af34746985355a43a34229a9ccf31a11487e6798d0ea443488490f535198ae31aa9a7cc5718e14d369838c40a61330b46205311985a311a813d027183d4c169828bfaa07f2f845fd503ba60a2fd2820cbe117e9491e7f992471a3d3fce90e8ff31a15487690e9041207640fc65e521da43a33d2820d30f20824c44641530fa61a4c3c636530da6164c3462c530ba60e4c2c6215307a60e4c246175307a04e4c1c6105027a05e409c605502fa60a40bc5fb4fc99f52393c8258fc8a60b40dc9828be2a697392c7248fa7009e424c01653499f5202ec04181cd00f147ee1a78829105e0d148fd52498d32069492450e78cba23147d586350c36439a89ccef51de244e289dcfa90aa244ea89acfab11961b1c89a53478ede14229a2c9a10f51485e4d0871ca037118422f521988c206ca80fc4b700b540ae815901ea41740ac5b8920b24322e2281bd02b206e406c5b95129a252485a98bd129262d4c4e9899316a68736f46e653419b7e372a99fcdbd1b954cf66d28db2a67736946d853399ae63f3299bcd571acd4cd66aa8d66a667355c6b253319aaa3592997cd371a8d4cb668a8d28a657345c69453299a2e34aa993d02919fd3fbe63b8feea64b31e47f75323989e318a990cc4d18c54c7e6278c64a63b309c61c5225a44a305a816d2251829407e5b89036a05740ac80f8b48a0572d145af50479c3e411a81ace1d208d40f670e8e22a6374c6c5ff4fd9a6362ff2912d31b244a300281cd03917c94c6e98d8fd9207a40d4815902d17614c6e81c8be8a63340e45f350479c42411a86cce1321b1485e7019216a62f380490b52639bfe498a98acdfd24c544a66ec9128a627375c89452239baa488a90dcdd32445405e6e890169f9b36047e650199afe406288ccd7d2232486c6c45119a2323652923cd071fe748746785029998640a2818ccc1206140ce65f9032a43f32ec81d521da07e487490f8cb91fe6332290fd21f19ad487690e8ce49fdf32247f75045990e4112821cc85208548866409040a07f4c4481f922118fe491c6475221a4423272988cc69261f3154986cc3f261730ac984cc1d260f301c813cbf3205f4c145ef5037970e482a982d219260a40dc8178ba9170a409a982cbd117a548665b7901b968a2d6a80ecad92039485656b901ca08f411c90a901b1c59485690a8e34a08f411c90c901b1c55486690a8e32a25344a46f692191bc544a68948df6a447488c6f592191bc1488e8948df4a02f405c6f492191bbd405e8948df29f9b) (ReplayFast.packedGroup 6 0x56d67d783af1f4556ce01e815ea3230b348c855b18ac6027485355af87a2480c1ca8563214d56b63d092caab5725944ad55a988a2270aad3d009115256963e59212ab4726fc08b825b2555450e4549142ab272324ac955a193824a7c4f69230ab3f04ac12e81f2ab3b1624acdc89d1105566602a916eab2f0f049fd559585521e1c1bd55938f8a4ea2ac8c1a703563f52ac7c26503e5563601c8306ab17249c80554c39f424daca615589878622541bd55878ed61bea84ac9bf09fe4252ac2c8c11302256aac1c12902764acaac0c37f0706021414f8f9eaaff340c4e18d211a46490c6779352aafb163ca08557b93064a02abcd2a71d164a9282ac9c7039e4152abbcc03180a06940d68fa2a4070f4404e8394a72f0d4414f9397240546fe2f291beaaeb057c7528160aae7271c4c191feaae3176c52c85deaadf1f0444e8884aadb07cc75381f6aad70a8c18655698a36176aab3c10b021a2742ab2c129027a4acaab1c351056e4e3aab0c76127e5557e48d82cd2525444e4e384912225557602b851f1385556e7488e8b03e1556609b9555806a057aaabc9c72aae0fe4aaa919aaaaf271c24a92d525a207148255555a0964e22a64d02b206e53245b655538b22196c28a93caaaa30c0c516830aa87350e41bc521d811a546424f943994660deaa72c35329c712541bd5027915e1654440503b9f663e92a41d36b2751407680e8bef137e520c5ac903b1382455ca6c9026a6074c0ca7194e51a4e34d46909438a07340745f889c117ba51ec81c8bf9181950d69819434a673538c99c4fd3a9ca538c7e95017a606405a88cd4e322314c6680e9318a44350fc9105215a03a50fc90a921d1a1d40cea1f9032a61b407490a930d18e140c6a1f9030a64f50fc9934fd9a03a3f62aa7d01d20714c1690a901d26094c6e80e931a9fe74074a1f92151fe54d5690a901d287e4d529a6d01d242a4d32985d01d242a4c2a923d215203a50fc9238d30aa9b485480e903aa61f407490a930eaa97485480e930d18d5552680e9215204d40be80e9215205d40de80e9215206d40ae80e921520554c1e80e9215260e311a98ed02d26394c4e9819312a2534c0c8945317a6064c5a911d3032445486e981921aa67b539499e533ba9ca4cea80cd4e320313f36a718d751f99551ea728da0aa8b53946d155438b0216147d05541828a4acaa9fc27125d554f62c78853110154ee0af8e7302c954e677f850d238154de38c87171f4954d67d2939f0f3223e2a99c6bb0d7a27043ad86391ed63e849ed8f0f1fbd54c6129815eaa5f228c946552d925244b2962d2a313ca4b12a95c84110863e82a94c44b02863fb2a93c9832927258ca495525aa36548e7678fa2a3f734648fd8d1aaa4300cc953551f9386146c49392c6aa3b31441148c52aa370eb41d889d0aa33023424f8378aa2f271c35f898525015456127823ca1d3271c25590e8aa27260c31c86faaa232e0c2f68b80aa1f4e7c4609136aa1b23049cf88e4aa1709bc12155098f1a3e92a83c271016e0902a82d215203a40bc8ab902724d62fc2a81c4392a034a5c51f9292a9ff0f0c44454fd84a60912a7dc25d254d53e619a833713a153de3e38895110553d64e28439252953be09b94eea9e726fc01e83c1231553c64e0826f028e48c2a32c49f28c953be01e843f02d153b61378244a9d7270c92b8d24a08f436498a9109208d53a637a8a730de53f963ae86bd1fc93fe67fc92a0a9cf11444e252258e8a02344df502da03a40b4912947b17dd48967ec9224a9cb366c4638d9ca03b2e9409c8ba6a6074c0c4e25215a42a010480e54e39af20f0c6bb50479c4a411aa70c58f0ab6489aa2bc0b704ea515aa6fc449084d53762c985132795536e4df80bd04a600c495354d9a4d62f72a6bc94b128223caa6ac045005e4a82a69c3bb078a27429c6c18d271947862aa91e10de614548445179816e45e2a68c5630ac20e62a67d10511560e7aa66c5930a26408aa65c2b107464b8aa64cb83021e2e02a4ed49d11f5531e02894c5915e270aa61c78511bd53062c785931f4152fe02794bd80624a82a5dc3c3111152e67848f070bad52de2ee8f170bad52d64df85e709fa506ca59ca55258152c62f485eb13a5506ea0d89bea95f17942aa85e0a95b3e9428791c0a95717942aa85dca1df156c87754a984ea43eaa53c2b5257d529601a92a0a947158486550b3a1662702a50c79f1f41527e4e0868d0c5e496a7a7cf4f24b551060499440a93b3dcc479549b8942122424354998be217bc4e9549784a608faa4ac9c508664a5aa1ccd331a863544a1c549391824a1aa48c98327ed523e91d92b4a91b09bc11d548b8d1a3e92a32c08d28c9522631d86faa90f31443898c52a90b49ac5f89040a41735346af514ba0da47bc8a54fe58ab61bca815d02b1fca482aa41d215007e4072a40cd2128ff33dc686547d98061a946024e71a58a39c4953547b9806065460254799ab20ecc6ad5477938218bc47d8f5b259951d66d48db6a8e71c547d25471a07a40d278cc9c11fbe18e478c546f98061a7c602546d985230c2a35c9c10c5a4b347ac86fca8d3270431686fb1eb24b32a33cf331f49519609b81f2a8c7314438a8c52a30735648c18d5aa8c31be47a786f2a8bf11644e0545d839607347cf545b837a06fc7cf54598a1e4ad2a2bc253047d)))) (q (q (ReplayFast.packedGroup 6 0x23eab88c63b0c665782b87c76b0eba43eab86c5151f415c2e2b094b6ae13271c4609028ae0f0ab495f570581124aac7498380a827271c8259412ae0726fc1e0803d247d5c06af38fc8adff238453d88e4adfb16342c88fa0adf7064c0c789d0adf3151c91356f79f46463404596f59d163a4474292d8ade72f7481f8c0d181e51ec5f79040a24f449c11f55f59f9657d2941c98725055bc6126945b04795bbe4c584a711e55bb61a98fd507395bae09881a502c95ba62cc90a311015b9e4e0851b2db94f4e0da93d2adcb1dac13786f8adc715ec39b56e1849e467411e56df811a07ca8acc5170a2a4562b6dd6db137d5b764e087651fbd5b6e2a685e5236554264b1939f2a1a570c3109508a94722cca5156d983f227d40fd56d7a1025b2ab62c83b2d895b560458fa2ada706640cf9080ada3211c4558880ad9f09348d756cd98a2089462956cb870227d41c156c9893a3efab63c23d1406090ab62c96320514c7e4e384932c714c8e991931f18a2314c6248a2318795b0e8cd92d2ad83259446f56bf86ae49bab5ec89510762232b5dc24f2d73070412356b79382249c8a95029938e49f453b927ea067267411e5101825e4402aa2cb6d1fae40aa9e6c8ed220e4e7c47893cc9f9b3f34aa2533b9f9a4cea821d04320653f667ec8c10a67b4c6c6095545aa8a4cf2a1fd5451b5d40c6818943f20523402b5ad03119f95ace8188cfaa03335c480c55bfa4762712a2fc457138624bca2f50a1a14256fa9d8d3b1138545be89b89c311f623dc4958ff10649437686e916eacd73bf4b3556418f2a5902aefca792bbd520e77b9482ac0f49cc7cf92692c0d55f641885492af95a164509684a6f3127c9bc55cfa38a573aa6ec65729b954e677e9538a9df0974a7754bf816a52faa7dc4f5137e13e4a7d5503aa062712a49d493138d549ea9389c6ad6315ec3aa85e90bb54ff646193fca7a319549e85369909a4da2b57c6b30a924db2b56c9c712c623044a8539b91864e6a9b7c2d326dd3f267248fc8a94f0b5ca535643809a590aab1c2d107e2558a8f4c51323d15aae41491d7105e40eaac9c8512b255aa61f48351054247da9e1c3f327855a9e05e94bcad4b1ab42a08551244d5a8e35886170cb24a429c8c83927215a868e28939239d40fe98c903ead3f151c855c55f21555a7644b857d110d596e356965aad37441c8c4874b20c9598e16691b91f7e598ab4cc98524f55a5e76c89d0ad2b0fc41f98f9ead271ad493e56918eb65a3e9ed8736ad1b271c8cd8fdaad17431ca9356858a9e5a12b44d19b257d5a1e4b189c6ad0b1e3c4ba8862ad074dac94356818b1259fe3ad86bf281559f64e388351302524ab3dc98120e159e64e2905f2cef10c494b54a787e2529ab3acd6f203159ce28d917cace30144950566f88823efab36c25104922742b35d39f0c462382b34c61b2521599e482879b11ed5996a4e8fa4acc753e4186566192e64a3296bcf231e2e4b5ab2fc1c12cbb093c0fb52a3a54627fc955565b8a92586ab2cc24d03ed595e05f80c11f3d4ce699c933aac8702d4a5e563fac7e590c4e85655a05e55248ab947b17dd5576aae851d1381594e44b88869d0b3a1474381f6aca326fc043922cac9f1f243e59648a233357caa3d5471ada4462748ce8f1d2a07da745ce8b1d2207dab26c9bf20ca292c8d9548b8d22522ab25c75d0e6d592635e86bb1f41591e72e8e5b289e54444df56458552238ab21cd19069a346ab20d3ab0f064b2ab1fcd1b069234627e9cd191462346a9aed35d1fa558f6ace91698f8e45a2b1dc055138158e64e38fdb146e4b52b1bc9c3115e146c95a55e1abc22702b1ac8af0bad58ce0b389eb02c95326a64858b168640ac5b69511016e2d5c81b54c9937e2d642cc8b43299158c62c185450d5a586a962d2c5137d58be7688fa2ac5b07cc74681f8ac5730f492a8c4518b558a64df8b592991589e90394eaab37162cacd50a9a01229848545625832205a2b11c88b14c222028c6c215231958864df803d04ba4aaab0fc495090d4b3e4e0862f124e496c53892ceac3b21144248fa0ac3721242af9226ac33392416980332c01585e0198304ac2b1654b06524598c2491461e8c44a9ef225441d94f722ca3e828c7c3530956463ab09c24313fe08eab08c8c12c1f4e7c47d560d908e22ac937560b836a469ab04c9c3204228a48ac560785660d449c1560581824a82b01c29f061d58067cf919d254157fe28c86572bfb13cc81155fb9f56417aafcd48728c63e92afbc9bf113a13fc96055f5912e220a8f4c65723d157ce0958168abe302fcaf4553798a254dc62955ef84a60582ad2d5a5110157b61848a27060d39d673a8e79255548de1e18897246d57ae0d381ab13a157a604c92acabcf02cc05a8f9ea4bb0ef44e8524da49a49747d155e58786221aaf1d5451b5957862288fecabbf459444187c721a557761518fa2abb7289c1bf55d98b3a166c7d055d7930a256aaeacff125c5574e1cd8a29073157461c189f106f9573e1e0808d06fd57367dc89d2ab971d74379510b80aa442aae4c3c31105571e7f882b92b8b23f453588f6ab332704acc90dd93862704025845122b239ec86e55c392c62304add55c18e82153c96155b3887256caadfd159213e48ec7f888f2ab7b221c8069196ab77238453388e6ab731afcadbc98312b5) (q (ReplayFast.packedGroup 6 0x60748168c2718754366c1390d8a213609c8845871ae4e34cac37d81d184961b6c0e8c22b0d75c9c69a586984b2063c0b257fdb0ce5ff4186586791421404961585793861e64c2b93b0b0cb153c3a092711e3a4b0ac2bca51209d49c63a0927130ae4b828a4d1490bb9618e4e188b30a2a4b1ac30c7a311f9617e02192a0b0bb271c9688a211fb55ff61e197fcb0b718bc48397bca8631c0ca185859806a4d2ac2bc04130ab0f0c1825247825a4aca7f9d81d2e4e3f5c7f993573052491a823d827262e411ac29d1551879614609896331d5607e2c27d1c5011a50e2c26cf431e92237ac16c03d255560e6c1c982d138a112491751df98ba30a49845833811a5daaa2fc3532e5d612e84094d0b05b60b44e25839b07260b44e258498c365b02c1cc597047202dc05e89c3017660e4c24984b10a62714457922f2ac6517c225919d13823eac3b098330a3660448ef584b9386409c8ca9502b093271c253835325a560e64ce98391389477e8c991deb08f60747eb954d28f6455ac22c22113a14d3e9a79042ad27271c4b29692b08755747f65841a20a22ac1cb583f825a60f621f815eaedb04bcbb6583b86ae20ec1c05839938e129c1a996c2b06f49ec549972eb06b0adc1cc5833933a197c32e92129cf322bcab44e939d2639e4b175261879e4982c18c55b302160be75581fab05b0fcc1f8919caf1b464cbc6582b826e5db2c14cd031fa63412c13ce0d1316383ac12cc4b2489442e88589c2ada74e84b698fd4b0474f6c3b08736b04341945269060b03f08a41128fa2a63f070498f581d9832070c60d581b938a10e494b5819918e45eac0bc03b067257b2c0ac03b2321604eaf18db8b0231f243e58fa0b01f3aac840580d9e063bfc9cf56178782585ac05d08106f9602648288e6afeb0f04bfa5807a3625fca9a8d35124414d2604d835526916016a7c8fd507960ee4958580384e2595c11d58019f3e46748289186afff161c44e87c711095ff602092c2aff70b34a7c89d1088a4a2abfcc4451fa95fde153830cafeb00e418755ff8b0e1f2caff535da4d24a5a9acd35926b95fce8c68fa3011607eabf8c9052b755fbe1ce89fb073d5fb67b78f7b2b895fae840835307095fa67eb95772c8e5952bf3c9bf01120f0496257e584e2094c05b82469ee33dc47be95c4af6b0f04bda57e3826205a2bf0c43b25255f7e4e183d100aa5f6abeecfa12c3a4b2abedc9c308a20b3494452fb825e4beab14cfd716da544481750379fae40dcb14575f98663114baf57d99eda3de4ae2511d89564472bebc8951f964b7abead6b31a215f4e3978c66a1d712ac1a990eaafa3026c1ca55bf8c72527449389c3138a0b34adf97c8af9f467481257cd87ce4c7abe5d049043e53e2be4d7c1138940dea889036af8f27141f39418af8b3ea47d054dd8f8e5372be1c56110d55f0621c9292af7f098439096c6af7b23e454088faaf7704e409b88dea81b1d94a0657b9849a070411e57b782220d1c95857b5854e4872bd9d1b320ca5934020826102bd5ec6018815ea0770ebc43b903aaa6f14642c393dca3af34648eb8d1aa40f34949038d191a365d8467b88292a6e5ebe8218c5b18dd5eb62cc83c320195eae1a88f9eaf531c2c95757a79d563e8abd2c39514660e5a841c24d21055e8e09c815eaf43225cbd04e8f86f63a3c1c157a18a9e218abcfc69924b5410e98d9042a4434c6c9105045a6364112992d31b26493fbe98d8fee9fe74c6c7f95355a6364d52923d31b248d5e764ae94b0af373e8c84082a307015e6631191beaf2f471493f5795812a0e72bc9c097073140ee81d8fa2af2310c44e2548f8892523abc7c2ab257d5e364e188af23bd5e2e2468fbeaf131d9431c855529d15e1e4e283ef252945ae3e3916aabaf211caeb5785828e104abc1ce7f1d060e52bc0d55d0a263fb2744c39f1d120e52bbfc24d27a55df64428a8f111144464579110aef7114489856279a26589a845c9c71076422abbcc137049a516c04281f2aeef271c4ce884725015dd601e9530aee715ec3a08736aee307241af809923595dbe9298d48a8db317c922925528d9561e11f91272b0d5db624f81f2aed747144b281f2ae4b144cb925769887610c48ed5767938a10e494b548daa1627fca46546ba8d62974a3457658eb659247d086330df95d8e60186a718095d8668c882f1a355d7e8aa8c5aaebb271421c9296a84b1d94a12575b891e3efabacc7cb0a324b1ababc8f3152223d2baac8950f8245faac2c9632b095d4eaef86c72bb15d46a608fa10f8e2222ba7c2612d8d5d361e1889527f55d2e4ce8ef11dde1674ad35749a03e0312ba3cfb51f4955864ce86b52ac159467459650ae8b021c07257438aba175aba0c9c5087245eab9fcef11dea194c30c86332e455cf64ce95b8ac2b2674b0a573b9152448ab9cc21904262742b9bc6b70d723e82b9ac61f0e061a34957525d87924972b99c63725215cc62c996d0ae5f0d5c940572d938209bc848572b937e5b6c52593b4a63731f41308c7aa67b4cf498d972917f14c6e98d8c10ae53300c6028bf1142e2fbab93cd2f06ae34b2b92c58527b95c8e9b5944aae43237454888deae3f47144b1837eae3b17cc2fc8fa4ae3756fc8964f2d9e5a3d1c7d05719a38a11ac9425541836e0fccaa05717811a09740f99715943207c2b89d23b0892) (ReplayFast.packedGroup 6 0x304c2c59ab84ea091ab57c55b2d5d59969fb9664b3534e9c9fb8fa4a21361ac8844f239e463c5c92d597d97ba65f2cd3ca39073d66967da971cb347584c11f80bd1fc53dee3cc8f7b11f966865ab89bf17ba2db4a888fd6b33f24143cc88fcb33b54e47d253ada75a476accdcf051dfe3c0ca9a5999a87e36e2ccbc171048d51c66a89547266e4d846d493392cea36dc99f9470b32b25eca5859939a3220b468d581d839e4472ca3c03d04a6651cb0956698d5659a2cb5cb5717ba65ac8ab8fb5303963a667789c31a0a495cc74587d9a32346cbb0987cb3231e7ca8f598f8a1e55c2cc6c90b29616326c6492c2b31726fc2a785e90e966242cc4d545206e45e45ab598797ba65464e08bf128f66542abfd19d20493f4ec388fd32afd661601889beb3073434caf5981a8b6091acbfd91322aa316ac8ac9c31a06490cc8a583d807a60f298fd31f138d62be5f8817f17dd3dee7bd98aeb2fb455c7eb92e7180565ee6399044b2f3546c1cb59779b8224246e159758f1a218acb9d575209158be7448e7b2c5d65c6606986cb2df51bcafc596d8812101acb5cb57137e2f748ab8fd728aa4822cb4c3332ad5659e2458486b27f0d7cc9f5965a1020e7a88fc495223d658e9248c04afa30d7cbe85961812e0842ca2c5493289657e6909870b2bb00f4af7595b9f665c72cacc55125e93ff67fe939eb2af57241825955862e0c6491c595386825ce2ca8d04122ad653e0e281c91f3d3a1e7438e952ba5653644a92deb2974e7c8ed59498262059aca3c17102c146067449180b28b1ab4a70553f816e54faca1c3bd31f93fd63568ff4b2830ccc94e593f81320e52c9ec6bd316551c6af18dc51b72405c6e3921b28e164ee31889070c461c0c957593983ea282c0fb5937a2ae30cac9acb6d2a224c1a97cc1b525f164ce8ab9308b26342048e9503bb226316c8ab951d2aed51e66ac8d5b28f240ea884d32f2e4d629e2aa98a6a4c7498c884592f99f2343281dc879207564b69849350b2573484c94d8711a79649e21f830102bd6496286925ab2474e7c47c5921849a58cac8fc9c3055e0ccc84f591db14a646e7da95f8b233300c60295771f6262b2c8bcd49189251b463990452d66311462d932b1a2231bc692904330d633dc99799159a1a5c9ac89cc3323bd55661269558b22300d40af5469a8d227028efcc3d2c5631148ef590f9a9a44628e9c39f07360abc8e9590d98de410ac85d15718663112c84c07d2559641e01d8339061164165ab89bf16da54449a650479aa24cdc9b093392cea4cfcaf18db91b8e486c82359038942122c8e7590184be5d6ac7fd48130e163f618689eb06154c3e9879220a86b51dcb325437a67e578ca1b9434b1f73fc41ca58f99a7e35348908d5eacd318dcb3458f7809a02d49b758f5adfa3e84c79c5152045485690a8f9eb1e300cc9a558ef80664a82c76c26307925d6a93cc0b7049e49e2c75c55d2d5d4d569aa925726ad63a69a993569f7b21d47de4f799ef23db447c58e78d561ab47d058e5819603241824eaf84763abc11e58e3916615842ee58e19f6a46fac6fcf5111f95ade4e0851b2d6d637609792b2b1b713ec2f392e0b19762d4c6558d98c725c4ac6bc6c324cb18cc94857a1a2365e82800d00113823e942869264b1ab09ac1248242b1a71af4b7c57a1a6624ce27bec9750f1a3df4bd058b994da62e2c68cf311e761bd2c67cfa5273e3d4c8ed4ed580823b52c5dcbef31762702c66c8af1111632ec5c98b6b1933c7483258c783861afc126823ca90334144e18cef24ae5202c62c89725855be62af96f8b1870bd496e58bbaa9a62eac60c51920454d9e3c39366b17f1d849154f7d9efa239ac5ec1b52a1551c6894926328e1519e0e2989cab0b20d4ac25469a8d24844a4e94670de562ee8ab94d91fad62e677f8f03314162dea5594aca3073bfca5655b59ab2356ca3c95b5230562d677e8f01314162ce2a390eeb0131e34c0458b193821a6496758af9ee66212c56c6990d3e3e92aa0c12b2a8162ae130874530a162a62f298a0b14f3c0c78091bf0bc22944a5558a598a2607c62958a3a37e54e42868a5b0bc162869cf88fd226e1e64c4fc6311f49627609592b2b13746fc83258998c6244dac4bcfb11f4962568318862b12718dc8994f4f9eb23d3ac48d2e100826156c10985520c9623e3a6874b13a56236b2691b30a02057ac2bd8571f49617e017985eb117092c1348242b1134d549ab55cdab9a2742c43c58709ea4b0ac42c9c3209e294495d5883849609ac12153dd8a2a4f72c40c6ad21dd61fe34c8160b0fb20a47d2587b9e323e92c3cc83111522222c3bc03525420c5418458758dc21b7c4795471a1b24424a3858739e3e496a90ad05123ed4c0e06793faad2f18ec89b5315a62a442276ac30506123b54b4b5655912e20c4b2a5827889a53e2b2ac57d11562222bf4c83111565a72c0ed81d2fd13f5ec0e8fd72ca95c9eb939827260540767eb981d20395416c0e8fd72a0950d6c139434a6af5c9c9ab531bb03a3f5c98d9214a61b3f5cc0e930ca65f5c9c997511bae4e446a982cfd726094d567eb981d26a94d367eb981d26994c2e7eb981d261555367eb954ca61f3f5cc0e930eaa973f5cc0e954aaa933f5cc0e9548a05f3f5c817502b9fae40aa8abd81d22ad4c1ec0e8fd7260d4c76c0e931ca05b))) (q (ReplayFast.packedGroup 6 0x687cd0d966707f20fdc46391952476609e0e09901115e1d74acb90e5137e262c2bd98caa4232714d0f90c32cce0fe41fb923b242227043ad81bb049a609cb73851b0cba1cc4c185211938a687cd0d90c32cce231c91d91952b2e270431c875b038243944c596ef2a661bcc90887ff1e663f7c92d98a10e621c9478f9a24a5eb55dccb85831b06258d2d12cf2325c1609eb2b9276b203070412699abacae66aab33c9c51386687cd0d90c32cce231c22889c10eb640544c599cd838243961a990e4accf27144e1923b343e686c861844508a21134b3359d7837610e4c83844d088a675cce698fd060a640412c9827006a128caab59cd8376673419999d72ad5599e46389c10c725ef4480890313123dacb3395330eb6616c4e191950872689432f865d27b667bcaec8fa931a6157ccf487d30fa24bd48cd89bf0dfe485c7f08fa5006248e412e9a0b32861c6c80892dd06763e6c7ce92feb44b270431c89892a661d6c78c90eb28d1688e3ff9756b443260c80a50c3938a465421c9296b4374654a815a1fa32a27146e7923b2f72070412695032ece5b1cce288c707ee0fe41f3876b233a369c4df8b57334235a42bf9a1f2f7215fcce2876b049a0704b639a18b43f4d146a48cef17ba553c99e8c29186a62bc5fc824d03825b1c5b6902b208261b46188c4b248a67ec82296b3205a4c8c633903d321a33dc68993292c4e61acbdc857f338a1dac6fd9a1f1bf633bc5ee954f267a30a461a98af17f209340e096c716da40ac820986d1862312c92299fb208a5acc816932318ce40f4c868cf71a264ca4b13986b2f7215fcce2876b230a36d491d863734323524d0d89c31a062a1cc53999b1a1a52b4b9389071a361fcc47c5a1fa30a36d4d0f84512186686ad0fc9c31a062a1cc088d0d0ab65c9cd0f90caa68b48ec4c1901513862a1cc655015a47611444e0863911e63daca4e8801202a4d143e999ef1e1e3c4c7ef5a1f8fea346ad0ed85b11565ef4c519417273d686ea88918516da36d491d845124ae2704b938d0d243e3414aa58e79333651548df5a1991566742a10c6fd14ba5082d0bcb832e3a2e02d0ac6950d2e274aa5cc561116652e4c7a5a1394823f6acfbd30926a25474cfb5a1184a666aad07d02b208168362ab85e2b2df344481dcd2530dd65fecbf903b18b6455c7da996eb417123c1e4966eb413125404681f6b40f1aa4bb954838a361d94a5158afb15e6712ba9c5630752574aac2d5852ea61f143d09482b40b2304b9e5a0391525d52d00c9890f465d5ab2dc9892cb63dac7d059ff9d0e4922cfecff12ead411ecfa9046b3f730a4618931132fd67e66a98d60b08b300c0d48c04aa9730a4985935130a6552aca1d95332865ce2ca9d739068e654abe5d7cb043a53e2c69c58131a5483e6288c53241e6112cfbcbdd26a2552ca319963b2c6300a997cc03315a3012818d051239d5c16b8289beaef339447249778ae03393c7289700a7bb1f0c2bc93dcae7f3be4361973eac833bcc77b9640a2030f940de9100ac3339347259618a64b4c948184fef9fde40c2993d325264d40f67f79326a1b3436481e586bb0d64cbacfad86b1a8561bec358d409fb33f64c37533da67a61ba822cc75208961b6607986cb11b62344df57fbaff6270a8f1d1e3137d6246c4889beb0035174c00535da6ba27127bdcf7b13855b0eb6189c6a35709848d55903b206271a88fd11f138d5be641b96f8b1b7636c4df536790664d9ac43d887137d5f960e797e4b0cf619c4df5837b06e271a875d0eb138d54de3e39536a23b44744e359f3af822712b92c65f2e495d66bac89c2aac31654ab059f1918e4a62b35cf012cd55b16b6289c6a9073bcca415393918e4e4acf7d1950f9d59863a69660b28b20f4ca25669918a59a2c40c545310163c605a98f0af7f070cbdf5821b04226fabb8c0b32ee1554e3e19552aa5354a44e059ed8d76231431b93b6a01f557480750159fe24052bafd75f32253cb67888f2cb3d7464c83659e98d7a157c3ad90ceb3cf14342ed59e58c6e572acf1c1c9010207cacd2cb8317026694a2755cb8ac2572acf0c4931fb548864df9189273e1534c10590981226422aa5d54b24415ff6bfe89beb3bf022c96c59dd8e921cf488356619146598280cc9890eb64062cedc75b33b31aa439b58c385e6630acebc3bf092a0dc41dc973932715ff6bfe8308b3ab316c9a759d3a0c64e7c2a68862b2a7654c8c659b9a0c64e7ccdc8fa4a08704e40f958a39dfe628a986d30d20855706ae089beb3a315844c494ab0bba52dc9cf97bd11fa18c43cd91beb39f671409b8171324167368d884952ded672e2c185871f4167267868fa0b38f1244b1c59c5849a070412158958f1e616cc4a53018c6a4c02ce1d3311aa24ce46b09675286f36d46d39185286d67068ab9310ad375a6c4df59bf8a2645f2cdec86710ca5d5acddc55d21ed66e63cd878d259166de4c485610eca406631c94e8a88b61aca229674a417482c80c59b582ca27940b15039a07261b2b79d6f330d961c66919870b25b495462d562fac5e0e7a80ed01d325964a6824830ea3c746fc8f191b2a9035204c9459b3aa8a40dca2b8b56b3634b8c1cf94d1220a432acd7c50d0bc166b651c9684b2fb455ccbe8c04b2b72e0c5c0995b289d64fe1e8993eb34f225c2a789750f0e218c1a999a6b0b3) (q (ReplayFast.packedGroup 6 0x11444e083e71b4e28fc4638dcf247630f4ce68c45131665fc82296b31a223494c359a209fc3270c20d99d7147e270c22889c10c721d6c6fd8cef17ba553c99e902d185230d49918c311896491499383e71b4e36d4463923b187a6734c8b898b1fc168864e086390eb636d46b488832e4e343467b990d1fc35f4c399998b9e3251a2cdec451138226fc44b923b0c7266f48bf58038f424f6ac7dd90721862714bb389bf112e0b344e188af22fd668e0e4963903de07ac0af5211938243f49f3898b0eb63f7c31c8f190a324eacb249468b20f430c4e28439320e00f4af792113345641ec8390c3137e225cc7d88af111148461fb83f92421668e129923b2ece5d0416982d113863fa4cd18599016e1dac0b889c1115e146c73c963723264b1c7928f6f1f4a62b4316925ab1f71664bdc5907938a270c2289741118e27041669907137e430c21c889731f6222444198031f2e264c49f998b114e441c31c9712b00737ec4e2990717ba2d5c81b903f138611445f7904130da553c99e8c372e82686c6338cef205a4c8c81e84492f8e369c4e08dcf1ad243ac8c28db518ce30f4cdb9255322d687e31c949cb1f71664bdc5907938a10e4bdc9907007a4dcc8ce80bb20be0fdcbb35907af7233bc6338bdd2a9e4cf46148c35315e2fe4ce28a0316da40ac820986d1862312c922997b2d6640b4991903d0ed6430c4df99a10afe67ecc868cf71a26589c994986b320e225cc6659078afe09340e089c52186373c91d89c31a0a0b34224845124ae5d04be38d0d1b6a27044638da7230a35a4b2a88971a92220c4449727220a37ec236847108ee251cc8390d52a26158cc7d9874a027260cc5c875d316a62dac30c98130c1430e8619013118e687c4ba973d2186404c23c89c507ce369c51f83f907ee231cd0f89751b9e33bc91d8bdd2a9e4cf48168c672afe26fc5ab854f112e40dc81f98031a923f844e29a1f2186231c1fb8a3f07f2404c23c98032afe26fc2a78975087248ecd1087c90f965cdcadb8a87137e46544c1863912b623ecbab8993132e1ffc8c495712e9e6242d10ca3f118e270cd10876b33893f864e0845128f6270c6819971186e686c9918c4b248a40f4cbd96b31a224ca4abf89bf0f921f2cb9b95b71382319c8c28db524aa260cc5c98b512b6264c4cb8d691fc2346ccc987f32d3623f27f0cd2530d63f84a85826131353f865ee8b57206e40fc4e0947b32e2661c61e99131fc264349a88cf726a6487cc38935733ea63e4a3850d9a1b240d2adbc87f2b6d600eabf89bf2476600c4e08451242e270ac01d57f137e225c2a78975336e616cc01857d115665d43b599c4ac5718e4d005013a02646544e289bf343e58acba692070b2a4034b5787332cd15abeb579810a40f404c4e29195137e10e491c803d240e430c1fc83f713860c4c18a83112fa227144e18451218628fcd0f962b1382439c2ca923b138218e47b5865f2cb55f4625597d12c01404e4e291952b2e58acd0f9195138a10e444b858930ca1d042a790c3147e231c4ba923b0d52404cc5c9664a027162444b9a1f2b8201047859195138a10e4c329013268e1f542a790c307ce231c4ba89c333de11443c389c110c659ac8319014b3a725d4483939f33a6236479d91eca40f271486183f907ee10e490389c13416271491d90c3118e28fc90389c108a2270cc5c9a1f2c56113c35483f912ea465421c854f0e82162444b966530ca00f49fd93030792035c1de95b302c205d4b7d936f091612840f09030b41726fc01e919d2bde05c4b5d5665a8621b54311861b1f4a5a94c0858b9b172666a9b0c54f28620934bd186d4a40f58ac4e29195240e27148618a3f343e231c8ca93610b1218e43ad90e70d5248ec80c92171312596c2ac89c32cca197c2288f18a6c3565c80a5207ab2e26fa787d8111385405644b8589343e1d042a789c5218628fc31c875b21ce1aa44638975232a10e491d95c130ca5ff40208f0b20264d1c3ea90153022666cb5294311e1e3e9280ac9c333de405418983111316669a787c6230da958ae6fd89c52186687c6e7962b1bf6271486183f707f248444df8f0f039e12ac872562b93824cdc4df962b04de6712b15c9c108a2270c6818a3f07ee465421c8cef2476485c6a4962b007a4c0c903533787f20fdc21c803d233a481e7f495ef02ea5862b15cc6724aa2f74aa7933d17e22fe44e0947b32e230dc61e8c4918be65ecb59902d264640f4688932907ce369c1fc83f7343658ac622990d240e33dcc358d0d1fc24d449a9987133ea354499b9361267650dc6b496749fc32704a3d8bf117ba6404c825217ac626804d12c637302165d6a0b98a320c665d47d25211838255fa787cf0f02fe6712787c9c5232a3c3c98197b89e1f35a44e2923b19de373cd0f90c3118e28fc1f38da707ee0fe4cdb8bef1e1e2f74aa78bf9112e319c61e933d205a4954990903d230a36d45ab9037208261b461b9a1b322e2a1c806863933365ee4ce296570ed639e4c5b98cb0a36188c483898712f6496c8ed86971f1e52c2d0dc3f907ee30cccd096572f713c3e2cc97b8b22f270c6829257322d3dae4e0875b0c7226247ef8f6b1e1e5764b2d50c3a32a5d9ad0fda1f2186231cd0d9210b20f10e4c83985123a63a447d19049055e0c24be89667806a466ad0dc9632e7948464e290c32422) (ReplayFast.packedGroup 6 0x262c861598ba7be65649ed5221937e6774910588d937e62344e086390eb6662c39193db22e26084c3384fd23124b74a9a88f9100e62c2cc5c9c10c72662ac46c9c10c721d6c2a6854727b6662e9ef8f19100e648ac48c9c10c721d6c4df923b2e265274c488907231215347d284fd1e321c8c9705891938218e43ad89bf24765c4c8c491b3312213f438f872328d13e5ea7f9a1b137e66f4ace899d06a65052b42d4ff112a26fc4e28449138666f4c665371a0be0bac9b859bd937e686c4e094ff0f8e1f14cde90e7327a3e82cdec9c529fe1f044e184490f8a1f1c4df9a1b0b12270444a878f247666f44e294ff2d0a1f047cb5685a32a5a12cded9bd118e0f9c20c998b0832231c4df87c11386112491d896312d625bcc4691c5118e27043b087c50f8e1624047854d0a8e4f6c7d08635210a6874966850d286a262c46387c1138645ac1269733027207cc0f8816508ea67fac46d0eb3119662ecc5886328361254c4a835307523e2c25590e92ba6577c4ce90e30ac622c445394cf23ce3fc47d0955b304566f64df90db3379556e31a99dd11f13e2e44a89bf0b12506c3c7886313821d843e287c722d618e4c9e8f7d27b64e7ca3488e71f16244cc46598b93821d843e287c7011e15342a393db1f4218d484292cd0a1a4e7cb7f8139049a5bac0b2953b2492420424a998b012e085caad92d8b11b22544df8589283627043b087c50f8e45ac31c993d27b63e841269469259a5ccc4c38139311a059435094b0a1b7125486d59bd8f8e66f4c9e93aaa1b70d4c86d59bd8f8a270431c993d27b60d4ccde51e3849a07cacc5c9c10c6a12543e089c3331645ac3ad9733049a3c649668353027251a40f88165131667fa7becf3f1e6a6564bb24f9793864814c2c919ab38761bcce159ad8ac60e72cdec9c122d666f43ad90fd1e32262ca34568588724a5a772c24d03824a5c0f9843b2f75662e3e289c133d245ac3ad863913124f6ccc55a1b938a53fc44a9a1b232a28bccab89c2b43753fc44a9a1b0f823b94bdc5a1b938a26fcbb3950307ce0fe41fb88c70872373c4e094ff112a1e3c91d89c3343625d4b4299ad0a9e59ac7cb89bf0a9e25d444a878f0f8a1f743ef8f7d11be186c8f14f978afa506cb2a92df11123e5c88288a706a6641c25581cf2fde574c188809b1f3e00d4187836f223a264c49f969b2b8d686e5ee954f267a40b45f78bf916ae40dc820986d186e4c8c6339a1b18964914cbd8fef1a0a270c92b932d07ce369c1fc83f71ad226fc44a8c292f7267142cc96570ed62db4cd0951133f66434b5a8d111a4a61acacd8bdd2a9e4cf48168bef17f22d5c81b904130da30dc9918c673436312c922997b1fde495c99683f907ee5ee4b2b99a133f66434b5a8d111a4a61acce2876b0b32070412683e71b4e231c4df89c1112a1e3c3e387c50fba1f5c3ef96db31f635248a681c1118e080424a824d2cb207e404781392836652a8a6d6db17ba553c5f78bf916ae40dc820986d334267ecc8689bf2a222db461491851b6a231c4e08c3d0c7267dc67c8d0d2e4e37ec4b1846d218e260cbdd81f321a25844047914d2a71566eacd88892caa4414ce984ab0382270431c820d1fc211dc4c199fd07293f8625590e4b2af5ee4cd1c5993345483e7d093ab0c36237acaad7b914066712c66c57d31993b668e289632c713b962cc99a3915e2222c83d9071316260c861c1c121c9641ebc48f711f49674e6a491851b6a2fbc4e08c3d0c7267dc67c8d0d2e4e37ec23884771306251cbab86f31fe25142c7dc8ab30b654e4cdc54ff938a53fcc7d99d3007a641c861843926e6668a76bc8af20e53ade7f18253048d668e166841b20be270ccd1899d204d668e01e8439334558869ed8fa10a321d6c7ef54ff938a565cc7d57fdaaea3e8ace9d8fb138a10e4c76803d320e430cce997fd08360b3416989c326e64b7482f8edb010207248288595115e409ca7f899d2c420c0c96999031d6e3b5c77289d0affb63ecc8390c3138a5d348bf97fd31f627146b4843924723b649fd83bd17ba674c5ac9037207e63b401e99072186373c228844d32aa2fbc9079185208261b4cab89c531f65d34c8390c3115645facabd7670b2a655c4ce8fe0affb22bc4e159d3b20e430c4e2889733a60b348bf88af1385674ec83858931f6430c4e293fb29fe674cbfe8439247200f412e957507f24c0cc3b9049233607248289440affb22bc4e159d3938a10e494b58658d5250c436a52718c2a4a42cebc9c10ec2429c31c8f1913061554a1a58fb938a63ec20d89bf320e1624ceb8741087249c444b95c1008261944ba8a3f118e48ec35498b926c149c64e298fb137e641c2c4889733ae5704020843925ba48ec4638a3f0e82106c93898650d52270c22889c10c72674ccde90e70a9e5ff41898311218645fc4418f8113362654b4d97131316669c76a8fa7327a3e8276ac3130622113420d83f90872466c82881c9239e640cb17848f03423b52ce9d9d32f7966f64b1973cb3af430cc8389bf112e675c457917eb3af26fc44b99070b12430cceb899d1105675e4e298fb230a641c86199d7138a270cc7d8a3f320e430ccde59d793862f745ab9037207e11445f7904130da26fc44b85890836270cceb8d491bf634144e1925719de2f74aa7933d205a30a461a93231862312c9229327265a))))) (q (q (q (ReplayFast.packedGroup 6 0x9b41235109ac4e4422b3ec433026e54c296ad2d5147e271296ad2d5320e129c41d883f21f94b56c83883b138d646ea36991b28de65c297ac9c520be5d9ac8dcc5f32364bd2cc1c9c31a0a495ccc159f796ae2fbc4e08c3d16da6684cfb56858ed643eac83d90713825a144e294ff138e4b544e3923b0c722624b3e975703861b1436187a1318e3e842cc824d24565b1c3b585610a2622ac2eb5685ad0a53fc4e35685ad0a641ca7f89c50892270c4df974d12c6261444b969f30f24d9c9438587218d5d368ca9502a5ab267435f898512c649eab42d90713825a144e389c50892270c96a98c72cf95a7e44b969f30f2161c9b55907a9fe271cc8386bf2a4d507e47d949d283e3e92c83d907138a26fcba694ff268a2714ba6923b29fe65629a2c897138e260c4e086392476258ca93970911825d5c0e198c71326265c47d8599049a48acb63876b2b3a4d14b0888890a1a229c92d869b220d65661269958b20f53fc4e399070d7e549ac83c9c504a6641c21c803d02c23b6caba8d692eea33bc633974d1b9e53fc4e38983138218e46da8df924762f74aa78bef17f230f499e902d2a4e461446081c30d5e631ca4e82432d8e30a405e94c91dd23acc97681372ab630d4820827f1b4e0b44991986d2432406c91c903d186250d422e83172bf2645ac83c253138a53fcba6923b32b322544e38983138218e44b195272e122304bab81c30d8a1b0cc638993132e23ec12191690b321dac44488a732b15d364e2974d0892270ca819195320e0b441698439007a556ac83c9bf112e6332aadd37323cf516cb7054cfabf24d42874c24d28b65b1a7c5c51b2c695d364e294ff0892270c4e3899d24ea26fcb6288cb11925764806974d232a409ac4ac433026e127c20352f598be51b4a8e92f4a8374dac81459ffabf23ebcc5252158aaa1bf2a1ac9c11f5e1a7c0d857539fc66842972c89731994b562cc80b7284963ae2a789bea41f1a7c92d59eb8ec267aac48c1d5312167ae4e187c10b2a22bcb1b851b33d550863ad86a928414f0645999d0b16362c49e0557d8ed648aaa14c9c3116650a2ac2c9c30f4622cca8f5755a4aa4d3acabd04526495d0e28d9192adfb1d8432e93db2dfa5d0ac51cefd3145482661e8b57206e41048ab9309137e4d3c904930cb43722bc3ae93a7138641b49d8850f20e553fe4e294ff112a686c22889c30f82655c4579754b16304ac0b58164b3c70704d08c0b7342153de1a99414a413521c90455378c724f6ca9b93ab1f425924948824d027210e40b2578d938627043b088af2f1966fe4e08761337d686eb429a1b29fe2254a7b89c30f82678c457917ea9ef2714a7f89c134365a14a7b98b0b0bb23c492d54f792ea22543c781bb29ee25d444a878f30ba5614bdc97c70b3202f405d88ab2c1a466c444894722f61f1c3e2957d241d61760dd985d07ee0fe4b7090e731d5617624a985d06b206ec96a92e521ce63aa972c1bb24565b841059466a9ef12ac87590db06a60fdc1fc96e121ce26742ca94f70a924b94ba98862a41f10ec90758eb912a63ac455916922fd62c6b429a1b29fe2254c58968534362714a1a99bd242950d68759684b163270c3e099e3115e45fa7cbd6b51a21511669294449f6f466c243521583760974bdc922b017a02ec8cd92150256519c04681ff03f5561644a899d2b09678e12999a3224d45c6133978aa84318b438194209fcf0fe48cd95e9a0a257a27bed19b242965961a98a2f04a645ec1fb83f9233a55fc7f4846f00624a84a6a957506420c74cb2539b8ac65e92b10d621138162460e9905ead0b2714b429a1b29fe62449cd841907ce0fe41fb88c7337a27043ad8639112a1e3c91d8595092a3df424a83e707f20fdc46389c10eb618e412e88950f1e1f1c3e2916b1fce45c27bed17f1106266c4ca8f7d132a266c24a83e707f20fdc46389c10eb618e412e878f12d64e2c45399e32c824b2c7db87331f2d678eb248fe69efb229c7be92cb32b25bfc47d8fdd131600c4aab4f7da71627043ad863904ba1e3cb249170a7374e6cc4894ff115e5d52cacd3cd220e143434d925aa2e345c42aa99591efa5d9479c8862a2e345c40188f9f1f52678c8738fa09fcf231c4ba886133c653848cd8fa11fce512a8b8c25d13823f740b096ff20a662b4c92939e9f6f27043ad86391df64f3447d898b1f6e00c47cf905103925a827dbc9c10eb618e412e8fdd02c2662c2f7870d0d3a3edc39192ccb317441c4e9890f11c54e2e4e0875b0cbe144c7ef588d84ba1f74bdd95b2a8974f6ca2559e39f52678c9ed8fa102724a42772d4bf2ee23e7a9cdc9c5138610e48bd5283933622c49415891b43653fc44a89c52f7202f405d989113821d948cd81c10c721e3c51797c722f610ec9cd89631182260c04690af092a3b9435786cf0df54e6e8cd84952c7162464e187c132ad5a164e2844929fe270c44a87c132ae22bcbaa521193824f6c908559d9df652ac45888a7279966f64b19a04b437686c4df94ff337a56744ce90eb2d093e5e4e086391e324b34d0a8fa4ad0b5a14d0d89bf29fe66f4ace89951336267444a917f0b1227044e2923b0eb618e47cb88c708326244452939b311a3bec1a99221226e23e44c588072716662ac48c9c51f2e106420d88c729fe2254d0d89bf0b1266f4ace9685133a26544cd89c33122) (ReplayFast.packedGroup 6 0xcf4b9c59d3a6f6062aca5d4bf1f3d5966310890723b550be135942eaf974f1cbe5514da9161a2a862c08f21896786ca799e0b1f75924ae5559b9e761782b51c6372d4543b69cf88e5301243b2922d4f923720c32845c9c70d6a2674845591781a20412a1ac4ad24c148e62ed91931ff95bd68c696f51f454bee0db92faa37b3e7c8de92faa837271c4b1941aadc71d14b715699938e1afcb4c59cd93a25ce412d81f69d533aa40f85765915e60447e358eb9f4641240258330b3ef18ec33c8feca78f089c1118fa2b34304fc1084f53838a4f127a3d47b32e13cb608692b0ab3b373c90d4f959ff63e92cb2c6f514ea1bdabadc1c923595c9e310890711c53d762b090630f3626244355021b0224f3c7d084f331e93b367638ecd20415bd604396f49ea33d447ae86f4ac4f12944e85947871e0e349444ffd9202240c7fe5883894a4982ce7d55d00aa175aa09c1c5039249caa22d4372d665112914c439245163b621a98eca90b40fccb8948530d964563ae8fd0a6c302dc9b0548788a244b2904c04b06725822921c9bf0b121d149d998db273d4d8613a96bab0cf49ec54a927cab83316c82257478e265d1cc0f575fb3366192a33c8fd14da23e2cc4d989138967964c499e4b2df5acccb754459a225112c57c6290c2a5c8accbcefd0c466192c13c9bf09fa179c96052d58bda0392a5cc75d297151a62b086f8b3136624a7f946925a954de3ae98b6a8d3106441f883b28294e167488fa2a48318dc92052d5a5aa4e14cc494ff1076112c22889c3247651a4a9b88c708360fdc1fc9826aa6f20ec41f9414a70b4b5422889c3331253fc4188d49107637ec544883d107235a42259385247651a46e79537332e0fdc1fc803d25ba05c4c575997a52e097480d937105a204acccb5537937e2d5c2c490372a6e2fc4cc39467118e62e4baf86a912ea1d042a795c130ce13f49b0575f9386231cc5c83f907ee51ec5ee8b57206e40fccb88c3d2ebe26fc2c491851b4e36d4614875d115e5444c8089c32486340c5ab9037207e65c461e954f267a30dc624946d205a4c8c8229325265a26fc5b698b72412521cb5a930f1a2233e4c8a5467a52e0bac16992dd02d6519c82f81c9282554de2289537138562be8ce96baaa6f05e4a9b5385b3120f9c24994ff107e20ec7ed9385039259e2ccbc25332ba07548ce9996b437270c3e086a9343566264e3883b138e260c91d94690d7e524a91dd23b138951a696a946908962712a34d46903824b5461e8db529fe461441f883b106237ec6a4990318ce51ec5ee9989207e65c4aa7933d186e3124a36997b315e41048ab975f321a5ad4ce78da7338a05c477481c131060934b63902d26464c944e28dcf328e11448e48439320a35a46818cf91a223434b13932930d65c9c68c963f05ea5d6a99bc1392a61651e4e28439328e4cdc0e981d520be4a5ac43cd2530d551a696a89c71076271422889c32722549c46094690d8a1b0c86398c70ed609d4c088599115e1454c43590596ae26fc5b699052a223d22c26c57f314d3d269a892552a95425e4e383e1094e425ac83d54b269a641a7a1d24319dd641e92a9350b22b3494c359914b10f621c95a8f252ae165661269958a8d353fca9381c324554b564e0892b25aa51a4c8386bb27163f2a96ad46903864b543b5922aa5ab641c96a9469138224ac31c8fdf1e32144c7e596e7138620ec4e397c7138a6554bdc85991e863d244188a89107e216c42b90c3282a613447096ef08324e7ccb293b5137e3e54ace52d5a8d2070c96a876b24554b56a3492d5320e2f74aa78bef17f2271454488391e5a20ec4e38f471f9665545b6902b208261b461e933d186e3124a36902d2646319ccbd93251e1a3c4c6fd88311a9220fc6e781c3138224ac6da918508723d4c92b981922f65f1c1fb83f91b4e55fc4df99a1278e5444baf8d05321a4cb4b5a8d1129d661ac6b497271a1a33dc67c8cef33ee30a4a5a98ea9ea720ec4e39955138218e492d883f138658dc7939887118e5052c43d6350aaa1ba4c5058eb937e070cc75854f2d8e621ca5786cb273e4ee2908c8c121a13b6e1f39418a8d32714a3489c125aa18e44958edb0eb6641c41e883927b64b3478c8fdf10762a2441f96210a32484421c93db125618e4463973302723d4cc5c9535203626fc2c4854d2f663d54bb254699386270496a892b1db6641c41d89c10c721d6c41e883927b63c644e39741118e51a44c599ccaecb3cc4bb2501b84ba56cac75c26104a663acc43596b938218e478c92ed8de64bb437d5219816e525a76dc9c5320e3b6c41f89c118ce4b5449586391b6a2f74aa78bef17f230f499e902d2f726554ce28b6d0ed650348158d49208261b461b8c492646646ccbd9325087220ec5448599243237ec92b98191b9e5f1cba08da707ee0fe46b49185233a26fccb59511278e5d7c682990d265a5ad46888d2530d65c9c6868cf719f233bccfb8c29274e52d4a0f898b218548664e099c50ed618e4caa89c30a365ee441f883b0b3222bc73c91931e465054463941f1316430a9e3c92b064622bcc65898b063e146c9e38394aab740940e981d525e943464c189c10c724344a898f1925db3ccca0f4edbb20e20ec4e35959826e05929a2d46326cf5474cb151099a22343488451d5938627043ad85950a364754c18978cad3f)) (q (ReplayFast.packedGroup 6 0x4a32d75c9c508960fbc94c5ae9938a0fcc8965ae7a7926372d72c9c10a36249c8425ae192466b82b5ec8af2d796b8e77c8ef502725c8ad70c8b521e96b7e0209060b5bb428c4e3546584ba5192b13c4a12c4d6b6e72d8e5506ae4204ae94f359e7e3cd437a5ad99e063c04d0b5ad78afa22ac87b57cf87f211e41fb97cf1076258c463973cb5ab3e8428993f8a287450c4e15aa39de26a8a7eccfd918064cf4aa78bdd142a3012983c9bf0afe030a922c2cd2489410e1b69042b11b1f64c4653cba2d24f2abaad755261968be7789a2ea6e328b49b85855b0aa26faaa4d549260d62ae3a098aab3c367844e359979e0a665ad18da3113893dae0e48f6aa753230c9d455ad918656b2a43d4871389442e2bd910aaf835f044e25229859a48a2969c4391389482690489c2a2e30f148b852838ec64a0a861d0c3138d439687289c6b40f1d74d035115938e4454969505d8cba41727cdc0891f356b4e1af81d501765102a70c85329c153d6a7a89c4a3ef0d748fb52fb87d64beaba3c7152e8d52fe16c94beb1a720dcc695a5db4ba3d1aa42d4852de56b4604595dab59f396472a9576b59b397c72d9576a97352e47d05acb807a4dcad64c2a307465b2ad63c03f254d6b168e28965011a567aba7c99d21465d3ad61c5cd304139be9458e6f25116b064e3898324196afe9cf8fa50f36571284fc53f213d6af648391bea3e3262c8f85abb88624a52d5ccfd52d95619ec3389c6b56f2444a5856afad5e271abcec9612f396ad64b5896f13a56acea5b8fa49f033e044e357a7a4626a4cbd35ab1b0ce271ad57d19534c157de4df89171ff657dcb9391bea0870aa41b5904311bd4576153915cb55b0fa4b3c5791a32a5e4494b5aaba32a606ad54c08d06f60dfcab68ecf2de96a9e09c861b03f16a96313861528956a8e31a9a2f11aa23ead50c4372d9167267a299c8ae2b04dc24f97153055689e1ef8fa3233e0a94c4a550596b226fc5b691572a0a300c602947d344e66928e5c5130b22472ad4fc6b512ca4a12d4ec041060d55ae151956b1da25b2a9bcc2a726f16a6e14f837aae2f04e4b8b5a99809641e2a5ad4b51f495c1e14d9706a94f0a7ca535a97a8b648aad4ac4392bd96a4e9188e6d1fd96a462ca9a8f915e3f1ad46c08b35170e9c1bf55f1810657c2d44c5990b1253cacaec43932b96a1e882926e9ceb270c0258e75251d545e4e3899d2d33211cb4c8a932a2d6a169b589c6a4fb258c93e543d9fc6595ca1e5a83938a0fe49175a81938a10c41f39296b4ff0d5c41d96caad135a247cf5a7d81060e0274ac99d1d2969ee3ae8923250569e62bd9a7909e6484ad3cda4930222144c7a5a77878200e4bcd5a758c4a259447257f788625fdad39d195059a63344e15a71a0925f2cd37c08b327169b6a2386a9274941f630c907cb4d70d4414f8380b4d3471424a9284b4cf06d412691b0b4cb394c726905109560e52d31c33b105e270ad30c9c508764a5ad2fd10511096976cb8926b2de5696e1fb83f908f255faacac3c12b295b7e127849503825b7ad2cc1c1092a55b2ad6c7852b59538636294e0b4af26fc44e94b4b4ab3fc43d18398b4a7271c357898320e169464939756a0bb1b1c82e5a4f937e00e408492a4b25b64b4cfd5a4daa3a55dad25c08f011a4252d24d811204d691e151830eab571ad4ad559a1842a6682d22ce9f1d4a42f2d21c049214169067389080a2db39ec8b65953842a085cca9834306963e8ad1fc0852bb5605621c8e551cae6052d1ec3c32102576c1c1808b2bb968ee046959f3295478e09c91e2b4735dc4ca55a3784ba5b7ab60c6252d8168d68378fa121464bda74ac83b24e93a367468e94b29749ccca554f588a20b34a7a5a338ebe41dad18c44b29e968be31a944aaacf0a8cbf556bd8f825af2901c4ab24054f969f295672ae147de1fb91f6b4574674d155a299f3e424cb3855dbabb60df274ace952bb668a27a3d31913822fc45fc8f46b45b30c4625946cb457094c11f582d937e094cc16562b924e58aa832c9bf0a9e225c8325a299d2a3a341be5a278d26066c4e053cb9f4253049e54f9b874e025408392d8a0231d942be851b2c6962be77898aeb28704e4130803f0cd6057a983d03726322fe4cb88c33260e64b4986527d938e267441d927ca06313fc48b8672b4171acc91351eda73e3ff428785daa02b271422399ef885a4a4a9a3c44725255d569859754accb22cc2ab886aacb70344069815ea37b49a48de509f8aa6489a947c9c3251e28bc84f53a98f3e4ea27b5ce4920965f4604292acaaf7271c35f957aad5f1afc940520783861ad48125975938e2604bbb5217a102574281ac1bf2a2951c60e19514b1f30e6c88292c6b0a7260c2aa86feaa0f093c0da9506ae0726fc046825d2e0557663e495d8a61b40dc98c8bf932e241048ab99fb18524c2c9869853269d4d5e21c94deb1375b34cd259938b2a6762c3bc2cd30ed4aa604092a8ae9f434c9d1510b8ec2502aadbd5b71f3d680e4189a029d933b2488555b7b29e579cc844ec99d924a22cfbc76b33ed688605a92a0a6bf021c9af597f8f4221aacecc75d33b15fc63c697f09dab1d7435f96e2b34f46fcb264f81a1a649f29fad3f525e161de22897c0b37b20eccde5303a2364cc2cfec5472c993f868b48882af970ccc19c97caa90f0fe4a435739a31a) (q (ReplayFast.packedGroup 6 0x682e4ce89bf341658f2cacdb4d147a0f9c463823904626444cac81371d0639f4a9d81fd03e63aac845915da102576ad61cfa91cfa608c3a081f2b41726fc3a0899d10a61514d059ac324dd60fe4e090813526011c22796d321796d36a4a9b4d059a2712da6c9c3369a52548ca8597133a22bcd489027110a0d5c1e1983f138a417c73e915ca71b4e349c0908100764fb2c1fc9c3115e165ca4a9195369a267481388511cce08e41188fab2a7a2714c1f9b492a7a4f3cb25583fb07e6d1c7298e4f248e04b4b19816b245d6d1e0209b46b69f4f3cd3c5b4d847258e424989c6af1b270c4e0851b2f1959ceb3989c0b043152cc105b4ba4764a62ce3d9c7138d6d2639f92252ed96d1ed6a89c0a0cf12448335b45826a101aa08c84f28216d0e7528e9f36196156d6f9854b6830104336815eb53327040c89a98a1731f0485c58e1b1c23e8abc7c29d2f1d589601d9624acef59dc4e25b3f89220a9c4848406b67b48ec8965b3b859a5d72c23cbf1138226fc5ab9511308d6ce61f794deb66f1d842ca8f8ab66b03ccb76581788720b34c0b5a8b81126a2ad99cfa326f600dcaf75043a326176c7928fa4b66320ec4a58941129a2a3c1ab9a69011a0dfca1c885310a2252c49d9b3120860e941d09b3327b627049c0995cb667070412e82a9011a252c4a08a8f129a69a449d83572456696c24384a536664a5c75c9acb2afd6cce8cc843b1d625eec0fe504385520e941d093cf285a27040e0824f047a090c05e80bb04ee09ac8cd8fd521324a64214843b2d82410ad98d171086e2712d97d42d24c96cb668c8d1b05ba0d3c840983ab6570aa4153939f365323044705b27859a6c8c4e15b2590a621449e7577b859a5dead91d195204d4ae621c818d25b95ab641d96ac9f0f4b1c7c392b8b22310e4934813732216c86a60916911096a861e29aa0b63f22ccc8a5067894e419a88bc4a7222d6c767d08139118a512aa52c2d329496c6e37d8f330de56c662ca88af232543d649290f4a0b72704286869120b56c5e4e29273281d5666acc89c2b62b1564437886ab0af270c9d393f72296615ad0dda1b0eba4fdad89c9c524e644b2d88c9890f4623d2d87c0bd006659c2d86c9c1246227bc85e58978ac222ac3ae85950bb951f6a3e98972aed592e35f964ab617095c7df5b099f421e74bee57e7937e041cbf35b0787460e62a6fc43929bd6c1621d917ab607262c4c29114b6035874ad65afd9f4a50c438981c1341145864e090cf0ab2262431c946b1e323e949cf879b11fd537e16694dea2e72624cb55445a08a5112ba4d73f1f413a76a2d9ac51f3d602eab6980a9d030234d2c54cb894e0d4ca65526787aa499acc0c24d33014266223844f13a15cc64129072b0c718e48a657519b9e6baca1b5a41b4820dfa923cf9f24d2491ad4ec983250951664e1882528b13c46278850b20455d2e42388a90f965d2c44488c11e2226744e287cb0f4622a4d4e8f0d2ea2618c3e597311e222674d4e8f0d138a5d4484c83c31f4e0b3419d974131fa3af48745863a58e48ec493922f138209d4a5480bf30c6417c74d80f91fd9618e91d99f2b3f767ec4b29a52a13327143d188a9104241cc91d82cd33e55d46ba888a90f465d2cd4e8f0d1e2227144ce87cb1f4e50944e093ff1fd64a4c1689a96aea310e44e25a9d938a0f0cba597310f961e8c4549a9d2ea25d2c454909930c63a0478889c5133a5d445169863253242647d380bf1f9e0934b634e818a2a3fac78889c5059a1f2cac2899d145a4a647d38e811d363fb47278e9d1d36584cd4993072e92403a740cf11133a271482f8e81049a090ad4ec9c10a32249c96382cd08726a72c6fc13930653fae3b585610bad6bfe3e584f32bfe610c8115863938a5d4416687cb0f4648ecc315099938a5d4416687cb0f464264788899d138a5d441668993132e5d2c3e587a311522604a54851530c6408c95c9571123a3e0c2d59aff137d4266917923b30c55d464e287cb0f4622a428a93ff33e53c46ba58ef11dde569ad4ed2c71042408c19d9a9cb5f3070cd7c574b9de63bc4a605731ae625d2c7888927138209d44239751137e02dc87d4f119e22211cba889bf2e625d2c05b9099016e52a284cc9c10a324f7c3b590fa9e9718ec31c95e09e23211c45489c52e625d2cba889bf016e1f2c3d189811e223c34b9d88210fc21f947a587a3258e4264a5489c09e973d2c05b855910d63cfc7f5824f047d3d2e4608f4b20d9426631c909928316bee05b9024aea322742c3973aae635d2c3e587a3115226044238fa71de63bbc778973129824444ba88515132e264c4df8891138a6becc6f923b124e24744e0917322c20c6c16b9afd0ac221ac2eb876b0eb267dcb0989d303863e3437b5161a57241b48b081b52919637e28a87a330c620843f087e520da27143d1898111823d2ca0c83df31be4262aa3d5472242357a8b0c63122c145ce48e923b11522604a96917335ff15842eb876b0eb2584c4e981c308f225748385161a2c215842eb86f70ed6070cb095afda8ba52327a5c90711fe3d2c4715afbacca155c79e85deb5f311e494059df812e677ad7bd23b2529684e4e39a13239d6bd611c823103ed6bce06480cd06f56bc682f9a80a63f271c1f3931eb5df262c2538637226d6bb64c584a72ead5ae612696b8a51b22844b789130e92) (ReplayFast.packedGroup 6 0x26fc44e9095279e1d1487c86191e6e49c4c138f94b5b7025cd6d5b75938a114416697c09ce70b34be44f0f938a27044e18451059a67cac21c451059a5f02933c99d2af667b476a865b21454e864e280c12b4e02fc9d0898b2d2a499cc218f0eae9f26749098ef72e9d3c3e4e2863934a2270c75fc2cd33e5610e4c5923b0c725d5a933c9c50182569c05f919b118e165c05b89bf1382499cad380bf046e610c76199f2a4cf11444e189c7133a4024abd56c9877e5b22c21ce9b01f23fb29d0c9c52b4e4e8491d9843247602dc4df80c1017e466c4e3899d118e6d6c11c82370462249c88692671d7e595c74b8e9b1fda260c35f91f901e603dc942972f1d964714daa58439386271416699f2a743165c4e280c12b4e02fc8cd89c7133a5a5446382372742610cabd53a1933a221c4428853274258ec31b8f0ea743260cbab526793826d6c11b9267017e6dcc7f690791d423a6c761965727423b1497153a1874a0e8c1d083a727425b4c8b6908123720efc7398306b6e703cc07b97a4b08702dc4df8597138a0304ad380bf2336271cb4a823710f6610c31d89832ead610e4c197570c7258ec4e089c3258e4024c2156539076594adb6c8c72476103447e5445918e18ec20888f6b01752ac7fed39f28cd3e767ce85ef1ff95c664638471353e023411c82312e325cbcc0581f31d7a3a5c8ce583ba1020a8cca05645879e2742771c75d0bb56dbe16689c4ac3f129cb0f5b67a22e271aad3d7412b4e2704db391952a3d6d9e94b8439138943ce483862f21e5569ead389c508a248bacf3d39f1ffa679aa7bd4f7138d4e3e159938eb6cb260c3ae9b6111fd569ead389bf30726d34db288c1133a270c11c8597046248bcdb383c136de6dc40468ee3355e1f2c3e490d32c8a569c4df983936ca48bc31b9b70ac8b428c9409ab111de4714bb5943902725912c07d80f307567ee4608df933f65112771c597138a569c4df983936ca48bcdb389c30176023411b9b710c760f04227899d2a3e4ffc8ba88812aba6da41ab90bd1f56467482f9a9b34d64a5c77196d2b6e348ec4c19756b6df569c4df983936ca48bc91d88c1133a08e41a99b6f0b2e2714ad389bf016e6d949179b6706a60f04227899d138608dc31d9b7106a60f047d59b5323396dc6db49175232a4a5c21a808d36e2557428d90bd2da66db2db8db6b13856dbea6b975735da250c9ca8486b6db12541bf5b6b8eba60c2db4d213302214549ff5b67933a6aac7e35b658472271c24a9638b6c745d4d1a5b61920a241cc5b51779182404aad3c9c5138608e42cb95a7133a48bc8049aab1101569e4e384952c714026225923b13065d5c31b88c128ce68cc4ce86bf214640243e5875128022212804c99d2146214c42887cb27fe2214ce4889320115cc62879730abaf270c77f850f20864adabbbc99d2da15bf645589c10ec2270cac28f8b0a361f2c3e4855d2dfa6b947d057ed8f8e53327b8c79b1ee25fb47fb5009b3ba1cda753cea71d560592d81d55d21222712c10c741304144568d8981588726054cb48fa2a5b3211c4259414b6b76d6c11c92d9222a6c0c4e1900936b544564e384a722295cee44e973ab6074b64dad89c5089248badaddb5b04724b644609115138e28dca0a587ba476114447a89c10f364f6cc3d563b8c7258ec7a55b5ba5b26d6cb15974113856d6edad823925b26c0cbbb859713822714917923b08a2270c4549a010c6e0d4ca0a899d108e66f4aeb95a72bca4714b0d8487011e0e2c8bb5ab38ac21d74d594f1b9e364aea804c597133a5d348045b5f9182667adaecfa52862156437f5ab3b12e22ac79d9ab2b6b74b6411c86bf138e1254b1c54618eba1584a305b5982324aaadabc9c709524452ce8c49d2cdd49c63159270a783616c4e05699a4765d5ad80cfa122d26c0296cd2d9138a5a641fb83f9233a26fc2cb8237118e4f041f788ab138a1d742b08989322a52acce894b724766d449cf863b226e270c16697c8ad33271c4ce9698b6ab58b4bd381f8ad335a644e352d9938a030405f919b138e2674b4c59219cbe396c098937b32413a36748808b1d1a4b62da9c08d092a6a6a9e0d3c113826d4c39790eb28194f064ce9b53938a6d4c4e088c70b2e4f044e289c136aa030405f919b2d316d564e2859725de2604da988c70ec222acb4c83f707f246744df98a3282e4e7cae287a30f36270c7d2862f2e2667ca9e0c9c707ee0fe48ce9657137e1d849e089c3059a686491d99f2a783249c9e05b5387de271c4ce9698b6a3557491d867d1fd96d1e4738a6911c55a8e4428a8d110556a68ca98112b525f2291bc4512abd6d2674b8ec3233a3af418253ed8ec2628abccc97530125e648ed5ac386660ce4b7b5959a8f64c32da6db4d32b20f9c4e25911826e54eacacd9590d7e271a733c98b2e313b0e7618e671f3d60f609b983ca71b10fc9c65959b69a27141f483eb233a26fc24f83e7138e267411c823132b227141f389c7133a165c888889d13864594bbd89c12216644409b9ac2b2b3656488589c127da27141f389c72ef6270c153899d07d628f44639b49138a5dec4e18fa91d0639f491b90bb2d466042da4d26920be3e9c73083052f5a5a8c85153eda7da39f420181f2a7db0a9c4e283e7138e267488589c12ef6270c1f58a3d24d2417c73083052f5a214c42893cf1da9)))) (q (q (ReplayFast.packedGroup 6 0x2704db28ff136b608e411b823135ea02ec05e919b21b56bd6d4f90712e5e46c48e2808d35426bd4b058203040a084c1039a552f4a3b4c840909935254b4e91792f525a662c2da4db49137e02ec05e89c5138e466ca7b5b49b69227144e39117018202fc8cd9414a22f445cdb45b718a9e172288bd11736ca08e42cb8a7f36e2231cc235b71b6925052c23c75d3196262c8725b4986a6271abc9d0812f265e6a88bc239138a271c1a99116ab27270422584af29e242449c0955d33613c3e4ce85971daa196432d96e927431ffcdb555a78a8a5382bd0c04b03156d964e2843936c967ee4e38da71866609499399fb265a5e82db2db65138a02f4ad380bb2336271cc1c93a11e1e1d8446382390b2e08c4ac99b49308e19541e09b711d2e4dcc949923b21e6575c2288445089a675c04696c903f665a4b9c958cabaf270caeb97a6b6e36d944e280bd2b4e02ec8cd89c71e1e60e476192930c726dc2ac6d58d23194dce8ca82cd2a3d611e05d9acb233a3b0c75e9596b69302f405d919b138e5584bba83c1007a6d22ac9db65138a02f4ad380bb2336271c4ce8f0f21ea1d844639b4d0b2e564c937885327b6611c9b990e70d6a6c847d0900520ea224444d97ed32861ce43f5998aa6e72714db280bd2b4e02ec8cd89c70b2e2674937808d1e1e564c42993db047208c49b98037019a00fcbf690d321463eac31a9ae3233a66d40fd8ebd301d4dce9ed8761138a3f749b9905d1d863e848b492930a26547c91d84510c7245f2c23d4dd21a641f48515b65937e4e842cb95a7118e3c3c4e29b65308e0fbc3b095391f7a4e7cab7528d932a4a32ab7c63911f248ec4e189c5059a5f22739ce7313893ef64df87610b2e52aac23c5972b4e4e8478789bf0ec254e446398473016271c4c18f0f14d6611c2cb95a7274226fc3b09539118e23dca55939ea9630bccb655847a7423c3c2cb95a7138a26fcdb289c3059a540ab4ed39f11fd6d963b09539118e249cbd383ef0c726d944e357a78a36464c9cf89270c7223e2787d3a1138a569c46382390b2e3c3c4e383f907ee46744df9b692f4e225cb4e89c52b4e3c3c4e383f907ee46744df97a7112e165c11b93a136d20fbc4e088c70e521c9c4ca899b276a47b4c23898b226e23f4a228631123a6d44a5695710bae52c436f896b1f79611e787823921c95a76b4e91f31f9626fc4e390e535de1d74db051839dfa460ac9ec83d32795e9e78789c736b60d4c1188597046e08e4da68d492b4e4e844e283f907ee4674db489bf07de270446397a7138a271c1a989bf1ad22704c238cef2ade1cbc39993dd2bee10e4c909399092a4204aed91fd03da057ac23cb6d20564c6499e902d1e8e30dc9919847186660948ef9045264a448469c8dfb1382373c6d396b3286e271422882cd08724a4aa1bcd031a224ca488d9331267250dcb3a8d611aa261bc6928d191a365d8441490eb1dc55e9e861849513161d74db098cb226e6db4a2286311fda6d44a9b8e652ae2175c7da919b0bda158c73e8e8d2f4e6bd2afbc9bf0e82189484a89172bee15143c290f91f413b8e3ae86a9218663964c599a8a7ff52c4ab851df986643ac8ef5b699382270cc21d843138965665f889c117ba6562c10d1bf30413cde48e94b09e1f27049d089c52b4e08e411b82311e1e3cdc05e80bb23366da49ff98e5011a0f042cb8ee3138a3a5cad98e9b30663eac4ce88c730ce3bbc3e5865b35fe5d94ad2902306ae00fc9559ac9022a5e9cd2981fab1cb3c3c79b89c5017a569c05d919b133a231c2cb919d1d8a3af4c728ef11dde1f2cbb28885078642c44c193938d7e4a12d91c98323f1639679b95a70176467476289c5017a466c463899d1f5a434cb5683c1011a6a6c8e29572a1634714046837aa7ff271405e95a70176466c4ce88c70472165c118923b0832106c22893ff21621f2c3e4986721a64674b568ec51d7a63941e09a9b238a55cadb4c9c51e6e02f4ad380bb23363c3c4ce89c1047208dc2cb82312aba1454db48f0f0a2a271479b80bd2b4e02ec8cd899d13823a6c8ce8ec31f5a434cb569b22b6d35784da88fed0832106cdb490b90f824e4adb4d867233a3eb4db490d32d59619e4ce8fab1d2e484c85198330d92619adb4c3c1118e3b1475e98e535364714ab953938fce4aead91c63b138a6c8c1e08fad21a63b144ce808d226a6a6c8519392b64765740b599f29e6f4e847878f37137e2714ad39b232476231c2cb8a3f20256c8e4ce9b232f8143fe87f89d312ba256a79bcf371e1e26fc2cb899d2ca64e84d7089c1138a569c463823706ae214c4289b691ad26d346d39b5b1a92165c4ce89bf2ca6448469c93a116da40ac98c933d1e8e30dcc238c33304a40b49918f0f221a33bc9938b5724e22f745f889c128f664d4c9690452d663cdc6818d112652446c9989339138a10e4d708dcf2b4e231c11b8fab0d8e6cb478789bf138227142cb9008b65b4a4c8ca8ec3110a39f41e1889f11266cb4aae96b11f0e500487f89d312ba4a141f79138b65b0d5c8908d391ad227047f68ea120f21044d9693811f2a67eadb4d21330226da47d3851523e65ac47c3889f1126500487f89d3288a25747f69a9324623b8c80793810b56407cc7a80c50e564c1c9428e7d1f2b11b4aed527190a2214c4df899d279e3b5279bc9c1138a114416697c0a1f3) (q (ReplayFast.packedGroup 6 0x3c9e8ba907327b63c9c3455b73b6ca6dcc4e1879f1d866d2435f89831182270411c8231138a60e44df90131d7a2674d7a80c1017e595c8cd8fab20e26a7c8e29266b5eb6d244e29839137e6dcc4e1899d20266d9453f879935ea1afc4c188c113823fc42cb82312a6e45dc787875d1f6642941f7840f24da5cbcc255013b69226744e29839137e6d94db989c30f3e29fc7619b49130623044e082390b2e08c414f922f0896404cb2b8fab2b06569496991c512ca24ec93352d38b2e6dcc4e18ec336922714c1c89bf053e6d34db28a7f11822704917844b2026595c7d5823913061e7cac19811110a0aa4d1a80bf34661afc11892d30e8a56ec32d94010ea21cdaac1cfab1d2a1afc777885322764834443895b31420d4c8e28faf2b0668f2c1cdb6536e6270c3cf8a7f0f323b0cda49af50d7e260c4608597016e60e44ce9a7933f63bd49d09174b3f71d744e198b523c262842879043355641cadb9d843138169e675e80bd017669e48cd9284a1e30d5c1a99836a1df43bc2ad90f09d8727144e08ec33086270a761db650f323b0ccf68fab36e626fcda489c10b2e08c474a899d24da67ec8ca905f110a3a0c73e80bf07860e049df9536b3f76d3476199ed13826d24db989bf221a610c6819b5b1d2a448421c8d3919de26746b48dcf36ca29fc5ab9037330e3bc45f88fd9205a3d1c61b9323130623046a482390b2e08c494b950322ee62d406080bf233647fcd4f99fb238a61448fd5b4fa79e3b52761c9c11d866d24da78965238a66f44ce9b73137e1afc4e09b650472165c118879f138a499c49d97ad2b4a50e404790ee9d87610c4e15267b37a267435f89831182499c906972f24da6144d1e91f2b69f6dcc4df89c1369e610c4e15b4f8b2e6d244ce89830d7e23044ad885306ae6d947b4928513823fc4dad8239046e08c453f89c5369e49b476180f901ea03f41ce908127026914b194ec3a2ee0fbcb0f5b73b69202f405d99bd36e63b0cd7a80b70eba6d24cde899d30721afc4c188c136ca165c3cc8a7f0f3e62d49d089c522ea220444296e923c20d5c1e185151f4a42c4ab892851e3a6cc4c7a5b7393860f04c2789c513061afc4ce88c1250a27048cd92289d876bd4da480b70eba60e405d80bd0d7e260c4609b651fe2165c7d58637233a6c6c1a88ec336e63eac8ce9af5369266f4dad835136ca3fc476192bf0d7e1d744c186370de6158ccf68ef1133a23044e08239046e08c4a739a992e320e649c09081368660cc0b391ff08da6bcadb9c9c3138a6dccb44896120e13b0ed7a9b491f56260c05b875d0d7e18dcd8d899d307202ec4e08597232a3b0c44283c31f8e3eac44d9b73362e270a7e3d3fb13896dce3ae9a3323da44e2d7adb4936ca165c1189af536e61e7c4e2899d1f8e434c8ca8881110a0d5c1e19b632aa66d244ce90d3232a6bd4db29b730f3e45d49e78745369e165c363875d0e6d554e4df80bb011a0e04aa98fab20bd554e4df8597133a465444283c322ea4f3cb7498f52aa600fc955955120be3a4c8d0873f33b16d8ed7a99ed36926dccdb19af521a66d943cf919522ea6d3adb1d0d31d720aa42cb9b49133a465444283c311020d5cd7a9b6536e61e7c8ba93cf369a23044e28799138208e411889bf016e02348ce8fab31ea6d8c78884f11e021884b939b2b087647144b2971f34f24a647df960b0742113c22399cca1a76dccd7a9b49133a2304db289c50f3e1e6411c859721a623c44768907226a3edcd7a9b4936ca434c478913511da3f1c4ce9b730f3e230411c85972e9e434cd499766ae9f6d3c77786c910a65d3cbd6895b250247141a984872162570a7dbc9bf017a02dc05d8fb71e2326749e7921330223c4428a8fa50eba464a7dbceef0d92214cba7895b250247141a98fb6aec75d8ca3e5a93b6926dccdb29af511e244d4476899d11821e7cd499b4936e60a8c14f9af536ca27144e08ff136b608e411b8231238a2594787965702823a5cdaa976b03f210641b3836d04260864b64937f2fdd6a4eda786c910a6256ada7c99d369d4dfe1e69098a1a76d244609af5133a3f1c86986bf07823e044c19a68b4f308e4118919d1d2e60ca869d0d336926bd442999ed36926dcc4df9af536ca1e7c9e7899d34f1434e7e39b7335ea6d244ce88c136ca1e7c2cb97ad11021f2c86993951f026aacae1db49133a26fc460957b36926bd4db29b73138a0fe41fb96571e1d3e06da6823904620234a1c82a9053e56ec8ce983302723a5cd3088e29f8f6dccd7a9b4d369226744609b65138a1e7c4e08ff10472165c4b196531f8e20ec4df91950f9602f405d90d31f02256c8cd88ed252e570cbb482a902724dfc82896889da7466c86d51f986a61254aed5b7393862704c3b89c4b5eb2704d7a9b4911826dccdad899d36ca08c44e291f91da60d5cabd4ed39fe203f4bf751f9a4da2304840898323f2699a936c19100764722db9daf513826d947f89b5b046e08c4255835325c66dcc1d19381074e49b47d1803b23922712d7adaf51382610c4e151839df6460ad7adb6514fe6d244608ff136b608dc2cb899d138a6bd44df8ed33526260c35f90130eba5cbcac95a93938a29fc46083ef20253b4ed7a89bf138a6d9453f89c1369223042cb922f0896404ad7adaf513894fee05d919d20be0a7c9fd5af5b6921afc4c1899d1182) (ReplayFast.packedGroup 6 0x56267948983046208dc83e95892476231c4ce9a9d2b126ca44e29b65220a11c47948983133a08c411b907d36b643c4ac4923b0c725d5c7f88e892f0620244638597145e10641fc83f7233646747308e65137e4284b3f9972b653270422889c4b53b6a74abd885310a2271422889c135464e2c9065477859a4822995c73d0e92274ad4ed07d353956264e282cd08724a4a7abdb4d0f1e239cc049b650b2e46744df8f57114e22c4cee5b6f90a2608abf0d7e113893d5e4df88a10f1e4ed4c138f571f493ca64e28f2936de11248964f29b6b60ae4db29105081e5e0c79488af36c93ca679489c4aeb3270c3d189272eb13ae646095aa9d833b0475c9588af170954220978aa70f0d6c9c34f5387ea3d4aaf8c3531f3e3f8caf85329a6524cacc148d10ad1f22742c4899d22ca458cb4751cb93164bb29d0c9c30a36249c32e91dd27b55c8e14d9216a3bb270c457879f30224b1a7acc7650c721bccd8d85d30baa3f7c34598af35563d644e196372a3e1e648ee56e7924e5b9ac57c9c508a26c4ad32c3d1013a0accd324f73a06e4102a09d413228d400e2b088b30bc53b0e4e2843935d546c63a0854f12ea665a7b3c9c508724a52b88c107012a0412d58d9e52c393fe62b08ff8a1ff3f2ca7f52179cbe396490b5aaf8f162414da35b27832a1a2ad6ac1db03c2057acc8d99113853e065fc9970b60f06540b34ec79d8e6c1ac27cfd52ba167f64df88970b0667f2c6fd0370afa2d62d52cef11dea3be43639aa4af2f02340fb9a092f2d48e64609974a7e31d6c9f8561785a6585a7adc083255960de4c5835708e660dac1dce5f1cb260ea799cf331e7643da7a6cf4d1eb644dac62d8c5137d440e4df91bf22054896134827313a143d681b911116b141f60e186bf04855ab61e096ac9e1748eccf957dd8f261e0cbee5879912e61e27decc4918bd5cd631697349fa31d947e84f2993860fccb4a92731cca3ffadb2c9c536e66d944e38f2907f20fdcb2b919d1f7a6d94785898b21853c2edb289c71e520fe41fb965707de6dcc31c88c7233a26fc2cb87612a724e7c47d923b226e39cc4e14f29b6ca53da8a6c65522995c16317891f0d2e1a2adb2c6bf36ca5c147b48597133a3ca44df9b4d36e602dc78583c10ec21954802874720fa43d446082390462214c41d90a30a26489491c98df11820aa4c2794e513064a12c6fd5bb31be47143388f81232a6b52b82c597133a3ca44df9b6536e602dc78583c10ec219548028747138a43d446080bb017a2204443970511e223b4cf392813636466c86d5705933a401439d8747369a230411c82312e0a27144ce9b27118202ec05e8911355e43fc8cd888f356247147c05705b1be0aa4adc96ad92c6613ac6fc8e331be239a785cf0b138a3ca44df80bb017a267411883c12b66657401e8439059a5d04752919b1d2e5ab48ce8ec51d7a580cb8290489e173ca44df9b73016e1d84db2859713863e2c3cf8f0b0ab64f6a785c9c31e5226fc05b89c536ca6dcc3b087990b2e3e2c73c8f31124e146ccae98ad0c721a2a794c9c536e66d94da68239046e165c1188f291e161d84a9c899d0d7e59fca5584392e223d9c35f9711133a59fc21c876129563c2ca9c8f6910a6608c9ed874123623b0c43d900302723dcc9ed86bf0ec218b4c5797232742472ca8199f3252e270c378923b118e610ca3b4f739f4a3ed47b68f73365200ec8e48e7b2bda5ffcd90936b24c96ca6b7b91c536513b0e4ce967f2ca6214c35f8f6930461d048d883570872221476183c32a766b24bf94f679102221c7b394df21de608c3a090cd0b5e400c37795710272144ca2554df918e4a5a801d1b127b610e435f87612c6654ecbf98e5d1f6a49247d298af274267cc80189c2ae231d844ce9195059a6c9c8ba888513863da473c85af30453c2e3b09539133a1afca5584391e16681ca0f865f0cba428cd934f0b933a59fc21c876129561afca9c8f0b283e26748ca8ec3364d3c2eb6c84392a761afc3b097472a253b0e09c899d0d7e1d847b4885327b6608c76185b70b52221473c95711e16270caae90a32e226b8a761dad511964992a0fd50333e64a5c91d88c7130618e4a0f4e6787960e84bf74f29817e03042cb899d36e66d947f89b5b047208c435f875b2cfe3ca44e183d1118256c44c197a51cce3b0ca6f88c1133a1afcdad9b651fe2165c79489c307a26dccad897a51cce260c3ad823904625ffc44e926f2d7e428c442916510a60e747d5865d345e4c048ca83a32cae478cd53836d040e47dca899071303e6d24d514ec3b02e43c41ce90813156614439b95ab1ed23b0ada4d23b1cdd537e79489c3017e0304b4a94de9e532674db985972cfe10e43ad86bf017e030405b965336ca08e411888c1130618e4493879f1e523eccc5a96952e9a558cd3491752cae6d249ed93c523b13ca63cf87991e521e7c3cc89270c72260c460899d2cfe10e43ad86bf2ca63b0c39b874134ce69a4da4868b1fbe065479391c92c663e94020813922764174c0893f89e53249c31c89830eb61afc8539b1b1f4a14447938fdf1e46496c39293db1e3e3ca48305b498f3e267428c87ff22ea22044429b1d06ae54ecd1e4ec3933a4f6c32f865d22ea48348ca919b2ecd3c9e28889270c72260c460875b0d7e2674c218f270f965d34d55919b20e24a04d6088533545))) (q (ReplayFast.packedGroup 6 0x51bc81b8b57222200f42de910f0f96465445785a520562db413089c508723db428d88af34c93db6cb18107243240341e0965306ae428c1829a8b1f560dcc7b6541f887265c45fc8bef02c205e49495219938a10e481b8b5720562db4130899d016e4864bdf91270ed6507a887d10f31996c76cee94852a9e3c8481c9b1d17de2fe4cb889c53472563ca9289c3115e146c81b8b570b7a40ac5b69195319a0d5c8bc9963145a0b4cd6595b6aa4b270c457851b206e2d5c2d29a65265e271421c92972526231c1f7923b317145e681b8b570b4a69963b293e0ab1f271416889c5087227141fb9296b47368e416689c4b47340ac5b683d1180a300c0d79845359a6b3c4e29a39089a563c1ae83f734ca0acc8fb87650c725efc94b9179086e5492d1cda39138a0fdc8965a39a0562db44e2903716ae44b41fc9a38a2f30e74971856313161bcaac7d03716ae27148158b6d297e563c3a080b71fc64092ac7c9c5297e5dc4ca7849534756c764e2902b16da6c74ac789c5363a0fdc1ae8e531f5a40ac5b6903716ae45e4d5593f8ab1f270c1e88055056611447acc2d725114fe63b0851b206e2d5c2d885a5115e178c8158b6d2ee216e42de98cd21763cac4a287230e3e4fe49f390fd131618dc4938f590df56c7681b8b5720562db48bc9771138a6c7481b8b5720562db48bc87412ee2271413094bf3472653c8cd812b313a05b40b380d5092a563ad8edb1d087240dc5ab902b16da4654b219826b63b270c49387610a3616c42d288af0bc616e42de8261319a42eca8f8f2b1ed21c8c38f93f920463eac31a8f9f0d166c740189b06b04f6b2c7cf50858a3622bc9f05a079cb2559a7b6c0e5053e579aceed9dd1eda5214d039485206e2d5c815908516d967767909038b40f211c4e3903716ae40ac5b687212fca50327b6d4851e4240e481b8b570b7a1694455888720562db484290e30e3e43aca065085a43209c4bdf940c9e43521481b8b5720562db4aa78745016e52a49a6c9c117de49ac7c05407b45a65ea9a7d46d189249e461e5a9d937e1624c6259858e826612881c84b092a473aa9ec8af2a7953ae44e91629d4f04c475381f89e53395472e96f6ab135624a7b4e699cd239b40b05ad1a1026b447d158bbb1764c22da6d7412b1356244e39b4d1e5248ec4e282cd33e56d364df80bd0176466c4e24f29b08656244e08761118e3ca4da6872f0e66442687590c323bf262ccb55b4db0862fbc7ec902d2b12271c4e283f707f246745ab90372632595c5b69511260a697461b9323317630ccc129b65115e341445388b11ad2373c4e08dfb118e3ca4da69b5b1a9208e4118859723be4114992910929d6440cd4e889d269e1d042cb823104726d3479488c7308656244e389c507ee0fe48ce965716da6d9445888a736b627045ab9511317640dc98c930534ba477c88494eb22062fbc7ec902d186e4c8c6199825208a4c944578d051ad2373c6a49407269a1d04a03939f34ae3c846778d1b2d664cb46889084a69b6d1c9a6932f1eda519a9a6d34d17ba1954d03534f985243ac8618c3d131618e49849a1f11f64d3ccee98272bf16a7669c8cef24ae5acc9968d1122363494d4e534da69a49549a75103912e440c3a096610a9e4194b4d9798a207225c4e087612206195482d93b3248643b48ed91c5027219bc86281f2a207225ca888b5717de27045ee930d0c72300c602910311f61a7492f897b356a274c995952ea9d7610c5f78fd9205a56244e389c507ee0fe48ce8b57206e4c64b2b8b6d2a224c14d2e8c37264662ec61998250b2e08e4dad9b4d1e52477c822932536ca22bc68288a7116235a46e78dfb118e46146da8da71a9208c4b5a93291a2253acc359047353a63fc44b8f57251a47144ba922123b604e40f9808f1cfa42548cd8e610872057a884c9c50876610c5f78fd92b12271c1fb83f9233a2d5c81b93192cae2db4a88930534ba30dcc5d8c33304a165c4e091df208a6d944578d05114e22c44639257059a4a4c88495f51a4a3444b598cef122e22743f8890f12262f74c398c03180a1a7488389d312f66362c39d873261a4d34392934f33864b0aafadb652b12271c4e283f707f2595c4578d0524ae610c5f78fd9205a46745ab903726322db4a88930534ba30dc99198bb186660948ef9045264a4cb4c359589138e27141fb83f9369a6d6c6a48f291bf6373c6b49a9d112e610c8ce9b65114e22c44e088c70b2e18e486191032be942166fd8d3922366a746928d190676346ace1c6d118a557d64c588faa213610c5f78fd9205a56244e389c507ee0fe48ce8b57206e4c64b2b8b6d2a224c14d2e8c37264662ec619982523be411499296b52652495cdb29589138e27141fb83f92cae22bc682984317de3f648ce8b57206e4c645b69511260a697461b98bb186660942cb9b5b369a3ca44e091df208a5ad46888d25059a10ec45388b10ec235a46e78dfb118e46146da8da7220a3524118910919ee61ac6778917113a244c3ee972506a657d4b928d691b4e1974beb8d392242670aafada9d244257d431a9085259a23e447d955d2dd63fc44c59180b53b369cd4e5873aa22681c986510393821d84483890533ba440c9da939f0a1a61ca9a6c9c706a64d34bc1d3e3187948864df922133ba609ad94c98b239d472e86193e323956a7669c91213385) (q (ReplayFast.packedGroup 6 0x592e4e3899d0d7e592c9a6910b04ea271416699c2ac97271c4ce964b0d7e40e432f865d214649f44609029272a0f04046920528720a7c74e550596da40aca42967f186e4c9cd168c2932e654144e282cd2ece466c1fb83f901026002a82d54f267a2db481594852cfe4c9c61b9a2d18521aa4b4989c7133a2db481594852a9e4cf461b967f264e1d74d168c290d526094619859517e2661c820873f2a0a592c32c865b214662049749404ad27271c4ce8595369a2304b49885110a653cc3a09822b2e730f492a8fbca303041c04480e4a95f4d844e08bef17f2646cbf28c3d189165f64ce9a5d8e7e1aa42ca93f0ae235c04b8889c7133a260c4609a9eae23270cc6c9711059a2712b88c9c52ece5dc48cd5701a5d6553c99e8c67207a59fcc399485205654fc5b652eb93864bac16689c4a5d72f744e198d925d64c6499e902d2e025c44c2189c2ae2327049a68c3726464c9ca369a2d187a30a4ab09b4d2e21674e2b185ed35ad3b2699e967fa05a30dc9915711938e2714aab820f2d7551b661b8c4928d95c069759319267a40b45ee8c67207a61cc9918c37269a06d4129950aa71f0d449c75b23938e231cd9152eb84a600f44e1902b16da02dc4e2843925d6270cc6c9701138e2714c6f902b16da02dc81b8b5917ba5c444ce967eae23270413a99c2a5d74bac7ec8bef04ea015422883d12e225824764904926f6674c74f8168b387270c8158b6d138201541e8971121b95c064e2902b16da02dcbb3919b07ee075475b81012e014bae633903d016e61cc13892eab1b30b3cc6c99c331b24c6499e902d059e3e9c6339b0f2d4e61644e08bef2aba2db43b08bf90b2a697461b9323264e68b4c128c29186651b4c8b8c49187a65f44e087610caa5f2431c923b22f965f65ee904122ae65f46018c05308a2d640d794af32c6460432e873332e6025c4e28e7331da12ac190831d089a65e2cb9c9c721462304b4951818e821aa480290eab38740f498c933d205a4c8c61b96f3361e4d32c6cd02b16da013cb0c89c4b0e730f48169321264649546148c34abeb270432e89c10ec26b9285ac24d21694256493996ab2cf1284cb34f49a6163d22910c43925253dae7278f6aa51b18d4ac54f57811a1254c7fc1c52b3d507ed1b825d02623e8c82b941ea08f0234acf552f9e5e3ce437c525f83e2089437d5863924e1d6cc3150c59382249cb105595892a0d4c0469594a3b7271c8259414a4875b9c4e053b3a32a22227cecf9d220d5e664e2844b2f815af62ca899d2d795986094813b07f24aca8a6ceff1df61d6c31c914caffb0a8c21c97fcabbf1cb4aef4f1b9e364b1ad83c8c7245d609e354875d274d3f4ea3d89c0b307660c7e9995eb3bf085c1d399deac871f0442893a8adf72704b7d95a0a7f32674c5e55ed938a67cc21c94a5006a0c54af655b79f42185cd9751798c7269429a9c49507de121ac38d95f30e260a49a95525811a55b2b37c3c904ce59ba9bcc3c126f1563e90c994eb4730f04d4d57738cba5dca847c7650c66423ac1bc58f0ab63e2a853c24d2391425e4e38493212d645e4558fd0b1671b14c5957c393125f0a925c78b07524b22891c8af224566ce99e8fd9263266cc5f752b58fb61f9c95a5521937e02341e0824f2a4149f6460927caf7f0fbcbdf5289a4d25062ca4c6c70ec25b8abdfc1c12c3d6176474985ca34f02348d351b3a18e4a02a59d4b323654ee630d93b8ac3f0d4cb0f55e193820154af05953b2a657b27b6c9c5059a451aceecd051386495c99650d5886604dc0f9808f2f65546e0d7951ab3df1114cf7521987826d4a790c1bf037a46747cf9273006259c2d77d39f27566bba74cc109283f00dc07251ada8b646b2a34c98528d15c963e39724ae8b041cba250858eca4212d8ed485206e2d5c8158b6d2a9e6c744e3941f13863a644ce89c51e4202dc81c9025292e66cca5f81c304e22fbc5fc997128de486472e99630aaa435290cd5771f6248644e282d728b53a6674c89c4afdf0d5c1d197ee9d333a6481c99dd290a40ac5b6941f363a271c81b8b572a9e3db44e1845120562db402a83d1138e40dc5ab85b90b4a16f413080b704ea5efc3929949251246549259163299a21447d09205322d5efe8158b6d13860f4481b8b57016e01542288f59297e0984a2d909a9edb2fbc5fc99711eda6b34d67902b16da271cbdf8e5d32c6270c15783d10d7e429c04e90812f4a60dcbf750a78aaa429abdfd02b16da40dc5ab9acd2aee415c04380b7078246aa7b6c0b71eda40ac5b6903716ae270c1e88e5d055e658cbdf902b16da40dca9f8b56af7f155486a80b71386070ca7e810306664a3a7b6d577292e40dc5ab902b16da1dac138863913063db481597bf16d93db637d82291f35645e7d59272b29340ac5b683d100aa5c4481b8b57055e4decad8810501a2652482b4f5993860acc7ac4e99a90a40ac5b6941f13860f44d8e89c7206e2d5caa782610e8a02dc74c926b32e22fe45f7827500aa2714a9f84512136070c0de81bf24e64a2415990d52c02158cc8b4e99a90a40ac5b6903716ae02dca0f89c307a2270413a80552e222714a42902b16da270c4e08055206e2d5c3a280b704c25784acc909b1d3206fc9395711a06e2d5c815971116d9507e7909485206e2d5c2de9b1d138e443c4e291952a9e098481c803d283e) (ReplayFast.packedGroup 6 0x462c4e389c520626a041f382d305a248bc75b817129dd40c6a578cef23164fc4c2189c3138a10e4a798253007a1cbc39387330e521cd43128917206206540b489c706a60704bbf9361282a07bc8e788c7131622bc7fd93f72a6d693eb7989c2a7e34fc44e196f3349e53cab79c8af36c94fc6d27918b2b1253cad27da4f295e33bc44e85890e8242e44e186a927e2610c4e05a4fa95e33bc8c589c7138a162444e90b913865624d278b6d20565bccd9c82cd007a094c8e48bdd08721d749f493ef343241040e784ab048e3acc139820d33de45c41a994f4a0831d74354954f267a30dcb3f89c732e6610ccab89c117de644c31c904122ae0d4ca3791caa9eb3f54ae95a4fb1e26cec1fb919b1d6e3f8c0808fc8ab5b1f1442295aca317462c4e29a4f118e2594d2983f907ee11e48ce824f0479462ed2788c7138a462ca578cef133a53d487a9b2307ce1654b218f470f823e9ca9e90b91f421fb43f798489e8f3d1c8cd5b23b49e2674d914f4797e23f647a38fa9186e59fc9a4997332ae644ccc3873f279e664aa7ad18b1382610c4e15a4fa31652bc4e09a4f19de53d44e19111115e6dcca795a4f938a462c4e094af19de693c7a3902b21ea53245b689c304ea0b34ce15a4fa31627046338bf11fb259fc61b8fef32f665cc0da948ca40f2304d29518ba316481cd278b6d20564c6499e9873187a52bc677988d2316481cd278b6d20564c6499e9873187a55846338fef32f651b4c21934cb11b5bcca36932532f6319c4e288c112ca1d94da6988d2d1e53ca8c5da4f16da40ac98c933d240e61cc61e94af19de270c28d88af231655844e28c671fde65eca36934d049e00f421c92d52f9e5a4c49392b4af9f40ccbe790faa5ab093ca6e8765306e22bc3e092d50d5e5ba477c861720de6cba96ac08d078200f4a7980e50afa64a28c5da4f115e2db48159319267a481cc398c3d2de600f4129946d264a65ec6339b650782462c04692d4af9f07840b98168b25317b473c5407a646501aabcd5791cee5ff4c945207a95e33bc90389c30a3622bcbe79207138622bca578cef0f82146cb4987e720e55f3ecbe899d0b2a249c95a90b8ad2716643e099a3151e42e2903c9c511820b349039b4d2ece696c4b29a52a40f271416682532ece67cc222844d224e481cab0969304a656cc74b8439007a11e423b97cf08da0fdc123966f04d20f049a4984f3516580473497fcb2fb094c8935a4f938a693cab0843932fa231c05b949702065864b7882d1252d65f6d27997d3366515c9a69a4f32fa52bc67795a7263166cecd98c672cfe30dc7f7997b2a0e65cacbed97d349d501ea038feeab4f1abc12780b72b4e5374adb8fad047e08f4078810303c6516c019960505d20392d27da4f138a094c01e80b7087256ccd6a81ed29fa03c41e080e4b49f52bc677875b349e1f04b81968f8d6a1d04b475a4f933a02dca578cef138a693cbf385950eb61ad4bb99725214662049285a4fa95e33bc4e18253016e25943ad8439007a55d482495b302720b3435a83c1061e0aa415397fd349e1f7446088deb49f0424d2791b72d1d52bea578bdd2a9e4cf401e9701242640f49938c6704a65414a579213207a4c9c01e9701138a10e4d6a9951203607b421c803d35aa094cc6c96f320562db405b824701e20f0407258d9a03607b401e84391fba094caba91c917ba553c99e8c3731b24d3c5b692d516b23f5c5c18b8135b2669497385f90e0618b49cf92aeaa0b30a461a9a2d20725bcc8158b6d138a472480d9505187a312462f991b18a22fe40eb9a1117dd5416bf289c7016e146c3ad825324ee072c0e692f520be231ccf9923b02f24f7cafa938b13061ccc8519af8b2a32f74aa7933d138240e4d089950a5ab319c3ad857b115e0f0473c9b6525a9678e5ee954f267a270481c99e332a363645b6902b32a1484ea578bdd2a9e4cf4b3f98732de640ac93c8b6ca95f52bcb8092133365569e81b95a716b1484e99e9319206e2d648158b6d1fb22fbc9099361138d52beb80902d295e30a4b809505207a4c9c633910b2a0a40f46339701290a5c42885cc3d28da442c4e254af986a4c8c81e9327295e68b2aa2d02b1e8d52be63394af18ce55145b6936113821954b7354af938e2674a5789c716da02dc90994f2a95f40ac7a39681115e6d94a795213915e16544ce8ed50cb2196c90990a329c216d48715545938a551461e8c4918be314c81593191e8e52bc9a6875b366e3b0c21c88af0a361b6436f86e136ca249c8a696bb25da05fccf85545a90a5512c31d02b2631442e885986326c2271c4ce98df2c95618e5b6875d20563d1cb2586550a3610e44ce88af3632271cd759b652d7618e4493986302fe67c4ccd510b93821954b73564b8e7e3d1c32a859533b56c761e082a32871521612793d3115e6d92b88c9c10caa5b9c4e05545a69a5f94aa29318b1b330dc6199824aa0b30a4b80967f30e6541412798d9138e5f945b688af20566d9498c93d3269954160da953f16da40ac98c948d26996366354873f133a637c7a3859527e1637e354873f206e637c5ac875d200a22bc32c865b2146620490952ebb28a225c7e5981131995c064e1970125d6553c99e98d92a0a270cb809b4d25d6553c99e902d31b25c446148c3526464c9cd169485206e637c5ac9b1d2c964cf46148c35295d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x373c80b5a0b854e12441c15a87a8024b029dbc8c5276d4cde153849106f541e683c9750b30b4e64d649921092a6b42aa8db4d18cd4da63df9368a4033bc47799200a9df2304a77516d9076256ac91c3ef324541e66b496749fdb495c81d4e61a2aa5eba7c8cc29364565d64639974a587270c3cf8f1aa9c70234a7155d1870657441be89bf011e0f0c3a092c2aa37300c60298452a3655da7c1d973185268b2884ccf722116dc63a09b709d6f557475b5a2f9dea3bc49d59a2eb10b0e5c51b839cab2b15f4b0653a991862382c10d821137d487e67c921eb4936c6ca87577393863bcc77b8ef921465dcc4ce9a48aee7270c9c897bf1306270c3e48ef31dee3be4d1a90a32ee6233c3cf8fad275248ec223844f28ce23cc31d9595137e62140e096c73202094412483f925663f547475885915e6214c66857d2c46632c7c18f91132e1d6488353a9af7e270c3cf93a32ee612549d44e8f83d247e29d4cef91de6428c9d48ef7346a0aa43e483532b2a26fcc6683c3245e6a0c9c396cb1d1e6b248cd905f074a0e8497e842b086a50bc87d8e651cc23fb483c916d2aa15dcebb981c107de587abb9c9c113861e7c467892721af260c86b53a3930645e2bd5c3552f5557b61e18888aac322ac2ca8ea98eba5c2a756cead1d51642605f81bf32115e162259784a6d31e149b44f3988724e62c3ed87d24ae270a9a6d037269a2f72d37c21734dd501e5f79406aec75d8cc99586fa07661bcc148d0caeef1654bbb5949b61e3e7ac88c24d3221463eda6918f3292070c0e581cd039e08bc93989c7133a5aa4b038fa729aa165479c87612ac210cc46095ed32ea44c4a0c93a310a6214485198232ee64174cc29337137d4e8eab087610b2a2674da693a3350e682ca5e80312f620c7418a957507fa0ffcbd29081012e508ad05c9bf2ee6682a79cd949039a072c93989c108a244c2af6cf9f369a57b2ca4db4d32920b6479c8e4f25116526da699491e72393c9444f39afa2581aca4d949231e3ce435a899d369a61244df85892e521d6c9f9594988665562c24d8492ac227028c7d18f137e06d4a3252f9849a091a8c7c2cd1e722304b549b4d036a5f44b94849f1e7226748c7843125f265248518fa726b9463e8c78f39133a55ea97cc431036a556497c924703fe6602b94c9c108a244c2be8c09b06aa5f42cb2c2af251d5df62be889d2ef9463e0e7918eb5770f7c22482cd35755cb64e1833507964a2a736c83b06ae6d9a954c9bf049e4aa2a78d4f11cda5cb2cfbc6f933ee6592c36c0371f453ce64e381bb2f9966b62f0941d33593cbe7978f3932c940de81b997130da5ca47b95849849e4f4aa9ed2a701ca15ec2f691489e8f47144b291cea367260c8d95b23b3825ebcc8690f5a2aa57ca8e5c9c100aa09d47505157b4ce30f2a7acb6d2a225532820d47b32e14fa6a3d99329ff7657475295b2a9df258c41d95b8a23f271c25381c1223d3ade02a917cabc3270413a95e0b37f270432f99bea403550c3a29200b2271ca439786f2b39f22acce75987938e129c88f5957b69a091acf1c8c1138e231c253835321f93f3e7b99932a4eb3f2c93a567f9152212443559299152212444053718e264abaaf9cc3d32654ca64e28439252d5ea648386a32f5140ae815997130da5ca4d075407b0c62fe4c36934d17ba683a7e9d03f326e2f749358fd2a63b4c74a03587b889261ead51cef935456bbe77a9aeea60b618c982586f9a4e61bacfacd2733e961ae693986aad6b5ad4994578dad6a344ab59d6b326514426b598d12a08b3174822590d98ba64327eccfd918695d567ec8c36a05b3f64816533da67a30d2db5d33d186d4c4699e902c9faf3f5c98853099fae4c2281fcfd7186540de81b903ea63340dc98c502ba05640fabeed7dd1f41488691089c4aee71ac4bb959498cb26522944d2891389440e88189c6a3bb3be48ee55d9abb26daab10c6bd0d765882d78daf113896b8e7789ae2b6136044d845ae79c9e6b9aaa4d5492ea968be77c9a2ead032674b40528d91a24a32842c57d210967becf789c4afdf211cbf74edb9db6271275fcebf13893ca672d8f28a47348e44e35b4182726d02d6dc84735b56a7ed4f89c6a163258c858506786a6419abbdd77b13895f36be689c6b543098cd504feb84ea3faad87c2cf361d4a8e95189be9fbf0304169985ea7e3271c25581d106be473aac4d55d0ed6040c2ed58b3908662ca818c76b0ac604042f054b3a96626fabc5c3bf2f1560ee157983ab54b232cd52536d8ab61af49b65af9918e6be29d4c7bf2751462e8c590312b125314db25031a0624fc439787330e52462c4e38fdf22124fc44e2843920622704129803d0e661ca439a918b138e465416982cd05a2270c493978d0c72401c34997712be63e7a7efd5032ece67cc463923b1fbe073c24a911c9fbf65ac4c590c2a2134fc44e282532b6640c439987292316271ca578cef038207b48848fdf2ee24dc2884c03d27e2271412995b303da40c44e0872f0e661ca439a918b295e33bc88482e9254e0b3417489c332520392884d5032ece67cc463923b22113f7e4e2976733e648ec7ef955d2c323f9a818c253007a462c4e3903117ba553c99e89c5239259fc4e2825302e605e40bb82472f9248bcb0c81d51f9d59fe81c967f2efe4d84cf18b6d32ae40accc39912a063) (ReplayFast.packedGroup 6 0xea4aed5337a66e6bc2a13d9ed284d6dd60e09b74a6b334e48909358a42b1c1490a54a1b17250c43ae86a9304e4e947fe855b29416dc64e282cd36e157a68cd83f901660204af45b75b6ea610c28789c2a6eb6b34cd25b75b6ea26fcc2189c314a24dd2dbac6a936ea27149199843138610e44df803d0782609cd02875d06a6444cce182d3211648ecda59a832336094c9fd904ca1170b4cc1389c32116231c24a9638a11762844c59556b38710e4a6b959728060aa4c5c99c2b45368a494b4f779eee5f0adbadb751389667eccf8c44b6eb6dd4845935309565af4872508b937e270c8459353a6a6143cdba9353337a0d4c8899391304e1454ca2939f1f424eac9dc5353b086270adbac9bf36ea4d4c5289374a6a76dd44df908b13854dd6db29374b6eb6dd422889c30a1e6dd422889c326a668141a98451138648ec35491133092231cc5c98270eba639453d99c2b0931254b1c5b75b6ea143cc2483e707f2231c1a99b750d5226fcc13875d31ca4e7c53d97e133861e64411924b0782417c1719a7cb40b2594d028515304e428c9cf9138b0930d4cc2488c12532246421998e4b0931254b1c5b75b086270ac72d8270d521d74c725353938a0d4c2539352a93352642ee510d9e2a5efc4e24f158b123c548869b751d2a271adbadb75304e443428a98491e2a228478b92eb27c6612488687c136ea145478a92eb114229448ad98270eba1aa44e28f170a9e1d041f38edb08666d2c9d898571e0a184c8f89864a7c74e7c9f1510db086270adbadb751e2a3a5487553e3918a4ee2845c26f04a66d340e782469db73b6ca0c88c721156dd6dba89c2a8bb51740a092469e2b3c544e3899d13066a7a78ac58930923c543e093e30d521d744e2851514a2143c88688c72756156c9d291ef28621e6495d922ea21b3c54c2486a90eba1d0488694eb27c63c54c2486a90a1e609c9cf91250eba0d4c4c593f7229666a4c508799355e492c91d9a1b2fc211a43f882e32ba153ae0e090e4b43748ec91751258eba4f8c35489c50e82612478a910d06a60f9c892843313166d2c8bd9a1aa21b443440787c1113a2674a7591652f62672439b53e3b0923c543e0889d06a6443c9f159c1b382398278ad8431385670e7d299a9338659aac72d3af355e63947a34f41b0e234f2820cbf920813c364c493f6b0433c0cc1052bba476114495d599fa8f664dad14db6d25256dc6db889c4b09361244e3899d13066a7ac24c9c53092270c4579a29138a61244e18e950b12225c78b854f0e82667c7868f41112e16241f39a812f220b441698f1533c13d064ba8f41272225d48ca88030ffe5d7c41e96a529ae3ff27a0c889107a3f2c9d58f4120a66192bafc8031e1a6044ce493ab1e825d7accfc9c30b12225c78b854f0e82667c2c488971006222441c883d2cd214547d0599fb33e6d9413781cf048e4e44b34824f318a3c1c7d08fcb1fea222437886ef3445612622882cd2f8168a6d14850f345222bcc249447311a1d744e29a290b125574c398f3129ed6126a2398491e1a62343ae8983133a1aa446092ed1e8a428cad55427a1462594d025447b11a61244e29a291246247440788131006511ad36cf9f2aae3dac042838923f1511e3ae86a924766a0c1a985890e666d9444296230786227c449944734da3caca13998534da3cac2b1944724766c1c35493cf1eca48ec91783e721863dac4c5905f0df65f84a5c598588726612a5cc8eb368d509ebb9898333921beac24da290a1e62344e29a29333e2714d14988d06a61d7435487410b121cdc4ce9849284e35246d38dfb2242495461e8d391ad233bc91d89270ffa204cd418bf11a36340c8169321297240e4a5c8fa90eba5114312880f2cd20d4c3ae84392806417cda8980d10161ff428a8fa10f064ea496491c507520214aed503997ba40e4a3d84392a9e6daccb99327265a446c998933920f235846a894232b823114c9b907b341d667e457875d0d521d042c48737133a61ccaae94f71e636d943548741118e0fe4c5c8fa5316e50c4da8854b04ea4e9482f919b2d763cc4d6f92a0b0e71aa49fb898b218541ee9028b6ca973417c21c9402b6a34814c5b54458d524fdc4c590c2a84f59a43ae86a90f462624b1893f7284e3e949cf944528ce14549d55445b02226243d1923b245e231ca2297dd36a23bcc13a94b8b11b68a428781bb311a41ecc399a2921d63c343a0835309563d1c46090a312823d047a2999f2a1e152cc32588d837643ac1a984ab1e8e681283dc9c53452557491d907b350648bcbe0818d0322417c875835308da02148ae5873b0e61ad487558738b121d743a08737133a43aace1c98b1e8d53268c49adeb45327144e182cd08a25574da6912d35064a4c1fb960905e60bdc176938734516dcecaf99f4b303475ccaf54238ffa204ca1153378782020c99b53f39f2e3fb2c37ccf730dd5ca6c9b99c09f1b3e344e95849938a6a04c489112b6e31144be0586faf1a61bacb7d25732dd48ce4e283ef24653c561ab88889e2f3c5c78a9b70af0f112cbc35a9d807a0104d4e5965a20a55744089964a847346c681996ea7e34fc48cd54d7918e606aba8d3331ac24ce4b3a9750af63267480697b10ffe535abd8c99d110a220c40394d6a5a3271c25383ef25a152f631196fea02f417cc0d5a9f938e2304d4f5263a4c6)) (q (ReplayFast.packedGroup 6 0x5c491756ab8eca3e2a7f4d19d1fd140d6457857d316d4476d2989c5223a6c3c166940f233602ec81a511db4a627140e096130ed648cc88e96ab13061abca4893a72d8225a4a9689c505a24654b559a530382584c3b5911d0d5e4e9ca48827524664cdc91d9a832dc154b6d4088c122da54b41fb83f92dc154b64c99a532c261dac4e19077115e09d4d30952d34ea4cdc43f91eca66f23044e18983115e694cdaf98a10a1e093c839823d0b32410ab60da53138a0704b09876b223a5aac35793a7292209ac13b82752d820d4c4e2933709220a9cd858447309d5b06b6089c52ee6260c4e192332866271451682d105a648ecda59a83233646747d48fc924823b6aa19c8c1232a260c4e188af36be628428790732866410c2b1859929824bc4afd56c1ad820fdc1fc919d049e08f2b60c8c107820d4cd3096c10552538ab55da53138a0704b5583f707f25b829a3c9c508564d1ab55c35328296a2e16c9670ae1722acb854f5d915620c47ae55fd931257f2930c45b24c13b6e45794c11db63e828f6c903120252648f6526184ee498284dc0b7213547ae8ce9992a9331554a4c5a2b8eb21da44e9501783aa074c4e2901720be5f2401e83f72c0205f4d15511d839e5232a5ec8b30b2614547f559298b1e64a2afec7a311526c52ca0d941076a0edc4e85337b5064cda9ead47b1f014c16a3d9304a94b36a4a524fe39a06270c9968f432d654d0699c9675267e604c9898dc721b2486e90d9314a87f50fc9a056b1a87e36eaaf1d5e326815296af18dbaa643354c6b153359aa24cd2988d31126414c8e9889322a05b40b499153139bf24c4a98bcdf9262d4c566fc9314b4af37ec989508b9bf64c527bfc8811efe220a913c08f244d6a8e4ce89c69deb3bd4d515a55aba66952c91c8c732456bbe7789aeea36746cc4e34e8d9d0a3a2c7465731ae62270abc3d787138965d61f39974a207211c88151dd9dee4772d73ce4b35cd480690089beb3270b64a6a57a98c425ea2be8c1b92fa15406a8089c4b5776aec4e25661838a59827ebd03f1fad4e3e165938ea7e74fcc925503fa06e40facb8d4411f3d3c5e3ae857b2005550eaa18f16a60b4c14cb8543ba2364ccaa2cd45928756dd6463912cb48f00f421c8333348d694ec2b951730ae6d6cd2982752d75443648d9294b4a7615c4559a53221a6dd2cc0d9811a79694e2ca9914a007143c2f39002a55b0f04bcd5857b0ae271495683ef138e231c4b29a52a55b4ab4cc992ad21162674ce1508bb0ae27143ae908b0b2a610c4e19a57115e58d4db285631ed65292a62d4c536c96ade48a9ab6a55b27144e39857255a67b41f3908b07ee0fe446385950eba5ac48ce9843138622bc7f198312c6a6c642ed90730ac64f5479283532bfa47140e094bd223a271c1fb83f9233a1d741f386250d52231c1a983c123d647144ba9a8b2d5607047ad91cf2336417c4c5803333520c1c7ba9864abfb1894b7f91eaad631d742ca89c5138e615c95699ed07ce1aa484588c7137e610c4e188af34f643acb5889c5138e615c1fc83f732015ac6c1896b136c2460c2ed95fd20e617acd3e94a0b0cb10ec47151eb8c4a1cfc4e384392b7647ac15498652c2e217cd364fe387ee3f8ad3ec91d34fa189447291eb122a6654cd44fe3b1ee3f8caf454bda0da52f4c9d8f4713163d32956c9c50b2a615c4e3908b07ee0fe43ae8439255a4674129995d1ff60654c9d9843138622bcba993af048e05c40b797c926de465482f905120e651048218fb536654ab63ae89c50b2a615c4e3908b07ee0fe446389bf255a25b44b883533086270c4579a7b36ca4ebc7a3898b3202176c79b98caaea74ec4ba952ad8eba27142ca9857138e422c1fb83f93086270c4579b6534ae58d42b193af294a4ab44e29857138e26fc3a083e7118e422c2ca93bd3086270c4579b650eba695ca528bdd2a9e4c445ab903736d64c8c677951116da40fcc12932727c2340c21c947b24aa37ec047999730fa52b49968fb53172249c5f88d69326a5704bea988700fe5d449bd903b353a34e2956c35f2559529621c83f92336417ca528035252605d496e53af887208bc0ea8fe320be529401a929302ea4722d2bd857138a0fdc1fc9900a77b4ef4d2b939f275e610ca0487dd1dae270aa5ed39f297a41b2827c9c3256e2a1c8275993933a1cfccc9865b284d615e4e29229138622bcdb2977f29ee2714d55899d2452270c45785950d6a6d94ce1908b20e61d74a48843936964b1c3cc904304ea5ae29d8c04d29493b6e7d3851527ea3e7a8bbc589115e45dad05cfd534156c2e217849b078a6c2aafec65b2bf9614e4ce888322c621449ed5a0b8772682abc2c3df095e0ac420a97849fef1e644118ff6a86350c4c29515b878642e29f1c563366d5d8ebb193509e5b0f347965091aaba146c8485171886e45c2845d10d21154bae8cd922ea75b25d4c04939f27596a76d4e92dc9e2f3e849e795fcaf5318c4bd45a7d92da25c44e95821937e15ec7809820a497340c4e18f9726a563e6484983ab4ab270cd2a98f8b30733e46869982b1133d0cc4458e598a61c4c62851d79cbe39748eb58499df63bf4c3e53b99e063c14c3e56bd9caa395c8eb5353a0763d0cc37508bb6ea271c4ce99c3938e260cd4f57519b4e35248908d512ea1405e80b89c4ab1f0714825958eb40b) (q (ReplayFast.packedGroup 6 0x6754a3198b4a8e71c4ca395899920e6262d99c75b0c72249c9765277849a6d6c93b53af811e6382ba9cbdd207e30a4d3a9958a82f22aca0b53c1a47611449e0509f918e43b2860c3f707f2430285fd0c7217e427a7a6d6c12a1d4306b2b90c0b27724044819a2b36c157a613087452d8d66368df890d331969b6a7a93e8a943595ca54598db31a46fabc7c49f1f3e5eacbc79ad0a78f5af49e3963eb4fb04bc0de92b2b09b080410496d8a16b671485a876b3099629e2bd98a6b31f179ccc758a78eba629ab23d6471fad45de1249176b2c312bc0da826f028e085ccb0586585ca4e1acd4c05128b56386b1689bf1d4e54ecc7097b2a49f2714228924eabf70d4c04583a706f941fe1a99ad0b187030487d57ef855e5fba868c6bf13821d6c8684fdfa67a4c8ac29ce8b1f4543267788eef0b0e4942bcec7a12b89493e9399130b06327043b28639216614349765aefa40a581a736c55721ed572e0e181bb2b9564964e0869f3249490e0da8271245545de12894f8a11f1b0c847516396ae458c4df54f596ae53d44df5b2398524d346188bef13822f747b99b22b6df06d4db7540ba816271c0e09177138626fc4e292431cda5d349725243938645dca0589c7248627044df995527226bba8ead1d5306e4e82aaac9c12c561d6ccf193912c424582db7c24d24ed459e8b39922a683475c9dc9918a48726fc4e191771382490c32e865f0e6649d2921d2431385458e5b6951131754d4e68189c332f65f549a9903b2f5e63948fd540ba2ee270c4df8e95281543d6ae090f520894b6e4e0906f2beb57d486251e5a2424462cc1d9831a79520ea4191e4ad0b27042889685212b270449386392165502e8bb89c3138226fc41d940b049a45dc41d99552d8e070ca93540ba5ca22bc2be974d32d962ce41d98b325c93fce31c921aa93f2704493949ea437462489b579f938218bcbcf58b3b16660428f2cbef23ca27028bbc9c522ee26fc90d9177138e07047f989c31382502c39787330e5243aca7b90e52f7e231c4c59094a437271c0e0849513820d4cd09921aa81745dc4e381c1092a3fcc4e189c1137e162487594f721ca48141a997bf118e262cb46875b22f23e9c49386390f3e5924a0592ed241e00d48535177938a3fcc4df899d0d7e27043ad9681049a10e44e19177137e3fcc4e086bf0eb626742c489c32f7e4b6c4df8ff31382270cb4084392ac64814bdf899d049a458c3e587c9268261228b1c9c11fe65efc4ce91630cba197c8519848a2c73fcc4df89c12d0216244ce86bf0eb6270cbdf91630872558c902824d0e6e16dcc609b6f2aaa428adb7cff3133a612296dce79306e146c96d85eb0bd26dbc3e587c930624dacc1193db0c661d24927979cb6df22bc4ce8589110a409c2d79b6ea2ef4e8cb158927118218e44c18ff122ee43c447d9a692b62242486481c12f163a9cc2992051f5e3f7c76992ecb0a74204d689a3d310a4b8c1519ac9253a0d04c2983d50942630c3ff907eb0a727043ad899d0b122214c29880727bd43264e093a30f3e260c46089270d7e2674c24907110a63bd4862579daf3a43248ff53418d7e214c85193db2aa94c2eae0951d26156126460957aa2c726fc7f989c113865a0421c9563240a1afc4ce8589049a614c80691632aaa3fcc42890c5138555567d5863335c655547cf530bab824114a31996332654b6e4bf92daa3cb64149b39350b16b30a45f789c133aa4d9caa45483a8c64d42b58cdab2d61689e126849f08663a9cd134ff3938a3fcc4e189c1137e520c49398b51fe665544e358b58a364774d77c8af0afa146c49389c70c7242143b2953929ee430cd769aef118e262c3cc98b523c9486e4e188af0afa249c4e381c1092a0d4ca0a91cf118e262c3b298caa9073fccbdf89c69fe727144e089bf1fe6270c457857d290665b646089270eca260cc655483af7e34e45ab931918524cf49a68c67263a68b4cbd8fe3223644844e08c31137e3fcca888b6d17de5534d3a924b2666270c4578d03290642146a494432e9a373cbbe8d6919de59d467b8fcd1a1a65b46d3921b223254b4a8f8d4d17ba1e6469e932f26166122cb6c49f2ef265b2a6cd11119dd689e1268137322258b4d134ff3a40a44841268d3916ae4c64614933d269a319c98e9a2d32f63f8c88d89c318622fbc4e089bf1fe635244e2933108726554b638d69038606d40de905f29be373ca6c8db5230a260c31c9071226e235c6d393412886492cd918f732a5a2f727f9d62b290653664e2950305a60b448745ae7a5ee1e7c46988feb2db271424f82a708620f7cb3c9299037a04bccb69ae6b093660ccaf935130924ee4afc59c1a22233bad3adb2334ea6704a6c8fd6b113340c4e198891fe53b6e8c295e2a43736a4b58921aae9357fcba4521ba30a578c90d524187de587ab60d73f2d8150ce9c3905ea0df1e7c837584f849a08f2837d06f3617249c86b5a759cc26c8a99bd20520bd54b64e08639124e146c3b290b2ad8344ec7d0520f938214449075b23987a3114bd7934536454d3698c934ca4374c4c6e3921b21b1405e4609016b06b3e7cbd59834a8b3270c4599458a02f25a4357898322d95fd619c97f4a23b4c5486c5981b30235327f4c3f707f23fa2afec8312bf9694ed29911d138a405ca48c3f707f255fa88eda53223a271480b995d2c26) (ReplayFast.packedGroup 6 0x241c0f9948324ae5144b5a95b52f765e346829887325e4ce4db9933f26420bfc3f887e912264b74b6d92ff2c213d267858e733312471c68299dd21860a8c4c596ef11f6687cbc499ff323230a4d918f491f2e6dccc35985ca38f1d942be88af28a2262cc654f4f93821d9431c89bf0afa270ca058f8b115e249c28d8e79317240d42a7897531965d7c92d8f4f238e17ac34b897b0dd2623c36a5055a82a27144df8897107669ccbb35065a1d626fc44b857d138a23044b1883b34e64194b9597f1317d41964df89c5112e20ecd39906508ee4ca2832c9bf138a225c41d9a73138266f4785922b13061d9431c857d20ca4d5cbab8ff130fa4414a9c94ab2c2141964e284391386502c8329054a6433524c74995f1a9a4c84b3a98132b3a44a486c92631b8a4794a3a509fa13e2712bbfc26f24565dfc9f094c4b17f270478598db20021dacc5f58db92c6198c330866531b65432832c8c712ea26fc2a78897138209344e284390afa146c49390651382249c28d88af138a0fbc4638975087226fc2be86d30d9a1d343a0905324561dac73c9539232647049cf93ad0c5e5e7c9578f89226e4b740b29151006a07bc9f85065a0ca63149da98c900824eb48539b4120a646fcc5692cf2afa5e7a84fc2cd138a48dc84f940eb41727142239a0b21315d7e4df8769130e632ab4dd11b288667d27c6cf611f1952ceb3a8f1fb0265672c2ed93533e941864df84fb20c15e2648389c1137e15f43b29789237e3e94a9c850d1162617478f869b280252caa18c76521ae50c47f89539335e4e6e882939aa02f26fc2a788970eca15f431c8983202e3f04a1888fb132654e4453969aa8a30c7c19194512021452e42990c4a3ab27043ad89c3124e475282ac1cf09564154213914b090d6786126815eb393270c7d298b924765f02816d755205957ce7ec902caeab4f54baa56d7a0825d5275ad6d930a258cca9d8eb505be0b9421e9ab8aa77057ca9d82e105ce5b5ac32c11325614e6624a808522ba4e6416f9864a0c3179c8305157ad9a30a49a8915734d93986b948e612be66432bb7c57b2a6d5af68eb96bd31493d0e4c5898321c969d66a49121304a495cc435253a88667e49299a74aeb3270c4549758b04b340c4e19825310e3d0ca3f58bb9a06270cc9798bab34f023ccd357b1a8f6642cbd88c3caf075e0cc8558fda6324c14db5947b326d457e8af89c0abdb57b4c7e4e6d8bca39b27a0d21f1e81669e4df857d334d4cce999976f30d54b0e9618fa4b307340ccc15b27b64e45f2cd7c5e7335d5ec613799c4aba30b347b3514b9076452ac5ddb731e8661c2d3acd39325562268909332aad755ac7d1599fa60a667acfad6751f9a4cfcd2b99f521b16316c6289bea26759248995367a05e3f5c87a93672b814d16ae0934521e967d6c09959d2115552e4e08bf128f6552a7e9cc291fa53d761a992d0a63764d4b3a4f49aa923d2467c931a9e0b3bfc7828f5cb3a30efc12f99d0a0df3bcc77b906ea7ab4c649ea934ca083501cc319040a62f372498b52239b92488a998cdc7262d44a66e39128ab3b371cace53359b5636dabc6ccf92f19695e6e79a56a627373c989586bb0d64cd288dd11b2669621ec439330b04b61ac9985333b0d64cca81fd03f304964dec9b9824b0e361c4cfa595fb2be34fad63dac7137d4d569aa98889fa73f4cd3a59978d52665a93bc1b524ed3e467e98f90b4db69b48b153c188924f029f4d3e931753f4e9828fd2b4374c947f15aafb2f64c747f1514b86ea53fa9fbc24d30a14496b0e88a930222202d38d7cb34e204c40fc5133a2663e829abc3ef26ad550ec089542a9d74654bbb5101a816112c91783f1220165061519940a5775a549ab51ef985227045ab931917e24f5461894f51f21453e4e292052ac6453a8f8c12b30993f462898fd0a60b4c149a65215a42a64947d25357859a4d5a8a7c2cd08920f44d7492932cae3e7c027934b05ee453aa13c69109f64af2880d10128154ec606093b09daf4814166844930b25e3eb4a8f66b3634df46d353bfa3824efccd854d9a7e65364c37538da71a4f261f993c8a66f2714225843107be4cdc94a50e9a1f6030487453c9828606f4c4e538dacae4ec47cf5101a46a52829bec43f2ab24e64126937d324244049c682a7093e5eacb65977905ce4f24bc754d9a9b23412a04c9c508960f7c9175a9d938a26fca81889734e54cde8809336aea32624c4c50adae9642b27e7c9c117e23f3ab3dc9c7118259eac9acd492242510aafac9c10eb660dcafa5483b262520a77ac8c1133a41c49e38ef5214564c65ab89bf16da5444984587b97e269b44e04f91a8f63e427e7d47b1f9d4d666a49358a8d72624d8d923b08a23c64a35939f30f5504ea0989c4a26718cc89953c7938e4f1c9405849b092271a737c4af08920ae47379930adab3fdccff53c7952649ea85fd0bf1f4150661ef9418ac7f475cb5e963f278e1264b6c993902625b52c62c54f318952b681f8c44b0fb08341078394a86318e44c19a1f2862583a903c9c712ca481aa18c6af286152d631c89270d156086c1094b4b10709dcc415997931218e43ad9b5ca4173524890920aa86318e43b29430aa8f67e4b3a563d980a51bc33a92ec9df33be441c963ca6b74d6caa359f9a24267e29f0c24d369a4f4a9dedb6527a54a0e4929282b16b)))) (q (q (ReplayFast.packedGroup 6 0x5a6abe0d7c1059a417c6b4808523f20e247b59b6518ce65ec9928fe3260667d4a21924b237247bac41c9c3059a1144c419347281e4a4c21a94b107420e947ea966d285e655cc6a54b1938a270c22882cd06a647e4042919b00a2582417694b0a3734954bd75805938a10d4c0291b89ef762fc4e2923334c23d0ca8488c731320fe44df857d115e663c1a98f7b2ebe22bc24a89bf0afa27148ca905f221e3ea4042889f11260f0c1bd993b055244e4add893912765692bafd3472f8248ec22784512ebe62e4c6598a12ee646fcbb7876b0eb244ecab898d5048614541288fa11faa44e48fc9401334d54264df857d115e663c4e292331e860d4c917941524761144460975f31725dccc4c98cb314246fc3ac913b2ae214547d0863722725d5ca0087ff221d6986c5f9a613086270ad30cf7b317e27149199a61118e0fe4a8489bf0afa22bccc788972e5627141af883f20be4b94bf0923b2ebe62847fe98b912f61ffc7d29571356e5962bf0c9bf112e15f4b95939f138a4a4cbf0976921da596430c896b12de3e94c0898b91e6e67f2a84cf7b137e225c2be972b115e663cc5f902124666984463950931aa640ccca93472f526724bf0909f2cb225ac4b78fa53172248c48e881327fd67267bd89bf112e15f4b9588af331e62fc9199a61118e5f84b2c99c8af5326fccc789c52476113cbaf98a13172262c4bd8fa5239e5ea4b2c848f122a2444ae65995ae5627144df919534e642eccca896b12de2164b50964d13163cdcc505995ae564e7c4df97f121da56ec7d2891512222154c4c964d130e665279bc9231e6d54264e289bf130620eca8498a134e6246ca015a619ef626fc2be88af331e698424a9638a0434e444df99ed20415a6e925969aa04364f48105a61937e225c2be972b138a20eca849a7334c13deec5f89bf0afa271479c84391ef6231c1f790b53086270c45798b7317e271479c89bf3086270c2be88af331e64746818f7b216a0fbc6da88c716ae4c64a888b6d260a6dac5ee903f2c5251ec76491851b4e3524a3c97b130ae30a4b9490f5264a3f8cd3d8bf132b23e5cb67947b137e54445ab930f2efe30f2b67d8253176510c99d933f34ae4364845959d302635a4b3a58b7892a448487297b113161d74c4c98b71f6a5b3c83f5a7b938622bc4df857d0eba6d84c53993d34f64e44cc786391f16249c28d8e792742666c89b9535296a17acb82897b0dd2633cd0a932b1f1e608abd8d8bf138a3ce44df9843138615f4457998f323a340c7bd90b507de36d44638b57263254445b6930536d62f7481f962928f63b248c28da71a92319cbd8977f32f65ebc6b48c3d264a3f8c7cb982533ea510cc5d9905092a0d4cd948bf0a16b27141f783f9118e10e44df857d130611dcc2189c3115e42d4a01919520be443c44b83c327324e1c17092b89ef762fc91484952c7142d6cc798cb31421d7485a5229937e271491489c30afa22bccc7843936966aac4c188c135d63decc4c98a12a6e42d2c5fc9c5317e34e424a835320aa5e2446383ef2f062714bc483ef118e415423889c10eca26fc4c189c52a5a270c16684950c7215f4ce8824d1e1639cc85988fb28621134aae850d34e23d22bc1d1cf1316271487589c124d62d5c4df951116da4c145f794f506a65e0c6da952d13860b3498c9b6b326e44846a48d691cd23c2c4e08c67250618e44df857d11f65d5cc1890df337e5f4ca99964928023da44414e699a0a2d5c98c89bf2a222db49828ec9230a369ccbd932533ba4c0ccfa944327e65ebc92a8fd2af134154a96974113854156c5f8353092a271482a91d5059a5d7446383ef2f12271412689c1092a0d4c8ea82cd2eba0fbc4639b2933a23c2c734844d1ce55e2687591cf131612944e0849506a66ca44e282cd33a210e43b28639137e15f41268f0b11f65d5cd0f89092f123a9a82acb57263226fca888b6d260a6dac5ee903f317e67448908353092a34e44e086391d9246146d38d49138a319cbdf824d32f636d49929055118e35a4d9489c31a0a67741668e7326063c2c2268e6921d6473ccfa898b35da510c47d9a1f27e65e24d914e69938a270c16688c7087212543b28639137e15f44c1847111f650c44848ea79d4e69c4c1d8e6920fd6ca63b289bf0afa22bc493996d3652632a82ac353138226fc2be8fdb2e82270c457996c9cd33ebc7348f49a73e428488294aab17f0d4c4e298bf36ce26fc7a4952d0afa270431c8765112e270c166972b1e165d0485988c70a1a583c4c590e4b17f26fc7a4952d0afa225c4e289c3059a5cac46089632fe262fa7a4c3531e9141969c895f49e933d24cde89c520ca415446383ef1e9e0b3492b8db5187a2d5c5b689bf2a222f74a56930526326dac7c189c10c722fbc76491851b4e3c2c7399989238e34146b490c30546262cb7788fb343e5e24cff991918525704986930f264a5ad47cb992f34ea6dccc2e4f49938a419482a88c707de3d3c16692571b6a2f745ab89bf2a222db4982931936d63e0c61e89c10c722fbc76491851b4e3524633997b1ad24c947a48b57137e54445b6930526326dac8328f831d92319ccbd9325138a41546b4824d07de36d4463843917ba30f444b89c10c7215f48c28da71a92260c2388963107611b4d3992931e1666247e0901711f60aa41bb8c2928166c8cc2889031202) (q (ReplayFast.packedGroup 6 0x5422d78c1c9038a6bc2c34d52d31636984c5881c9038a6bc2c58d8b134c204dc4e2843130d20f9cda584932f9a46c41a982a733a26cfc83393771182526cafd898b094a48a447d9a0b235e18ecad051b1b4c226fc44b91b1350162c60e089c534c20d4c4e084932f9a419cc5888c1365146c641d89c534e626fad30c1c134c1678609c99e0b4c32714d3091b1092a5d7475a920934c22714c0d83f930be481482f585faeba2714c0d83f734c20fe4a508eb5137e1d142c491b130be66aa904c9c32fbe0b341e8845105660abc904907f1cb65984a5090dd2b3243941c394b1252543764df89c300aa0f444e282cd2c725a0413a90dcab3326fc4e289c3059a5a0413a9598b35743942528353320612544e2920533564d1cb468251049259b402696051faa0f341dc91f90706023c177986535bd617e4e283f707f252844df93470b1209d4d19968108e21d14cf688c71e860d4c24a92052cae66ac8cd985f04a209247d3804d2c0a6a0c8518ea12e7a113c4b08fd523f2575404794c936d9606e75a975d23626984c0d943d938a0b4c1688a2d092a58e4a1e89bf0d7e48bcd1999ed1182436cb0f8f4306a6481482f96611f7e3cbc31d89c52cc21254b1c89bf04ea5a041a99967256660fc12391f936ca023c8829201078668f402397b7217a067484c4f2fa26e6a0c7d7950f34923cbc3a8940124016a0e8ae9a3d011e48027dfc3bf04a23efaa1ec49506a6121c2529967138a50f4b3098d52d8e0944d41844721323f541e683b92f6e6b2483f52b3938a18ec31c92b3307e3a3a900c99d137e1624806920121453ad6d30975d138a3ad41fb83f932015686ad096fb29964dea75ad75d138a6984caa985723620d4c24a8487094a606c16899d106a61254c80824d02563ad2a65c3b9359146be4e299550c7226fc2c484391e720d4c24a899d2b6209348d79a3d20fe4204a659a511fe25754c4284713556697abaed1b11e860d4c24a9a61138a26fc4e086392eba5a14b40865521d643949689639094a231cb8d89c307a227141669639118e640cda692052d1a013c9a590a105ea0bec177833522ee5a7cb31575d96ae2fbc8169755138218e49a691b11e8644841a98d3934c246146d38d49138a26fc5ee99551ee61624c5889c31a0a495c166975d118e0fbc6da8d692b5e43ac61e8f83204248ecb899a1f1212241cc1d991933fe642cae0932533ba4c0c99c933f34ae4364845959d302659d4a2193f320766754bea993319de30a444e9820a0436984c589020ae3727043ad8639124e6944cb5879f2c415a164e086391e860d4c24a89c52f7e4814c5f968513860b341e8971b07ee0fe48cd9657009e5b1c87d8eaf26964284128827905ea0bbc19b9ab8ae37270c1e889c5059a4814bdf8353092a121ccb3938f094a5b1cb8d8251049245dc47990a11fe2557402797fb21663e7c776876b366a41aab42d8bf240a27144e086391e8626fc49395ff34a21e7cb4289c10c7269443cf9137137e5d247a6858310a613ec28890952bd21d9c3ab9401201a4b044c98ff2ad0b43acb4680c12d0a43ecc50876b36364254c73880d281556be4e283ef059a655421c863908e256bc9498ff12d3162c64e089c532aa18e47a189273162231c1f788f30f3e5884d9989c532aa270449383ef0c72231c479879f2c423fc43ad835308e256c41ca920f220a6924db29b6eb66743ac9079b32b16327044938f43092a2714b0f975d21b658e483782cd1182267486893db2816214c75c51b1938a46c44e19877316246c44df889734c227144e08639092a0d4c7a1917b0b1266f43a2875b0caa43ac968963925ae231c970923b2c1e1534c68964ca5c346c49709a60a2f73d0c1a9863913860f444e282cd240a5efcc5f92e12476111422697571fe245ec1fb83f92336595cb63804f1d5e09448508fd529f21284971517b938a5efc31c8f4325c248ecbab8ff1138611342228353317e0f4416699672d8e45ec128824922ee5bb4c0280e921414b864e2920525c20fdc95052e1a40a270c9c792a0a5af26fc27d92d725c14a864e289c3059a48bc94983f92336595c02792a105ee5822810ce73138562c68d889c330862714d3091b1138662c41fc902130b24142810d02134c246c4c5889c332aa270475b865f0cba43fc4e2995530b26d341bb8fe69d6f2714d309955204246c4c5889c3247627043ad863908720f441668eb7259a647c9019859049a466cb7599091f45480e01d81ad25b962c68d89741138540868d88e731385599e4e28439280546c68d89a612cce408413a89c508724ec412692f9017e466c97a98b1245d46c6caa9a609e9b26fcaff863913063d32b33da612cce27141a997bf317e46c2b33d95534c1483e4e2843913821d6c49386391e32483c9ed92dd1f52599a8d8c9c10eb64e444939621138a62e48d8940b1ce65d04c2c831f2406466c7d4993f27b6477a8d8c9bf0b1227049c888970a9e1d0487391b1319243147d2883d2d4962fe46388c128296986d3098bf138a620cc5f89c5246636d4d308f4322420d4c24a8d3916ae4c644df951116da4c14764857d230a369c6a488af2a12231c1fc9b2917e253d4c7e8f7b21d6439461e999f2f8262644df998f1b6a27145ab93192a222db49828ec9230a369c91d8451317257e4bb795c118ce4c947f197af1ad2) (ReplayFast.packedGroup 6 0x3ed40479a1b26064ce47ef99d518a246fc0f297b2b167369c5ab9af117e24f54baa98a71f0630f4c5889c7230a40b46a489bf18ce65ec6b49a1b240e30a4a1598b31a72448498193393382667cd78938d138167066da933f2626436498a959d302659d4a21924b2f5e5b34ce053b9a3ae4ee4b5e9762b16762c44e388c1130626fc4b190710d8662caccfcda716ae6bc45f893d52eaa629c7c18c3d3162271c4609185205a27046a489c5137e2db4a7a9511333e6a74c2b857b18524fa48229a1b133a66f4457957b1a72663c429885122426d3c9818bdd1e726564a3d991d24964c3cc9a9983267635349058d69287d6a766d398b118ce6a745ab9af117e240b49ea9755314e3e0ccbd9a1b1a0626fca8898b1240e47bc7cb9a751a72492cc9a933b29ea2db461e8c2927d244848c289c71a9235a4888967519de578ca3f931321b24c54ace94a522323534cc1992b25f75af49a85a9d937e15f4457998f138e23044c189c5112e20ecb459a730a2a55c42f29a9d2cce6282d4ec83b3539629ec5889c71182260c4e29af11382629c21892fb31fa420c35f82a7093e48144ce996120be41c4abd945f11ae236c4299139346a3e9c8de926927063fc4d7b9466a1076bc4c5898fd314e27049039082a3e7127cc5889c71182260c4df907128be4a0446b88db347a214c89c91f3346963f6c5398b1138e23044c19af1138226fcc7e98570d7e1d74a2e89bf31fa62c474a89c6a8bb2674a2e957b364a5b8ac7ecb5716da6bc44e089bf2a222fc4a7a98fd138a629c21898b1138e23048c28983205a340c6a48c6732f6686cd2f8d3922420a9c24f93031ad244449038cef23de51fc92599352cea3f34cb08db531324cfc98990d9262a5674ccc91191a9a660cc95915723f565864e0844b32c253c41ef9785233e6d147d1545d937e15f424f89c5086206d479c99212ab2689c126813728ba5c54d1e9899275d629ed7889c104de62c44e388c1130626fcc5386bf133a1624d1990712af62584429885133021d14cf693cf2a86428c39b9b031e0e1d44376913724366a1acc0d8b1138e629c4e2898333021afca5988c1133a55ec4299a6928be26fc2c49af11382615c0da8f39324210e4126938d34de3e8cd1e915d31323ed4151808f217646fcc7091953022615409c86370e4a4a42a59c9c71d2a26fac53d98135e227046b48da73162629c69c8d4918ce2d5c5f8975527aa481c6149a2d355e4484981933932f6271c46091851306340c9c69a671b6a626499f91fb2965629e4e0826f26a56606d7889c104de62c44e388c1130627144df99810d7e1d74c53857b20e2267445799bd238a55eca2f998f10a62144da78f3932426b447da8fa5313212bc84882b1277d66068908b5716da6bc44e089bf2a222fc4a7a98fd1b4e46148168d033162271c6a48c6732f6686c9039a5f23de34e47cb9a75249664d499d8d69222259d467795e328fe699ccc05a5f938e258c4608983137e15f441d90712d161b8c37585152c693f7e8c2933f1b4e35a4c58924b326a59d4c09933121b2567498a5aadb55a5282a59cd69230a62c44e389bf222233bc98997d521b240eca595af1b5e2502c7ef9a5f137e57fcc5889c72e7e428c83b9681130609d446089c527624e348378f4d36166264b609ac13396144427d869113266a5c7f982d1053e4af48369a630fe61fe4af651b3938e260c46091b335ce55cab45c9c727225a2a841c9c5240a4bec82f8431036a09d41269083276204dcb2b945d24d25894c0382ab2705697e7ef89273162271c4df851b23ba40442ad97489fbf2714d78940b31623ce4c908fdf04ea4d4c9c695b135e262c44e3940b1fbe09d4126907d35e218e4c5889c713062304a058fdf271a44dc4849b0b1fe209d44e293532762648479c9081049a10e483891c534be06f4a2d97ab2b020a7c8ae9ad103ba4a7417a815eb4bf3f7c12696c6ab6362c44e388c136163fc44c19081124e26fc4ce85892b621afca2f9a69073a3bd4d1e87cb34bd4e3690289c52ac64e327efc6393162271c4c18b5726326bc4614933d17ba40dcd16940b3242271479c9081049a23047ef9121124e340c6a489bf16da4044a88851b0afa22bc3b290851fae156c8ee996d36c2663c9b388ff323a686c7f88799206a4fe461e993133aa3e5cc129aa5138a4f24ab189bf0afa22bccc790110ac6421428d99211e7242041268439124e62c44e38ef11f4e1f2c7cf97ab010a6954c59910f22ba103c1e191c534625b2ca9d813936556a967d090c7354a41c4633896326a262ecc9a99b11ad24ce4c5889c7130623048c28d49218e41c44b18d391ad2660cc3453f9a7f21bac257945f29a16bc6c589206b0d359d46a6943fa2325294a1f5a61b162481a99ad33f2669660698990d9262a5674c0994a51b6a4464cb09980a6a7271c41d824d20fa549a99ad313262f59d498b90d8a447353488c9222a87f50fc88ed59d2662447283bc76720ed5a463a09690a8bb0d441aa945d2f556ab64e28e5335593f064be8fc0a6874d0c99a59c1b3824d4aa59d315326a52ca911d99926864c4c86c9315230a567298bcf1f26294cd699a931721b24c5491191851b8962c6c5889c334c2271416683e72ecd62c64e29a6107ce62c4c349af135022714d3097cd107626fc4e283e72f224b92d40da81287a))) (q (ReplayFast.packedGroup 6 0x44849358b5716da5444982931936d62fbca7a99371d92319ccbd932533ba23044e282cd1a0a35246d3972b1a724c0c4c186390eca481c7e993f3326a4cecaf1899713263c2ca8190b321ae23ecaae850d120624049cf94991f62441445390a1279a699c82455e3b162271c81f89c12e7e260c4df98b3138615f489088c1230a495c6828d491ad259d4af1931321b24c54ace94a522323534c9598dba8fe33bc44e94dd22ca4832b95c9bf3162271c81f89c13166270c2be88c1138a0b344b188972fe25caca4598db0c723c2c8af503fb166270cc2189c10c7262c44e38983138a10e4c5989c3059a2304903903f1b4e04dc24f82a72ab25de4923503f937e54445b68b5726324c14db58bdd207e3b24c58920718523f5cb1489c1288630f49859325316667746829931316a3e5cd3a91851ad227144e182cd24ae271c99c988b133a540c6338db529064cfcc97931336e664d498b588b937e54445b68b5726324c14db58bdd207e3b24c58920718523f5cb1489c1288630f49859325316667746829931316a3e5cd3a8d692672271c4e291851306270c16691f51a724fccc9a96752bc64c4c86c93152b3a604ca818db4a48f49a494a840712125c4aa21d8b1240e271421c98b3138609340da9443248e369aa21d8b1240e699c0da89c522aa271c46089bf0afa27043b28639130662cc4e182cd28862714c5989c3059a540aa21cdb5288626744cb899333a23c2c75f99ef2456622c86b88fb089a08341078fd51fe26104a555443938a09344df951116da2d5c98c930536d62f7481f8ec93162481c6148fd72b824c94c5999dd138e23048c2857d1ad244844e0863913062fbc21c89c324ae34146a491f51a724c0c99c933f2626436498a959d302659d4a2194d920765ebcaa497d518ce6b3c67786bf3092420444e91652e4a43c4d34885323fa4f6c8519ae302bd491e09b849f2d525564bbc924704065b6288ed8132bc64472a55d4ab33cd488e8908d4936e664d4b3a8fcd3256488abbdcdb53576369abccc9bf2f32599cc6558b3b16262ccbbd98572c22271c80889c50d7e260c4ce93c710a2214c4df9b4f1e7264849be91f2b16762c44e3977b202262cc4e2918f1382249c96d8ed71de94b6e4e0875b124e60dc9c59abb25b55deec5990112ef662ccd3e9011138a65b49028431059a62c44e39abb2746630c9ae53a393821dac84a880d274569f680898b3138a65b490289c1124e0a9c21898b1138e5564d77926934fa625431d88c11212102c4c188fab2db54b480898b3138a5aa4218955928b626fc2be88af138262c44e3996d240e689a808d8b33162271c4e289bf11824044ba49633133a698413a89830d7e55ecb1d972f34d2214c4289b4f138a3ce4c90938d35a263e489b5a61938a4044b1998b1138e5d24c5989c1124e3b5c77a9a6134ce56c44e289bf2222605a77ac9c1138e230486889830d7e197c77a5633ae9262c44e38e95137d5d2680889c52e9262cc22896332396578413a80551e9662c44e38983240a0f4446082cd29520304a949137121260eca078e9b29425eac15998eb074e5e52b19c9c531664044ba4827500aa3d2cb1998b1138e260c46089bf124e5cfc83b95ff214646cc4c9914f243645e4837880d0ff6509c7a65749ac6662c44e38983202262cc46089bf138218e483b914f226e45e4837880d10022024ba49095227a1d5ca005633938a62cc16684392c66114497e563397ba2d5c5f78f73138218e44938c67263262ccc58920718524cf481b9a2d32f64c7480896331a7261644e289c7130635a49029121118246146d392571a92490c95d8c3d364636d4d0f88fb2d6a2424981983b267267fcc8c933f32664d44bc6903b326a59d4c09933121b2567498a5633938e258c460824d130641c40e196c6ac23271c74a89bea02340444e298b308a23afa808c9c10a36249cc5889c711822714c5982cd137e260ca9686390eca15f445790112c226d842b1844911fe1e6481a9633081e3d9ab08c92736be22bc4df857d0a36464c8c19610ac6709344e2843913823ecc317979f24b6429cb199203006a04ac84097ab2ba55846b08862f238162cec59968b3162271c35f9af11382615c46089c5137e2674cde957b10a62144da78f3932424df48f9568b938a62cc21898b1138e23044c19af113820a9c24f968b240a4cdcd56812f07d669f4b4b8406a66f6bc44e098b3266e5a2ab4bc9092d2d5a2ec589af1138262ccb458d391a922d5c5f8902d27aa5d54c538f8318ce65ecd0d91212606481c6148c3d230a340c4e389bf16da53d4a88857d115e3e44cc7924b326a4d54a048db51ad24444b3a8cef1f9a51fc99f931321b24c54ace999922324ee46a653559a7230a45f889c11a0662c44e28b5717ba3ce49be947b2a9664746da9355330635a49ac935b24165ac47e69342a773660c9dc992aad17271421889c71182260c4df889710765a2ca0498a904ea4d4ac54c9bf0b0e27144579a730a2a663ca0198a92ae162cec5889c7118226fcc59899d2af6214c4289b4f333d54a64e295632a523e7accfd8b1138e62cc35f89831182667ca59899d34d25cbc4df89c50b1235a48908d39314e30f45ab9af117e24f544e09857185250ac6d397551f0640b46a48bdd1e72648421c947b271a3dcc7e79ad1347a457487a8db53132) (q (ReplayFast.packedGroup 6 0x22a4cf487a31312678cb0e8fa130223c6c9eb9b5cb0274ce4b3a933f3026695cace555b915220c48bf559dab3a422c86c5b09a7566c22af8c03d2ff95596a2d9564aeab5d544e25a53938a694c4e095f12ab62674d2e8439211a094c7fd803d1306670cda683c10b2a55e43a099db0cbe428c75c59c3938a57c4aad9a53087242344c189c3133a670c75c977322954236aad95f134a627048469ac320b95bf62ca96fca39b6b1c2dd910eb323270c45789c10a366644a8f879929824732bc7d78f138955e60b082cd2af24a92aadd5f12ab6674c903555b938a10e401e825334a627044e1955b016e02ec2cc80bd0a3622bcb1b974d2d2a48bc91d948f27d63dbc8215637aab602dc2cc89c52be2694c4e092072c6e696cbb3504393821d94821862d216661fc92d504d912a448ab1bc9c3124e23043b28983313258daaadd5f12ab6481ace9c9c534b65d02b79c03f299947364e19073293e410aaadc9c534b6556aaf8c9c52be2271c1f78353094e43f27e4db4d138a0f04129803d2e8239cc7e4803d11560b347d396192aba0c548e696f335293f268cd80831f92674c82656f38aba6c02af8d0eb34a62704af889c52de60b3492b89c70ec2462c6b48bef187a66dcc1392550d5218e46a483532242671c6d391c92be2694c4e099c70c72609c4e296f3059a1d8432a905b2e6a4e7c7d294f7118e3c2c8af8f790cd26d1a8e4cbdd04a600f4bc597411e1656cc8e488c707ee0fe409c992531e24e7cc9192ed16da65144c594072dae683c69c997332165704afa8d0533ba4c0ccfa993520765f540e08f4719dd57d63cf95f4ade72714b7989c7092a6072b79da531382270c49395f12de6146c3b083c1304e4754a96863924b66574129803d23024922a10c9c311522704493942133d2406431c9b11302243142ac980d2585671e4e389c507ce671aca2d94512ea271cd2989c12be21d6c35491d50c72439c9d382cd2f8e5d0478588c727163e843c3966b2a621954bf89000aa6310e401e825334a654c48e4813920b24852c01c9c10eb658ac31c898913860b34ba08f0b118e5d5cc019172abe357c44e259d3b3a60392b23d7af2c8e6b64bd74fd781063f2407580e4b5b33984d6c8fd6a3470d7c8d1551b8756546aaf8c9c72be20fdc1fc919d2f7162468c2959cabe35d04af8524da0be4932ce3c9c7338e6244b3b55f1abe2694c21c803d2bde270c4e389c132aa48bcaad9767247616643b2851b2f3e58de4e1851b115e46549b996370f32410aaf8da532a5a270ac78d8f12be16b0e09c9774b5b36b64cb15491a82a0704a485547ae7e50b49e5590b938e0d4cc858c03180a6114cb190c3092a6a340d783bb2c4d6c4ed8989c4ae8722bcba14e678572399ad09c9c7092a0704d0959f59b6a4614cfa4f4183861cbc812508fb22e423ca604f479e8e5bfacf3c8a733cd487e90f8f413112551ad89c449362544763b2970aaa8f551c88e590f9a924484c8753e9acea447699c911cb51f1664d475375aa9a4dd2a61c9172e7e5374a615871a43e61c2ca6c83b329960d68409834b4a7694c903537596da64cc9ba93e8b53f271c4b2967aa1a306d4c59927736d5655e126995724553b5ec4493393256551c88e53359a06660cc9799f931124cd2856c9c331662714bb9974b211242b2c58c76b34313c56c5989bf1e2a6452b9ac9072e696896c5989c311521e8cd009a251e3540fe6819983325e67e4c4499f4a66b4ce499a575587ce59dac59d8b31386610cc5989c32eaa40fcc5889c7138227144ce8ed7059a260c35f863921a25d54c5889c713062674d4f50d191826124d34885310a24f6c86898b1138e230412689c53166270c81f83d1059a699c0da97ef3586690cb7b50d19e164342baad8b1138a62cc4e1903f059a5d544e388c1240a260cc2c941924863c2cdb581c330615d56c598d051386495c6338b5717de5d549a68ec918524c749969a2d32f6461481f92051ad262c44e39859357a6c8c7cb9a75326e2a3cdb592890386369ca9393391a724c6c81f98b3138661644e282cd3162540c9448db5357564dec5989c3207e3b2490289c530b22704a0c8db51a0a495c6338b5717de5d549a68c29263a4cb4d16997b357a6c8c7cb9a75049a10e48c28d693162271c4df99371a724fccc9a96751f9a488c88e947f1b4e33bc15396a9093e04dcc889aef0afa44fca2d93f7324e42047d59a7f24a14c6e9f9931aa8332714bc7c2cd08925e3ad5dcda722396af6921903eae5704acb6c4ec9b162481ac9bd8b1138e260c8fa5b6b849a5b1a81fd8b31386610c81f89c136d662c44e39681137d6dae81f89c124d62d5c5b689bf2a224c1498c9b6b17de53d4c9b89c53162271c126843911823b24c5989c3059a495c6828c6732f64c94cee857d2e56127c4c18639240e3f4c7cb9a75357a34e4d5d89971326506497e91451b6a5c4cd0f8d692446235ccc6947f20e233bc0e1889d21a96aee4e089bf3162271c81f824d3166270cb95849f240e6af469c926b16ae2db4a88930526326dac5f794f5326e3b24633997b264a67746828fd31f2e69d4b9f89830afa230492b8d69357636d4c6d9222b57b62c49038639138e260c4df857d138a10e446098b313860b3444b883b2a4e506497e81c32b7e5c4cd5e90d4ae5726fcc5889c7207e2704c5989c30afa) (ReplayFast.packedGroup 6 0x3b7c9f25b1fa32a270c8a087c90f961254c599b1f36c259fc8445b61892a6072c94c9c3092a07044e2902706a6684c8e7941522265a344c588c71f4e64a44e188af0b2a22141e1835335226d9491c849503822714b6f808d049e538c09c9a592e1e0aa4a919b613196238c91d843b1e1964a6c599929108a6074844552386fe39c47489522a6eb2db49ba51558e5e5032d91cbef17ba683ca0389c118526c8c8aa9646a9336ad44539498a113262484498fab0136024829843b1fb9421e3b58761210d522e9cf948b1f4a18bc9b854a3b16626fc28a94a2ab7f15f44df5607915662ca90fc76b0e52421a773ceb11dbe3b9c4e856af938e260cb575393a726271ac38d871243d4fa66a4993522424c0c9f45ae988926ba2b41da2d355d4e4e4c19392aa57271c4b1952b2d0553e64e386bf130620ec4ce93c6ae5b6044cc852b188726b2a7bec0bb1f4e467414f8f7d138e4ac47d397ab233a0a7c05d8f7d271e231c22889c713060f0485890712e5a0acc1669b4d049e02349a3907d31aa4a4c13b84351faa0e1424c94f8a5633e9c4c1972d256202ec8ce829f1efa5eac1e0960721624e3c4639563059a2704adf91592036657401e843927f604e4bfa96032dfe4204824833b120624049cb8fb12d8a42bc4cb89930fe24bfc9ce5159938253749fd572d8782070c0e081bd28b65eac14f938f2162231c83852b1a33a694c4e2824f1ff60f04046956d093a1264159938f256253e44e094dd27f54ac6d29824f011a69644c1956d238a231c83e9070a9f311442cc83c1059a09ac13b94f925620b349a352b193a24ac4457972ca5633f544e883cb256245649f24ea59d4a60bab97c1c3238a41c2d7cc8c135f1497e9b58853278d6be64e2899d29d2270435f898334d26be44ce89830d7e69a4a7489c10eb60234d29824f1d0255b4b5781b510a2214c9ed925f21463e9cb975af9937e62cc9039681059a211c126843930a26be494b5b13ad2a6c4a92fc9830c66497cc6b4ea39d463a7c0f8572f811a55b4740945b2e5e4744d1c5239b4a6481aa74d4e91182481cc598561138a0b3422889bf0af61d7435f8983133a48e4cde99cf206a0704c559005369a0934c2892930cb644b432c865527a6091c8e5827727a24d1c21a847704d655847ea94b1316622a4ba887a32c3a26244e28451137e16242b097c333ee0ea479f95db1f4a628491388052fb953a635f9a53011a1d744ce824f130640d4a748eab2ada04c40f88ea3044a544c11a9b0ca4bf04e492f5035918269a2a74c215036a07da755cea51d554e6eab8939b0bc158c66779257295e4cb2b9bc0b70479459ed07954d17ba6d3c5ac5745816e5d12d26d33d345a3ef4d268f80af3b39443ae979ca1cf694ca3282a128b53c56b8e92a2b1e73e84a6098f2aca35484738945b2ca23e8a823da53037a411acb8d45b32e14dce8ce80e49d573aac0f85759821a0eec0725a9f8f8220ec44a99a2a2b744443e090270b2a0d5c8ad9a40a9db06d4a76506396da30a473097af2a9a626ec72989aaedb06f4bb65255b596417a81bd0372856694c6145311a6224c8c92a8c2926796d6601b9b58a49b10e401e815caaeb097401e8439359655d492692dcb44b0b34925564797ba591abcec24f1c9246b404085632a79604e0468263093a07dab3fd8b313121e8c4df858910921af4d02c55f244e6814b3f53edb1662624cf4940d137e15ec9f688ab30263f449cf93ab2f3a5922a6bd8b313861e8ca6b9667344a3ff2d8fd8b336e2270c45987a3137e15ec41898d32ac26c7cbe190630a2a6a7a855d8b3108e26044df90ab0abe023c43583a906fd3bee2c489beb53f4eacba85207937e15f4c599207353e3bec4e19207124e62ccbac88a90f4627144df937303823becc599b5b1e2a4be4b7e827121cd4dcecaa99c51cda1daca8f93731f16628c3e497670aba459ad4fc9c7353e62cc77d975913865cdc3e49584a40f481c4e08efb138662cc45489c5137e09340e08f15338a6554a85876b1fd6158428a89892c6253a43188637206a56a4b0e96411f413c560e098b336b64be413a8f14aa8726fccf69542b113090c2b096e49df762cc4e289bf059a481c77d81c131124d5ccaa97b9245615fc3b598a32ece5f2446393c1282e6afc4c5898121856226c2189c0b25740ecc9598889df73bec4e28439137e1624cdb9207059a62cc7b69019240e3db477d89c5087226fc2c482cd3166676c538981927de4344d0e88ab0cee158486559dbb3b63bea80cd01933d218e44c486a90eb65a4437d981927de1e84c3a59dbb36e26fc3a0858933b53beec2189c0b36f481cc5989bf336e3beccaa97b9338a15fc3b594169df7610cc5999b71df63c0c78099971381604ec5989bf0ec2505a9f6d8b3137e15ec9f659b7a40e66dccaa99b7240e610c7b689c5059a62cc39787330e525d9c78590d1118e45cacdbd20730863db44e089c5059a62cc4df857d336e073cbb38f0b32ae231cc2d876b31466afc4c5893f218568367818f01316626fc8df9a0c9e2b62cc45592331e296afed5f98b2a20f1dac1389512b3cf679c8835889b11267e4c094f1bb25e3c6ac14d3f3305240ea78dd25736e5508673c89c2a01b0c5c9b1900c9e1b2714917929305a6466a8dac9c507f246d2873c9c121ce270c49386390eb61aa478694212eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xd4494089c706ae6d94d629708a5034674bd5947b138249ac1ab89c525020234db283512aea577c1ab8363208e4674c249b65309d577e4e394db113a577cc275575b4a60f04aba5281938e23044c19280b6cb0704db289c6ac2f4dac8ff5575a56200f421c89c7011a09341ab83552f566d94aba961706ca3aecacf8e8b26e5538e24a808d29c60dfc7678e912aed6d960e18983278d3b8624c81f71dc20dfacc8cecf29c53cb64e8925d06823cb2a4ac95d138d49e642389c69efb42c44e3903521e20dfa858c49506a60dfad02c1bd138e12541fc83531fb5672e4c199caaa3f02ecbf5548788a2521c89683f72dc1426e127909ab397431c93d564587965912b57d2812d5e51c2854c9bf215262cacb8d19d2f5665c2d0cd23918522db4820942b28f6418a97ac8ab0a1a15842f1511d8afa44728edd9e927b55cc67268e512e62271c8cd8e5323b55cc67298fad1ca226745479731137e62cc97a950333e623044c083f71d8a48ecd0c99cb33e648ecc5988c12a063eb4c2d951f21a26dac0e1940cb3972704c2189c32e96402c3d190c70c6e41c47d099cb238a6812a8fd8b3130223044df857d115639b4d5f951f0a1a628c847876b036a655ad0cc99d049a26044608a8f2926070c91590ab2d8e1dacd0c599da82e6672b98d7311ca6394497a57319f5a231c1fb8ebd1d8a5cc44c18e53078242c48388f411efa431ab98cebd2b2e0fdc4ce8253151e394c4e187c1115e5cc493c98bd036a2704a4a8efd3321525612790ab204a52544445731938622bc75e95970f823b141fb88c7354202341298a8f1ca6260cb988599353e6d94a5d83812a5a42c41d283a1202a41c4a17907cae63260c75e959713861f047268e512d2a22bcb988ec507ee231c5478fad1e8241c4b8790b1349252ec31b94c0b3235adccc85b65a92a1664db2590db21a5ebcc4d9308b55f392472891e69daf6dcc6da91851dad525604689c7233a52546d380bb113a2d644ce8c67017a225454283c72f564bd405b8b6d17ba40acd298c2926324cf4d169aaf1a06270ccbd8d69017602f469c808d2d2a3af46da8381230a0e8c1d48ff732b640bcba9924b1f2e4cd49f495852a9552561f4849f1d825252a48c3c3017610e401e92b120be0c148ce8ebd252d6d96db2888906ae2a3ca4889c6a15b16642ca823ca157166439a823ca8cf1dac8f69466b0f316642ca823cb2032714bf597bf2c56610c4e05aab9f4e5d2cb4657eb938a444cbf5992935560fdc1fc9900b5576aac4e1949f31664b644df857d0f4622a4c3c888907861254a7b97bf06a642ac856564f9152593cc0896f92c36157c047886b075247e2a4fd23b245d5faebfe911326c254b44e157fd938a444cd29824f1d0202dc0468495007a0f048c08e992ffa5faa889c9c52f7e602c12781c12226270c45789c52ee6527c9de898331723bfcd8c8515218e478277fc9c5301607044e188af3172444c46089831dfe5dcc9cf98a1227248eca6092eb0a2a200c7d091752a2a02f48cd922ea5d7270c45785d70ab63e847d392eaa3c34784a9794e0b1731dac3ae9612a93f3bfc88989c52ee6602c0e089c31382146c4938efd293e62e4bcf995cb173270cc0581c1049e270428d8efd36323bfc7d291131382270c49388c131716c664579b192326166411e549f93862704493851b118222bca4f9153298266448c99195273e3e943cc9b5f2eaa413c49a8f752b753bf63b587612c2564964e089272a5a18e43b2992532b93bfec0581c1291a270c2878eff1dfa602c12788af331e55c4b8e8f25251a6d94046922ca51b270c4579073138a602c0e09515017a466cd55548d8b321654a8a53bd849e4ef4a46551f9386143c3d188af124e547c94692b72982604479299bab017444c4e189c5137e62ccc94857d2ee623043d1974b130248ccc0589c53252270c88983f920be443ac05d22f24765d5c47e980b138615f4457998eb0174e7c31b90bea21f26fcc59923313021e8c460857d115e443c449889f2cce64ec47e510fb1661e8c42388c1137e15f4457910f21c63facce24e95b1661e8c46089bf0afa22bc74a9655338a3fae3b58feb2306200cc05589fabfa5584d008f05313d444e4e291131386607428d9239092a07044e28765306e5efcb158353124e62cca0a968d23ba5b7c1fb83f91f4e3e8409c96e12c9268ba889d92923aa0d4ca485929a40e502ac0ec9c52f7e607461e992918ce2fc491c8495038230a44e28353282a444cb4698bf07ee0fe46d396e12b7e61ec16998b3247230a45b69863267a4104d16997b1a0653d44df951116ae3e447cb89c3115e663c8c28db5355e35a43d1856113125d44a248d39249640fc9a88c532cce4bccbcc5449931220c4afe9448b03b1254c0e5929892a64a41a9981d138a48e424a81c12d1a3e9ca0a88c7239e262cd09911313361ca44ca872f138622bcdb2859523da44dc31b9ab131665b7c046824f027207dc7c694b7118e270c89b8637138a3cac7d08f650f3e238cdb6843b1e1952de1e094b69f1b02347d38595115e0f04a5b855b1f424e449fe94e2a96f52dc9d2953d005e5d1ad58c8af0f466ac42b0989711fa5f0c9d2891d1f0a3e32c94c353138a64a48ca89c3268e22bcdb28595247212540e091cf2d1a6c7c046824f2d760f04c76936f006607dc13b955d01ca) (q (ReplayFast.packedGroup 6 0x456c1a9981722b96cde8b6822d046e1dacd9b826f294648e424a81c11d020f04bf593871ed60d6c1518e8530da5e72a51d8b33016528cbb98fa9211142a645789bf316623048549417230626043d18805273e451c47e5b3793826cdc2b18f6b2fd545b64ce896313061afc460916cb6a70d74da956c9886a5b22893c24f224d63be2cc857d2a415bd607285ed254d395672a8e5b1cba5bd2c7bc1bf037a023412783c120be6a6ca2d919d31ee63bca9080332aba531c2be80e50bda55c290cca8f108e270c91c883b06ae62cc04696df130648640de81bf329268e49c788c72e5d486690c89c5247262cc046824f1d4a428e01e843902d1486690c98b32036271290cc9c510a6214491c883b316602341279219214620ecc59835726d60d5c41d89c3138a48649308c3d03b262ccc5792392dbe47149c9909b16da618c9888c29267a319c24f8da71f4e35a40468d051a7251dc8409257078269acbcd951d32e23ef49e1997b1b6a4c94cee918527d240ec9f997d52f5e33bca1594dd2a894dae7d3808d049e48e40f99a3928b5428e85192392dbe47149b59284a14707cc1ab98b321463eac73d89c3037e49cc228808d078a44b4d46837b1d7a5c8c8f5945a9cf706d4b9f89c31f5606fc93981c308a262cc046824f06ae39ec840972306fa087c1148e87044e43840288f9f1d7a44b276ed47722b94386c59808d21020dfc1dd973f13063eac12789c32c12438476e96451dce3d648ce99ed047d4386870929f0ed6522273dc9830386270c0259609067a39ec19f90e1253e08d4119942f0c7608acac35723811a270c8408fa306fa5c8ccd48ecca8ef270c2289476a4c31144c59808d049e48e40da826f24c2081c102820303e6574c24e90812da65e82c57c9833166270c4638949206a0234127923903e606f40df98aea43348e4c59808d049e07ec0f881c3130640d2930c4ad24c14a164c190c72509502ea0589c524324ac4935947b1381486690c89c729c627144ce9ad320be51eca71940b138a48644e3899d138249acd6584391e8265f4a4b92212a06537c3b5923b130618e4b1e9210b5a7502c7279aaea433502ca7181c12432393c05d80812ee26b4c1af91872eb66abc90f85630e5e4e94a3d95771f6a538c399940b138a093c0e090ab359a300c4e091d50c724cbc16690491e663c2ccb29b26a433502c4e294e303825fac166921923360fdc1fc9619361e5b84aae87331e165b7290cc9c5059a5d9a825d04b24316b2ea0584393596538c05d919d24aa5cc2819d033138d44be4238993132e44bcbe1540ba40e2714a3d940b059a61144639766b08b3014601947b1382481ca0598b3131218e44e282cd1e1606bcc228ebf2a061134a4e991933a2577aa71d4e323ea474c4e251f5937e5fa4c5951d3a9c651ec4e0926b23a6270c8fa97eb1c9e6abc7d48439007a3f74d4889c1232a1f24c0897c924765884d1751f5938e47d48e989c328f6270493594e328aa51bca8d9b19016e631ad8cc24d1dfa146cd8c803d307a5e2c7d2551b938e538ca8d8963130649eaa8dc9c71076538a8fad4e30382271c41d9b64a3a7538c8e981c1138e20ecdb251d3a3a6538c8fa947b138249ac12690ad059a546c01e983d358a6024c8c82af06664d8cade82a329fd546e8fa947b138249ac126946f180a300c350869d29c6546cd9c962d215a0b347859ac52562655c3b58ed907ee55fc941c96b12de18e494194992c1d58b6a5f977123363b628fad4e32a3647d28e9d4e32a3651ec4e09a53049a300c41d8831107a20e41ab89c723a618e4b16947b1382271c255863932ae1daca8d9845180a300c0d7946f359e39747da92493636589c2479639244a51ccaba5627b2ae1dac4e384ab055e640cd29824d2c8a589c1d598850ac61bd4ba39a08ac5b55dcc8c9ad3120a505446383f908d25c4c939962d02b64a4a8e9db671382271cc8199570ed661146028c03035e6b3487e91cf118e0fdc1fc848f2afe59148e993db2e3618e47448e5d055e3b2c924962f0ac66c6c94786f50e5a557407f959a9d1355dcc8c8e89120a571a912c9c734a60fdc1fc84692afe5974b2480811f4e5a32a8dc9831316430a8e9cc05180606bcc229645359a6b3c13991d32a3648927ccc9c70382262c12691c5239e0d5c856926f1f32229cd5a578b9182258cc0454e3a8f62704a7198b3240e502cbc594e3138a481ca3d940b059a62cc4e0945528de260446086392eae51ec4e0928103861afcc5989bf049a5b1c79457579f4a4e7c3cd8f0b11fd5e2e4e381c132ae26244e282cd138e6b1478593572f1662ccc228c05180606bca2a946f359a6afc7d89577209218e4bab97bd1fe21e8c48499411dd6113494555dfaeae5c4c7f8890932816b1646397669e5315647819455237e6b5a940d8b31302481ca3d940b138209346028c03206a4a040da8f29358a4922940d47b281a2702d62c1b5316626fc12690d130f2655c3b59416a9c7538c4e39ac50386260c81a808d25026b3cd66915cb58b6b144e255758c721d942aa86f49f8324947e05ac5b58a4714a3d89c1359e6b3484094e3138e694ca3288c125020234126946f2aea51ec4e0926b049a6b140f395b2aaeb5b6409c83c107020aa4470939f1f625e6ad62dacf359a4a04046915ca9c74a04d29824d03820f04a71528186a6) (ReplayFast.packedGroup 6 0x5b0a8ffd40f23fd3f4e1ab8fd2b40b4814d02576db4a65db2d09d2053425494e9299934a3df481c8f754f7a40a53daa0ad2052829430e90290c2acbb694cb2e565fb4a6597a9c4c35b240a4e2278dcf1b3175699ed299a66adbf694cb6f4fd38552215cb655575a63a6772a39d4732ae95cae126972aaa9b2fbc4e0954d1fa54c5698a90d8a6df01449b75a2997e248e46148fd8b4a7694c903508bb4a6481a98cd20718522d5c98c933ca62b4c54902908aa9df53bc4e35219a432271ad7cdaf9138d497e92f89c6a15f42bc4e359cbb396271aa58c8c1138d503e4c189c6b2574814c9559f5a40a67d28e6d1cd138d695e9029a569ebb48147ae57efafde271a85fd0bf138d41be83789c6a1d748148755369a6d2271abbed77d138d661e9029986aeef5ddc4e35643ac86271a84bd205212d473e90291cead5b5ab44e3507da0fa271ada7db4f138d6b6ed6d89c6b6af4814dab5b67a40a6d9a98fd205263d5d2eba589c6b1af635c4e35a35b46a271a872d20521c96186c3089c6b2074814c815833b066271ab0ad615138d444688889c6ae7f5cfc4e356d1ada2271ab61d2052d855a36902968cac734814b1c560dac1a271aaabd2052aad543ea8789c6a8a7514c4e353e7a40a4f9a87ed20521f944e689c89c6a2cb45944e350c7a18e271ab27c851138d401680289c6a5df4bbc4e3580d90a6271aa34c937138d518636189c6b3cb25244e354eb8d8a271aa74c83b138d444e46089c69df725844e359bd9196271ab03c997138d521e4c989c69fb748147ed54ef933a53ba79dc5551e761be2902d20513894e16ab69384aeff424cb005205a40a5dfca43875d0d7e581c4c199bd1df666f4b038495290e023488989c329d20d4c76e4efb937e62cc77d94eb33ca5184a3497773566211c455879b301a5f0cb2783a91386503ca589a28a827504c9205113ac0e48e404699bd092a521c889899d049e0f041a99a8d29ca462442988512be20704da7956d349e548aaf8cf392be1409e09c901aa313581cbbf9205290e260c35f875d115e46244ce8887204e46548a09ae1118256e47c991ed227257642878803314146262aa93bb0df1444e2ca9486b37b66f4a43c1c1290e62cc24a9113208e5b82889d607240a0704a4398b32a2a02ec05e91132336394cd8b5487a40a521c4a3977f2c0e48e40e091893172514ca46970b1156260c127988927763e942b085dd1ec2584c13b884731aa3c143cd97c3011a68241d48f85045642c48978fbb29a54626b03918930865dca7bbc79b1eed4626a439205137e15f44cb8993115615848c485dd0ed66712bb9d607246648144e191132ee65d2c89c97c4a90f481445588472c0e521c4df857d2c4648cc4438893113e602c7d4912b3086581a895c9c32e961e8cc08993b0c6e44aac05d2052c0e211c45594873086602aa43c1c12a2a523405d888122264654a435991b3220dfa902d2053086581a902d2052fd5581ebbf81c1049a581c12681c12f7e61e4460977f138218e4b968495346e04e4d0494651eae260c3b28fc1366e02dc05e80bb233a466cbf5927323ee6cf415488fb360a5c8449e89612a266c6c38799e6b66f0704c279b3725f1581e4df98b33252581c46082cd30f24d5ccab9b6b1e1662c2893d56d2a455dfebbf91271d065facc5990e336b6587c46088ab130226fc2be90db1da643047328e6d223a449cc598e833201447688e8fb3357e1d94c51511d915615f4736911d059a1e6c43490f7237e17b49e099df20914476ae2911d273d41268249608aeff0704bbf89c09d07438c255961f224e2304c598981108e07047d480bf1d0639fc73e9653138209bccd0900b2ca6610c4e0500b93865dccba58fa10c6e402ca4f846d1d2a576c8ae83a91f5e1e8c89b9665273d594e87180bf2c3e449c46098b3115626044df857d1cda594c460862f30b6562c91d8ebf1385594e88e9abea1c70704c279127316622ac42389bf0afa267487183532ca60f0cd6490db092a5f448cd97eb33266be4d685127a1b60fdc1fc919d224e6cdcb5d5a4fb69a693a8d1c0bb23455cb6d2992069e773cec8a450af922e42bab0fc3ef0376587ab2ac9bf2caa62cab5bc9c32d6e5cb2d9bc1c1046e08b4d9b8275347664a41e097fd366e09d44e0822d347664a4d29916d07826d4c0468e81092a08dcb4096511ce2559abfed7fd007a3f5ad1ddb3704e209d48b68495045a08dc0e0960734a60f04da983c1007a3f5cd1d56078d7e2704c5999e926ae600ad9bd16d092a08b411b899d0ed607042ca9b3713860b34b039b3713860b348b68495045a08dc0e09a5331da3a041e0808d34123ac41a990b122ba3a34d3b833901ca39acb048ee92ff1581e4df98b3240e581c46094172b2a260442395e534b2023c045956b02725b647589851216e18848308fa5273e3b543cd865536764f4447e89c127de09dc9a384351faa52c2c28c2cd30a26052ab5c9bf3166481cb038595282e6964045808f133a211caf29595059a12540e098172ad616544ce98b32da223044df82cd216e41849cf8ed50caa1cac78986592eaa2704a088fa1246e3d8c471556bb0a210e41a9956a9dab26fc4ce8ed4b4b316544ce88472bca565424a81c134b2605c1a9837b1d1a5772d9bc595133a1dacd9b82cd2152694c8b6808d045a3a0424a8237133a))) (q (ReplayFast.packedGroup 6 0x2714bdc80bb017a466ca7b55158eca5452cb7ccef32dd54564e298b32a2a5ee405d80bd233653daa8ad48b0e5e195487e89c52ee20b340e0951521d60d4c87298bf13163c2ccb54fed9fda446aa8ac9c530ee5dc2a8fd51f2a295dc6c5997712a3e5ee287ec9c507de129c1a990fca917522c4e298b32f7202f47f494f6a917522c4e294132ee13d4e21c8f5320be5e1aa45d48b2ee3270cc5997eb1c920d7cbb893e31ca1522ea45900d0caa1d6c953905b3411457e333915eb4132714c5981c1049e18e4b9690eb06a66824b6f8f43317e04e4a3997d9120a238cb89955ea91761dc4e25473a8e6522a8afcf0b22bd40369538da71ad2403499c8e531c9e4752729d8b3138a0b347299771297e466cbb34e53a4ae394cc598d4916da52bc24a808d22420f04c439a073086271476d972d185243ac61e942b35223414c59825d17ba2fbc92e9a0f1f2e5f540e099d519de5494a31951d327a513ccb18b59261952be5b698b3295e5cb46148bdd2a9e4cf44e28b6d1db668b42ca92572646225485c98431a0a4974c7f54af99de58c4a578d052d665ae483258ffa64a4cb2729cbdd2a9e5cb4614933d26462714c598d491a72125404690eb06a6448461e93031ca60f04d8e95db257263fcd46957707522fbc5b69b271f026934d078cef28564d1499296b533ba5b54cea5b27938a5cb48758c3d17ba553c614933d26462db48159a2d28564c9cb599345341e6c9c5f751d5b1665cb47ab8353011a12544e28e5307826c7495c9a8d23aa579c0e0941ea01b35a48069675254e4cfa806d8b3201a3be492e96b926c22db277cd8b31df200f44e2843919de6bb43c792a73586197c32e8fdd2fae1f748b499232e416b0e2ca8ef919de4034d618f19247639ca78cc75b0c7233bc8069843259a3c64c5989c5230600f421c82cd35da1e3c8b587dd0e6e5d9cd6290a72eea3d7c1fb86a12f763b9494192051f316b0ec5989c535866bb4c2182cd2fae4e2c91d97c8ad732714b968c2917ba553c99e8edb345a65ecb5c817332b94976b968c2917ba553c99e89c517de49745f7972d31665dc44e294bf233630a45ee954f267a0974a0581c12fca3e04b1c8c3d345a50acae08c5103ce56ca92ecb6d1db6683cd16925d28165ca2d61c4390c721aec4629ac325213be68069aed0c721d6c77c8d05124e1654c218fcb2ce53be677c900d31662714bea835322e22db4bb894bf233650528b8c9c52e5a43ac61e9935316645c41a9808d092a6bb412e8bdd0eb635246148edb341e50ac78d8c29359e51bcc8e99d528fe4d049294f1bb2663c6caa881c129ee3a0486185952cbe4be41fb84a51d6258fcdb9947f33aa6394c7f99a5261a2d64c9e981733596a469c8875b0b2a6a443e5927530863f2cd7259ada1026294c8e82af0a1a54e42f39105335963fec59972d011a1254bb898fe9e3730a4730947f1e364bec92956c3a0a25b0a77cd00d30862fbab5cd5512d7164f6c9e86391df25c94b2493db1f424eaca019290b5db2714c599aed22e20d4c04684950382473c25298b32bb600f48ae9591214d6c9e24a835325716bb6b96825d0382549295cd8b3011a00f495c8f3922b94036c59825d0c721d6c4e289c3124e12541a9900d1386249c31c879f35da07048e7500da01a167432f87cb3182146401f9b2708720582806d649201a18e432e88c5252204e4b6f500d9f423ea4bf552758eb649d47d09703306d3f2e4e282cd0cbe19747e58439252628bc8064edbb0ee501aa52d4a51db6624498a52a7a63e2712731ce63254d4c16c31933d345a3ef4c4d9304a6eb4dd49a858ffb1fe652a72bce571cd64122a85c1b52a15549624a9524b247218442d936caa7b6dcc99956a7859e5a9a92ecc292689405604683c101c95d6eda6951e9c9f270ca0b81c12a3e613c4e194172fd602047278e492a3e070412792f90ed65d6c4e19771282d5d6e8329a9120a209dc13591952eb6640c80a856324ba00f4a9e533b9b4e59d499d933f9b6a369c8c2933ea4a76dcc929543b9a724484a1d540382725b7a8ffc24f2ed953567cf919d1f4e535407291ff1f46471474559d5b3aa502cc995589adea5622ae7d27906ae4de4c59504993860b348244fff80a23ffa7e9c3571fa6573c46f518384ba04acad952aba89a16cc9555417b166556e3d189c5137e22a441888972ab6070421c99552f7248ac2cc876b2caa69cca0b91832ece540cd62940332463fac31899290fee66e2aadd55b325227047b6962aaab726fc44b955b232a4504db889bf112e556c8ca95fd31a6535ab51c8a92d464b1cd75867b34a13c7e69c992aa67f4cfc78f9314a24f449c1bd5737849e5cdad03ce5f340d41fe24a907ea203481c8804e51817639448d64e539c9a394c825572b837a694cb955aaf9c9e6aba740c24f34a63a0298ad31534ae4c4a7f0c89d1fc1519e13a9466b007600c4e25651b4a6594288fc3ef240a447a88ad08b22295abea0796aeaeff00f4bbf541da83a4e6aa24c8a92891418e9ea9062a26719548995afd849e6bf29bad37534d94bd63b292f4b6276c4c4e25617a81e585c4e35255945a4952c79d81131e54836a07920cae8b093cba25ae9b5d2271281ac495206a271aae8d5d113896d66dac89beb1272314c49594db29a271a77ccef71df16baed759aa29ff7093c7fd56c38382) (q (ReplayFast.packedGroup 6 0x610c6818f97263a5ad472c997723ae397c9b084951a72271498f8da71ad243ac8ae8c3d010a3f3c7a993511b6a64bcc95567fb086270a72ec9bf1cbe39649b084952a3e67b472e83532cfe6044b868845347a633272ed51f0ac21d742ca8e5d1cbe2714bf289c113861144ce79048ae1b4d8424a951f06a659fccf6970d2a854d869b0941736e2270ca7b951f313e231cab085612ea25122c4fd49f26c2505cdb889c329ee627ca8f5361938a5f944e083ef089648baa0bdb711386505cbf2936113816dc6bf29b71138153dea8f98b32eb62714bf289c129ee39249b797eaa9ef547c4e298b329ee0fe446397e513820704127975b048e1daca46919b20a23ea4728856330ee547c4e297e513824d844e18e4f272258d439787330a2a3e84c4990272e65547ebf289c12a3e27142288e72aa3f5fac1ad8085138612540e0951f239e62cca0b838b2bb543f6bda98b2a63f4c7c4e2551f8382547abf2d7e5138a43f424a83530eca3f6c4e182cd0c7263bcc8b970b2aba39b4a1481c1340539b64df8e6d34e626249cf91cf094e0e448b788c7282963bea14857d31de563c4df4fdba1d63f6aa14d7e521fa50a42ca942527da129cdb389c508925f94a1485950ec20b3487e88ab34e63aa49f690fd28526d9c4e2844907de5f942ca82cd11566454aae994727cd3aa6a068639322a625c754856113123c147e896492aba1bd43c3994735663d5484b91cf1ea247149d453edafca50a42ca89c536ce0b3487e883111564fb4cf484ab36b6468c01e91b51ff25b0acf4cea91fa267a29f6d7e5285243ac9f65429938a50a4db382cd24ae5cb461497e516da618c99e932319de556ca039a2d264e392c87e8d6918ce4c7ccbd8da72d664424a9e90eb277554f64df94170afa3414a3f953d36e667d41f78449225967d6cfa90eb33f230f4caf87651e0a5c2c8b194cf31d14eeebf290fd115618e42b0876513123c1437a93bb03821664c2753bbae164eecd7e5b67938a43f44e181c12fd60d7cdb3962aaab743f4c2189c32ab65f9487e942503825232ac7d58f34055f96bf2934d3086270a9a6d0fd246658aabf2d7e5137e15f4b968c2917de57cca148cef1fb22d5c9a69a2d264e2714c9482cd24ae461472590fd1ad25fa4caa8db52eaa369c8758c3d1fb64bd4a158d0528fe4cb478f91092b82605cc8e5955892a3d744e257e9afca26fc87e97e92fca64a487e995528de4552bf2d9552fca0704d0159e9a81a67a44c4964927561e84ae29b15273d69ce87e81c303765032bf2c0b7138a070401e97e525f269cc8ed810301e2270cba096a72552466a8edd0fd2722476c87e89272aa94cce999943a9c97392c2cc85952f71392e7259b572e5a2714843824f038250a401e843925f2125404683c11d02405474596f5232203c4a105a73a1fa20c44e281c125f25ee421c803d210e093c44b97e934e61cbc39997672f92231c0bf9277345e3f24b7e5a03811a0d4cd01596f93863414cb75b579c9643f4875940d038618e44c489bf0ac26d5c4e197b932265fa41a9911f29ee680c9f6808530b16d5edab8fdba1fa12544e2940d2c560d4c0e183ef1fb5392e87e88ab1c96146cb158765342626fcd069003124e1e8c4c4863933c65a72725c9c31c9602ec4df951116ae5cb4aa898432a9a02fc5b65a13a1fa02dca125b57938a43f4b1583ef03766d5a96cdb5b18cd4bd62f392f4b58b023412e98172709680e87e91f9092a655e1c591ce9c97270c72580fb13860704cab4e4baaa25cb45b68e4b137e2d5ca8898432a9969c6166825d007a69c4d4a4e4b938a02f48cd82cd2ecd50a687e94291c960b344e24e4b9c9643f44559a03049a0704d62835725b2271446383f707f2684c9159b6b2aae55fc785876b215a262c4df985b1ee26672d62ce4b21fa22acd01824d03825cb44e29ac51e1648acdb59b392aae1dac856985b131649bc7b89515333a26fc7ab91e69c9743f44559a03049a07047248e4b1c9a5fac849957f338a5b1c85689bf138a1dac7369539358a3c2cd9c985b357e262c8614e6d915639b2d01da03138a58e41fc998705c60ba4a195987a1fa680c24a998706b64e24042838b2bb5661ecc390fd2b5a2714b1c83f92526231cd4484392336488401a923b30b6450cb1c89c5244248ec8cd80351f4e11448b951439386450ccf587c10f465574b819a21113a5cecc94910313165a8ad17c635345e4edcbd15173b30e43f4ad689c52c720fe494988c7351210e424a875b0c722624b2491732c36692ccf0944aac375cb4b0d855f011e1bfc10d9938a2e767a49ed9172a527271421c90fd038606ec0e499e920be1d6cb15863927b64a4ca3589c2ac732714b1c81c9038a417c9945639892a58e2cc3c1c1138a0fbccc35a03a1fa22acd015a4bae5a06ec24a89c534964584c9c8fa7040e555ad01d0fd106222548bf9a0313866dc48a3916b21d667a4c01546f837609c4cab5161b3da6c0288fd11f1389451e4e282cd228d61664e29859233549de93b8f0b22c143f687590fcb59f30a4a1599d51cc231446299acf28de5d1aa8ac2d72e6143f687e89c52a2a522c0e0977132ae4394399872f0eb6266c4ca8639316663b416691832f926b14785803d32ba610cb9899ef089a65ac966917d1d6625ec34e86a12aba274cb008fb906be640c4e850e5b166) (ReplayFast.packedGroup 6 0x422ec59923913821d8484589c3213a6a8c8029b4d049e0234a0794f921e24f1cc06964f078246aca7d961735ba497c89991c52d5a635cd2082fd0272596aa7dd4fb2fd9485ec59808d03ee485c10282071d8d422e2ca98b3211602341e089c3213a48e44e09aa3281e1d6cd7c93c7301a593c99993db20ae1cdcda691aaa11762cca7c8d3924722fbc8458c291fb202341e08d05138658c484e94ef1b4e2704d5189c516da4104d16940f2a2e6be49e38d4906ae6034b27933322424c0cc11940b349e513c6b491ab22ce4ce4b9490f532de64d499d967508925294c87948133aa62cc4e182b9011a0f044e284af302e5e4aceacc3d33aa547472b98a4a32f270c22482b9232d53bea77961521f95ddeb9f9adcac2b62cc1279a53093e02344e296152eee46541e08431054e3f0cbfb95191da24e140e19975252d614eab69852a47362cca7c83c12472023484e940f35464f1cb27980d06ae545c4e2903522264ae4d4d99ed241a3e9c1279b4f349e516c8935333b1660f041ab94e93591541ec599aa32a0d6dcedb99332af1f5e3c99d5165a6c24592ae7d3612b9d53be9b094eea9ab4d84a6a5219a6c24862d7cd36135f153e69b094f8a7d34d849f4525fa6c2497a857d361215d585e9b09616a2cf4d848b389c6aa8f4d84aa389c6aa574d84a9559cba6c2672aa58d36129615abe9b096aea81f4d84a075107a6c2441c4e35a9fa6c26a7c4e35871a6c261c2847d361211e271a8e6d3612399530e9b094c3138d488e9b09222b29b4d84ca654d9a6c253644e3567ba6c259ea9e3d361278d69269b09a49138d5fbe9b097eea1934d8486489c6a0df4d848375369a6c24da2bbed3612ef964a69b088c1138d5dde9b09776ac874d84b2156ada6c25ab283ed36120f96d3e9b09b4eb5b74d84d6d5517a6c2545ab2ad3611182271ac6bd36131ad506e9b0941ab0674d84c195615a6c25852888d36122215c269b09708ae7f4d84b9f56d1a6c25b42814d36120515b169b096c4a0674d8481955a5a6c256944e3560da6c25832a87d3612a1d524e9b09492a8a74d84a295a85a6c26a12906d361241946ee9b091bab5bb4d84d6e50c7a6c2431ab27d3612c9d40169b09004a4f34d8493c580da6c26032a34d36128d151869b09460b3cb4d84cf2509da6c24272a75d36129d553a69b094e8a92b4d84a4a5113a6c2444a77dd3611df566f69b099bcad0f4d84b435287a6c24a1ab03d3612c0d521e9b09486accf4d8454789c6b5474d84d5158b3a6c262cc4df89c524f215f445595172cce465416682d12efa59544e199292b0a33bc3d197c30752440413a90e8a2034d8488998b3138a0b344e191012ea236d4681951718ce481c614931916ae2fc49ea9a2d32f65f54b418d39137e49e49d9889307864bbca438d69230a47bcc9d947f30c244e4a4f974b07d6369cc388ed723f6694c8ab574ba6c262cc4e282cd13865d2c169905f2f563ea4b6582a93469599ea81966726c262cc455927925ea41a4889971320e226fcb1589c10f4615f4a8b927f2c0e521c0e19467245544069b098b32a2e2714166992913865d2c4df92792766224c1e192ef290e0b4c83491010896502491a993b245e417cbd59a3f1f525b2c8e282a9238668d2b89d36131664bd4ba589bf0afa49e488997132a0658acc309a011382234c31b912525ee42fa892d361316641a493c89bf0afa22ac3d19125278e581c77d949522262714c3094671ffa6804480998f2006143cd15963b1056413ad1fc9c52d2a5eacd1f5713a47667ca892d36131665d2ca75946128d2449297ac9c325ea610c4e052f5a6c262cc8899069138a18e44e192f52e263afa97ad361137e62cc2be92f50c721d9445592790ac241a49cf9a650a26433cc5989bf0afa24144558765120e4344cce50cfa19e3cd4cbf90c6a6c34d841a99a8d092a547c0e4808532ad547ed46951f1cba67b47ae961d1f4e0d4c4e2919b28293d769b083532a3e3974cf69a8d092a27147ae91cf351a3d749b0951f0b361af42af922723f1473e8e788a9302245fc1e190b12d9602149fe8fa1272e3e9cca79aaaa39f6a348e7839321d62714bf297df1381473e24a83530382473a7aec353351a12541c581c1239d43ae1a9951f21d66a344c484951eba5f6c31895cb1fca473c1c9839132424eacba8955cafb70d4c24a97db351a1584455951f2ac2625c9b083531cba67b44c4849507260e2c1c899212c3a55743d1886b1e7a3e947bb95db011e4db4d8457db8382473aaaed51f0b2a6a3445585610eba175caae89c52fca5f6c4e05921b51a0e441c9951f0b2a22ac2b0875d0bae55744e297e513821454bed4f5d938a12547ae4e5d938a5f944e08f391cba64849b08e5d1cb641fac90d9211f45655ecab91f8b51b62cc1e081c13519568ead19198b51b4d84c59808d092a0d4c1bf9a8d1cba547c4e297e51382473c1c48e81340a5d6c7ad986d2d1a5fac93996709cbb3974b3f81c131664b64bf289c1332209d497c5991afca270472e951f332262cc4549233137e3ed4bb78353317e5d4272ed361011a1254d8e599193865f94c2189c0acff4d8424a967f31660d4c1519216acff59fc9b0808d092a0d4c1e09990acff5f944e0967f16ae39745ee951f137e3ed41a98f172bf25f945f88f7327aa5cb461489c128f63984d149a2d32f6)))) (q (q (ReplayFast.packedGroup 6 0x503cd7d81c329256beec599aa335f55a1ec59968726f2093ca0792872be65b1277bd8b3016e09d487d541bad0e4de4a0d8ef7339554ae9bc940f2d0e54accde9286aa3b431c9e35745ae8a5474d3582ff235262cc1e080b726f2093cd6496ad06a2516c8199708a35362cc1e0824f011a02dc8d4974534d60bfc9bc8f9b2d5a50e40ec90332e1169aec599a6b049e0f0404680b701ca03ac0779181235248fcba2951d138a3f14d80973705a25cc2b9bd8b32a3a6a8ca2d9736b6034de4a0793c721925184a759b009f8b62ccd518fc528b65cdad35d8b30782093c04680b7230246a4a8e9aa3048a516c1d19a6aaa3b62ccd5183c1011a271405b824f2c3200cc07280ed21f55d16c5983c1011a271405b9379049e6a8cba291a905466c741d19a6b2d5a127424c951d21f609b479691a505a6516c8199708aa3b62cc05b827921f557ce0e19032ad9362cc4e2824f2d915d16c5983c1007a5d129bcd8b334a630a41278c3d3546319c046937917de3f64af9997b345a3ef4a03951d2d9a2db405b83c1266646a2af9d4e906ae57ccc3798b3187a694c614940b26f22fbcaf98bdd2a9e3e04a1594e924f260a4c9a89c1224234e46a49aa318ce35a41ab8b6d2eee683c9819933359e55fccae80bd017659f4873990f35e644445ac93512f1e660ad79d8b324f235a4a749a532be60d5ccae967d017602f49bc940b17de2f74aa78f81187a30a46a48d39224250acbbb9303305264d4bc789c2a1cf53a4d2995f306ae6574b3e8da726f249e4c1499351ad259d46a48d3922422fbc61e8c2928162f74aa78f8128565ddc9818fcd294959f6c5980bd138a127cb3e90e735e56576af9957f32ba4444a79595dabe6270cc5994e9138a694c046966706ae093c1e09333230600f47fd995d2b660b3480a8e772caa4574956908103be51049cb94d4aaff62cca7489c5011a6a8c1ab824f0782460c01e8ffb32ba56cc9fd90151cee457484081df272e55faaf9d8b31ad253a493c9829326a694c614937917de3f6489089c51a723524d518c3d2be602dc5b6940728565ddc98195cf26f253744e055cfab9e54b499d95632c624672af9d8b329d249e4c1499353546319cd298c2926f22fbcaf98fef281630f497898b32c9e4de44e0980d285a694ca74808d138a599cd518357049e0f04b9f9add1dde070c1228ee104da09e4d50803d08723a64bac918113a25e6c0d197e2a5e32db4a03942b25e25acca1d52f1b1664de44e087652c9e6034a16808d2cce093c1e0973f35ba530477781c325e247349bc89c129d2573cb9f9add1f4e35a44e2933b08925a54ae851cd93861f2c8e698c0aa5b4de4a965777b1666a8c6339a53185257cc7f7940b2d675acccee96b519de4444bbb5829a9d20d5cc14986f316660a405b94e907824de44e0808d1a726034b27824f285a5cfca6e9add32de57fcd6398f2b0df62cc05b83c1011a2714127803d1d323fec8c092acb05362ccd2994e926f22fbc4e08d393546319c614940b187a2db4a03942b30522f74b9f94dd35ba33bccb795ff2eee61bac14d37916da501c5f789c129d234e4d518c6734a630a4a058c3d341e64ccd67982929b25e345ac9350aeef2d6483154dda9ba5dda9bcd379026262cc4e29a5326f24ae40e1808d049e3a9485152b9b1664de495c94e934a60234b338357049e503c91c945b206a55b29bcd8b329d20f0495c93792036271404683571dba6794a3b92ad21024e5ccb8921931666a8c76e81c321364ccc1e0808d2c9e5184a6090c72cce22bc3e58515110a55c42d9944d305948664e1921908a20b3409c8e97221a3f4aa3bd8b32c9e3b74a3089c53546070c84d94c1218e4ccc1e0808d2cce093c01c9477115e1f2c9554edda9d2599c1ab940f247240d4c5994e9138a6a8c95c945b2136093c1ab9a53011a3b747469a77047a62cc457933307820234b33980d049e16648ce8fab35ba6044955c515110a4aacab852b9b1666a8c05e824f047a62cc7d3940f2cce6034a74964f218e6a144e2835731ed4de6c5994e906ae4de280dd8b3138a406ca74927935460d5cc59812b026202344e283c11e724ae484081df34d655fa9a8d8b326a2626cc835a85b50a69a2779cef30a26423a777d8b33546694ca7489c51a7249e41ab8ef31dde3bc4a078c291e12144ca7d80b716da618c99e95cf247246748c193cb2c62501c0959218ac6362cc4e18d691a924484682963126060b34d298c2918ce68b4cbd996f326a6ba499d54fbb16653a44e28f0934a6503c1ab92391f4e516c1e0808d138653ec9999035358a3df2978d8b33546093c1228513011a4bc49fa903110fa5bccb7a4f098f965334c599aa334a653a404683571f4e503c127803f1e124f7c3b283c1266648e4a2d909b1cf216b49518119206a614a91cd8b3011a48e29efc7650a324f7a91cc3c1206a6a6aab2d8b32d2a55948ce5aa3b54648e484e9af9281e4f1cc06964f2e2e3bc48625717b1664274d519717281e4f1cc0692391382593c9ed9a53049e1d6cd7c89c52c2e497cd6e91c52266499431981390df66c6c803935f24924932b8bda53213a48e44e09aa3281e4f1cc06964f27b65c5c84e9aa3281e4f1cc0692392c9e6be477890c4ae2f497cd6e98b3281e4994d349716b5f3270cd7c909d24722704d51908b0cba197cd6e940f278d) (q (ReplayFast.packedGroup 6 0x270ac4ed8b32b4a6a8c0de9613245e05ecc4e54ebb1664de4a07928729d646146da8da72a566a8c6338d6934a630a4ba28b6d30c64cf461e88af313247b4c0891372b76222431c86e50dae21745f896352292314c69c90410a2a16cc7de942b218e2d64cbd97772f5e4f5c8849871342e4dd2b3cd8b32b4a6a8c2189679037a0facc6e961302f64a62b3cd8b335466abcb3c83e9233a5b8489890fab29b6534dba91ff3516270a8ffd94d36ea47fcd45d8b335466abcd459515208e3e7a8ffd8b31ad247fc9bc97452a5641348399aa318ce694c6148c3d16da44445ac930532f6618c9889325355e6dd481b96b528761f0445794bb011a50e4c599aa326f254ac8919b75329a0234127945b329a5d14ad2952b26f2521cb039123112215849b4967b3166569412790c8acf759eca4a87c1281e1dacb728f3b31c6514c7b09459123a274aa2dd0fb048602f4a2d8ec12e6150e6c9a943926760b8c17e9500a06f62ccba2911116b254ac9bc87c1115e52ec04695a53546319c61e903734322f745f894db208e1d9428d98371f3e3eb4aa35b75b16665348ff907334a65694a959aa318ce30f4ba28b6d30c64c449bc8c29049e4714dba904d22222d64982997b264a3f8cc598c3d2e8a2db4c31931134a630a4dba911116b24c14d518c6732f64c949bc952b209a34e48e291ff1b4e41ccad28d69049e503cb2198b3238a51c4ad29aa3355e5a54d8981bd2789590e6da91132c86461494381c320fa431cc5c94bd1e425ad49f44fe39fc650ec8199369219259ea819cd69238a4de4a079935267640cc0e19113250d40cec5995a508966a8cd57824f206602f4b4a922ea19341f4a5e90c6b6eb270cc2195a4a8e362ccad28451354602f416c947136e965369bc994d238a5c22ca6d8b31ad247fcca69073187a5d145b698632622694c61490c916b24c14d518c6732f64c949bc952b24de22bccee943b281e4f1ca3094eb22d257244e1960d326a4414db2808d2b4a093cab6933b057239d4840837f208e0d544e192731ffe5eaa8ffd8b3011a47fcad2952b35464de4d57924f13864134888912307864874c599aa3049e10041508405252e479c8ce8e62a3ff47fcc5950c9913a54ac9bc940f278e43248b290c6a0e741cc4e198432b496a2ec5995a5017a00d4d455073b166694cad2952b3546319cba28b6d26f230a461e88af0f82413488891231a722d64982997b20e6610cad25073a4961f9cd0c8bf10a3641ca790d8b326f254acba288af24de448c1e1911116b20234ad29aa318ce30f4d0c8bf10a3660dc81b8bdd2a2a536caa38f2123ce04ac9e1906ea06f62ccd518c672e8a2db4d298c29187a40dcc86552bb1666a8c2cc824f047a62cc0de81c30afa164c2c785992b4a4de4a0789c52a564d8446089c6aa574a1c8e2952b31ee5484bd55131b16606f44e281bf20be5694898967902fa58649344ec5b16606fc0de95a531ee3b14ca455a5b1666a8cad29aaf2e8a27043b29257138660dc4e2940f0c725adcc92918324aa540cb9896e10386692292bd8b32b4a27141669aa32d92495c01e9a9533e65454d578315089a5dfcbe5972aa4af62ccad2925728d253ac0e19597138a0b344e09aa32f6a18e4a8a96e12306457ca615257b166565c69c9a53011a2714166925717de30f4614974516da501ca159aa318ce618c99e8f8332f65ddc4e08d6926f2503ca0689c5059a540aa06cdb5230a444ca06928721fa4714d8e8da727d240eccff8f0b343d67fec599aa318ce694c614974516da618c99e94071f0665ec61e942b33fe656cbd794d9203a5e32acbd8b32b2e56944e282cd1382694ca8a94b129265a1c31c81c3233a51948c190af22bf19848af5597b16627141669a533542565ccf98375292611340e19a70ab4b4de4a0795a5138667e4c5995a5138627149bc940f278e53aca308c3d34a630a4ba28b6d280e50ac4e0876517de6a8c633940b2f5e418c6298b590db215f47f099af302e6472cfcd9f9237634e2cfcd8b326f2503c9e394eb36ca694cba289c1049e67e4a3f8ef32836585c86391c5011a3eb41e0956d2cea59449b2919ca8ff62cccfc9379281e4f1ca75946136ca093cd29947f0b32164ca60941b2c2e3eb48e2808d07826dcaa3fd8b31a9227141669379281e4f1ca75946117de30f4d298c292e8a2db4a03942b3546319cc31933d1f0665ecbbb8d6928fe34147cb93f31fda6b5c87e9481326a4cec9378449232e0bc417c96ad252a231c81455a5b1664de4a0793c729d65184db2824f34a622bcc0895a525be588c2cc859329820f0ca0d96171f5a47140469b72aceb6c74c595b73aada6c74b285ad7a6f2503c8dd59f9a6f2503c9e394eb28c2694c614974516da501cd518c6730c64cf47c1997b138215f47f094d933f262ccba2857d26f215844559ad70b66221acfcd48128ff4de445795a4a9036a8c6339a5318525d145b69863267a501c7c1997b19de442492b8bef187a50acbbb8d691a0a5204a3f99f936e659d47e6990f24465deca52594db29a1f1ca0d5493a6f2503ca495b75a6f2503cdba92869def4de4a079492ae8b62cc05b97451dee47149bc8f412e113bdeba291c526f2503c8899286ae8b62ccd519a532e8a3bdc127808d2ada3ab40e18eab1d4662ccba289c1016e04c4a4b929b044a441aba2d74526f2) (ReplayFast.packedGroup 5 0x40acd16957532f64fa49f98e61341e2fbc79c92acacbb54acc59965d316654aca74835726f253b42cc96d134a602340da824f1f5e55b4a9598b335462714a9f850d1f5e1d94bb689c3301a4de4a768599281e471481a96170dd617842eb85f91e3a4414cef90232fde195c7fd8fa2aadb55b490b96f6acbb5db49bc9aa329da1664b68940f049e06d4046965d2a5662cc889940f13864e7cae39aa32a7e1d94b278357036a1bac86385130bae4414c3e922aacbb40d4b2e820104855db6c59952b354654fca768599281e5db43b296ab1cf25d0c377950f316654ac12798bcaa1f543ca959aa327b25db2a87d50f124e3c8abb6d8b32a56093cc5e89c0a7b312bca9598b3354653b49bc8599138a54fc45788850eca39e42d9851b2da24f641e080bb017a60d6c59952b011a093cd33954136b260d2a76d52b31666a8ca9f940f34a602340da824f048a53b43b58201138207dc8e2976d301a585c2c9919d316654acd51824f34a649644e294ed138254fc0da808d048a08040fb91c52eda6034b0b85130b2649e41068357309a04e4c09820f04e609a43b5940f234e574c1d0836906d6444c81a92452dfe1bac48289070bc25c748df92c4a33b270c7c586eb20695db6c59952b3546694c0da824f011a091410081f7238a5c2292cd8b32a56694c04681b5049e496410089c52a5662ccd51824f011a5db49bc81b5048a02f405d919d24d20a8491e89c307826a3c90e5379aa5662cca07937929d24d244e2980d2c9e0d5cd2981b5049e0f04c0889c32d921f1c8b490c71f566a1491c9aa933263e7ab64d8b32a5660444e19aa326f25b241e081b5138a49e41ab9613316654ac1279a53036a469c046826904e60804107820d03ee574c1d0836b24896046c59952b281e6a8c9bc94e9011a6034b278357036a093c3e59811218e3eacd4292392cba46741008244a6f34de43e587c92a39664ec5980bd332550d6a95827328694de6a9598b3049e06d49bc83c11386465472a911513893956a9598b334a606d41278e55238a5c229bcc7c70f8a5476a07951caa572714a959379281e6534ad288af11021f2c3e490c7278d5696c5989c32b4a1144ca69379049e64a4db290292d8a5abc8e2808d30663a5cc5983c106a26a6a74bd19d1d2e48baca6d8b32b4a6a8c9bc940f355e64a4ca6905f03863bdc94391c51d8a62ccad29aa3329a417c0e18ef726f264a4a079287238a63dc1e0808d2a56093c45797ab017a00ccb0c958921f53b164e18ec5362d417ec599aa3355e653482f97312dc16536c5995a5329a59e4c9494872c0e33bc1278fab037a48d48c198b9313a3a5cc1994eb3086))) (q (ReplayFast.packedGroup 4 0x6d647d199352a5662cc69c9aa318ce694c614824f26f2542c5f78fd92a0e2db48209a2d32f627149259a25348d64d6c9a933b095e60d2a12d52b31666a8c12793792a1627040da9507215a50929bcd8b32a564de4d519a53036a093ca07953f29da1664b68976d11023dfc88288b1115e270cc5e97972a565134a0793c70dc61b9c375820104060814bd291132e123fc415c95c711e63bec469923b1f3a4b2c2f097812a395e5e8899796a89b54acc59940f036a093cd29820722265e5ac5ed52b31666a8c4e0824f31793e8ec59952b1f465134cef576db16654acd51824f2eda62f44e0576daa5662ccbb689c306ae4de44e294ed0b325b4405d80bd049e694c0da91a7011a597425796950892399cd6d94352afe54acc5984af35b60ae4d5189c52a7e1d94c0694e92c9e0d5c05d80bd0b320234b9f942d35ba0f04a538513299a47a4ab2941d007e4ab408c92a2aaff55fcd339aa12a823e7c93997071cde3e8c88295eb006e2214bbe92dd0786568ab2ed52b31666a8ca9f8765301a593ca768599011a4de4b2e8f011e0615547d8973f285a6b741e08513299a47a42f0803f1e293ec6a9598b32cba3ec492c91851b6a6a8c4e2953f2eda3414a748d3906ae4de4a7685992da235a4d298c2916da618c99e8da7011a502c6338bdd34ce) (q (ReplayFast.packedGroup 3 0x584cd2991f0a6f354acc599379138a6a8c0da9730a84b62cca95942534a606d4127808d30555096a1291950f8262cca9583c1138a6a8c0da902524564fec21c803d354209ccca9972aae635cc4b705425aa5662ccd519379049e06d44e2823d284a6a7ca8596673346270477e94910a364252a12d52b31664de4b339aa3049e06d411e99a3284a542c4e095071dfa22bc85695690b662d647c58563078602f46b49aaf224254acc599aa3049e4de4a8589c134a6541c28d8b6d18ce4254d915121b16654ac69c8d4922426a8c6339a531852093c9bc950b17de3f64a838b6d208268b4cbd931d2d6a4c0c04689c534ce) (ReplayFast.packedGroup 1 0xa9598b3354650944e189c5036a4de416b96132dc14de69bc9613b16654acd51824f036a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000800000800000000400000004a020000820240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000800000800000000400000004a020000820240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000800000800000000400000004a020000820240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 53, 59, 77, 85, 87, 90, 122, 159, 183, 219, 229, 231, 234] 0x4a00800000000800000800000000400000004a020000820240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
