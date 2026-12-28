import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1035ff260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xcf597242)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11a62d26e)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2744681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10e615428)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdcdb2362)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14267d4f8)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xc05792f0)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129e4c276)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x12d8aa)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14a864)) (leaf 0x20238460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10960b414)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd65a5348)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x141852)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11b806)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12263d272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xeedd63aa)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1546a128e)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xe2dbe37a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x148689288)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc758730c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13e84c)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x12f8ae)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb574)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1422741081d)) (.fork (leaf 0x1b22644b889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13a66d280)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xb355f2bc)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e635270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xeb5cf252)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15069928c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2844f81f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11161b268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdfdb836e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x145683504)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc3d802fe)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12de54278)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15e6b5568)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xba16c2684b)) (.fork (leaf 0x1422744d88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10c611266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142854)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xbc5712e0)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x125e44274)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x12c828)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x149862)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822844e821) (leaf 0x2b9))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x116e2626c)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1288a0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcb58f240)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x134e6227c)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1646c1580)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 48 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 4 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba16c0e81b)) (.fork (leaf 0x10d197) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd159b244)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1386694d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb155b2b4)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe95cb252)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14ee9628c)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110619268)) (leaf 0x1111d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdedb624c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x144681286)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11e88c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12be50278)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xf8dea25a)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15d6b3564)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 0 3 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 42 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xbe15c27847)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10a60d418)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd85a9248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e675282)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0xb956b236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a8c4)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1566a5290)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1422744c821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11562326a)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x14968b288)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x120890)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x133e6027c)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd578)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xde19c17827)) (.fork (leaf 0x1b22844c889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10760740c)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd4da2246)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x13b66f280)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xb5563234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x139842)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xed5d3254)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15269d28e)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13583a)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x146685508)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11f88e)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12fe5827a)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xfc5f13e0)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1606b9296)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 3 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x20238440861)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10d613424)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdbdb035e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14167b4f4)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11d80a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13b8c6)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xf4de2258)) (leaf 0x1111c7)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x159eac556)) (leaf 0x2023fc70881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11862926c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x20220438861) (leaf 0x14c69128a)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13666527e)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x1025fd260)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3584)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 48 4 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x103e00260)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x122894)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x137e684ce)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b62f26e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x129822)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14685c)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1348b8)) (leaf 0x3a43c86d0d61a834c61052))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdd5b3364)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x142e7e4fa)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc157b2f4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13c848)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x11318f) (leaf 0x15ceb2294)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(bitC h 6 1 3 (by decide)),(inc h 49 3 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x20230440841)) (.fork (leaf 0x1762744d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x109e0c416)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x124898)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb8569236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12363f272)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x12b8a6)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1488e0)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822844e899) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13365f27c)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc576)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x7a0d416825)) (.fork (leaf 0x1722644a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x123896)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13ae6e280)) (leaf 0x1da3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xb4561234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11f637270)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12a8a4)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14785e)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x111e1c268)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe05b9370)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x145e84506)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xc4d82302)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x13d8ca)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf025c)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ce12422)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdb5af24a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x140e7a284)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x126e46274)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf3de0258)) (leaf 0x38c358670c818e30843046)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1596ab292)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15629c51883) (leaf 0x2bd))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11762744c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe65c5250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1308b0)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 3 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13225c4a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1408d0)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb255d2b8)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1388c0)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea5cd252)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14f69752c)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110e1a268)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdf5b736c)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x144e82502)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc357f23c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12ce52278)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12e8ac)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15deb4566)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xee19c2b847)) (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10ae0e41a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd95ab248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f677282)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba56d236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x125643274)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1576a7290)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de39c678c7)) (.fork (leaf 0x1c22844e891) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13683c)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149e8c288)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xca58d240)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13466127c)) (leaf 0x1ee3bc738c7))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xffdf825e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14c8e8)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e2744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x108e0a264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xd5da4246)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13be70280)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xb6565234)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12163b272)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xee5d5254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de3ac578ab)) (.fork (leaf 0x14227c4e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x113e2026a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xe25bd24e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xc6d8623e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x160eba572)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 50 4 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c440871)) (.fork (leaf 0x17a2744a88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x10de14426)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdc5b1360)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x141e7c4f6)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbf57723a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x128e4a276)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf5de4258)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x15aeae292)) (leaf 0x2023e470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728e3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13783e)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe75c7250)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xce595242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x102dfe260)) (leaf 0x19e32c6384f)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x165ec4586)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1035ff3fc)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x122814)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x137e6827e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3ac738e3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe7dc838e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14d693524)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x134838)) (leaf 0x3a43c86d0d61a630849052))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xdd5b324a)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x142e7e284)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12a64d276)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf75e725a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x11218f) (leaf 0x14a8e4)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x109e0c264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x124818)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13d673282)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb7d68236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x122e3e272)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12b826)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x148860)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x14227c4e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xe35bf24e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510)) (leaf 0x1ee3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x132e5e27c)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfe5f525e)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x161ebc296)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14227c1081f)) (.fork (leaf 0x1422644a889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123816)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x13a66d4d8)) (leaf 0x1da3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x11a804)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12a824)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x150e9a28c)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2dc578a7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b434)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xe05b924c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x145e84286)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xc4581300)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13d84a)) (leaf 0x1ea3b4728a5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfb5ef3dc)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15eeb6294)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12589a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1428d4)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xbcd722e2)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x126645274)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12c8a8)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1498e2)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1c22844e821) (leaf 0x2bb))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11762726c)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe5dc4250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b68f28a)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x134e624c2)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x130830)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 3 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x114197) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd1d9c244)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x140850)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb1d5c2b6)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x138840)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe9dcc252)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14f69728c)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110619430)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdf5b724c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x144e82286)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc2d7e23c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x103163) (leaf 0x12c651278)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xf95eb25a)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15deb4294)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10ae0e264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ee76282)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb9d6c236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x124e42274)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf15db256)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822844e891) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x115623444)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe45c124e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x14968b514)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc9d8c240)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xff5f73ec)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22e44c889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1328b4)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b66f4dc)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xb5d64234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1398c2)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xeddd4254)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x14227c4e899) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x144858)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xc658523e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13065927a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfcdf225c)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x160eba296)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744a88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10de14266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x141e7c284)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x11d88a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x128649276)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf55e3258)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x15a6ad292)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x20220438841) (leaf 0x14c691520)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xcdd94242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x136e6627e)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1025fd3f8)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4207c0e81b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd0d9a244)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13866927e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11be3026e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1298a2)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1468dc)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10fe18268)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12681c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1438d6)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11e80c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13c8c8)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xf85e925a)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15d6b3294)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xba15426845)) (.fork (leaf 0x1762744d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10a60d264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xd7da8248)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13de744e6)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb8d6a236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13a844)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf05d9256)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x155ea4290)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da394668c5)) (.fork (leaf 0x1c22844e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x114e22442)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe3dc024e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x104a07) (leaf 0x148e8a512)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x120810)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13365f4bc)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xfedf63ea)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1626bd296)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x107607262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13ae6e4da)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb4d62234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xecdd2254)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1478de)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc568ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x185703604))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c436)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x146685286)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11f80e)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x104169) (leaf 0x12f65727a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfbdf03de)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14b866)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c2884f)) (.fork (leaf 0x13a26c4681d) (leaf 0x152874))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdbdb024a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14167b284)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xbdd742e6)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13b846)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xf45e1258)) (leaf 0x1101c7)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x159eac292)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x117e2826c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe65c5388)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x14be9051e)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0x101dfc260)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1656c3298)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722644b889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd259d338)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x139e6c280)) (leaf 0x1de3b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb2d5e2ba)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11de34270)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xeadce252)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14fe9828c)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x14227c4781f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110e1a432)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdfdb824c)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x145683286)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xc357f2fc)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12d653278)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xfadee25c)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15e6b5294)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xa213c2684b)) (.fork (leaf 0x1422744d895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x133836)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f6774ec)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0xbbd702de)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x125643484)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xf25dd256)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x157ea8290)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227448821) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1368bc)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x128820)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xcad8e240)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1346614c0)) (leaf 0x1de39c638a7))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1646c1298)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(prev h 3 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 47 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 4 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b41882d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10960b264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd5da4346)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xb6d66234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822844f89d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x147e88288)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xc758723e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x12f82e)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1616bb296)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 43 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023e440879)) (.fork (leaf 0x1ba2f44e895) (leaf 0x153876))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10e615266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdcdb224a)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x14267d284)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbfd782ee)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12964b276)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12d82a)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x15b6af292)) (leaf 0x2023c470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1378be)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe75c738c)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14ce92522)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0x102dfe3fa)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x14d86a)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38b619687d49c571e7c2944e299b0211f425b84769c4f095c1298d789c4b04b43e54e238c1a21b43084e218d821b0c6bb4e1f8c3a185c6bd4e1d8f361f5270dc6750cee35ea70cc4970d8611da70bc0c5018e35e270ac6350c7235da709c60f0f9d384610882171af1383e6348c789b8f371c5524e0d9b8e2a8a705cdc7154138266e38a9e9c0f371c54e4d9d9b3a26f2702cd9d1375380e6ce89b89c0336744db4dff9b3a26d26d2cda5135d37f66d289ac9bf736944d54df99b4a26a26fbcda5134d36a66d489909beb36a44c74df39b5226326f8cda9131537be6d489889bdb36ec4c04deb9b4e24b26f4cda71255379e6d389289bcb369c4934de39b66242a6d6cdad11f537866d688f89b5f36bc4764da39b5e23aa686c8dd1a1a368c4674ddf9a1a232a6eec7c90b69376e3e284889bb31f241e04dd78f3637562d886f49ba70abc05c4dd18f96139442584e29b9f070c1014dcd8fa6166c38386da996b32d46ba4dcb956e2ae46e4c5b3038a1f3a6e3ca991b062a6a6e2c5350a6e14e429d8d7b1b8718ac31787e09b8304a43e54dbf8e9e1d343e580450f9d343e36286c71aed367e3a686fe9b33240c4828d9b87ea019c3e84da9930a36044c34da5934612744d24da19326205c4ca4d9d936236244d94dab88521f326dcc97112de20444a34dbd8156256a6ddcdbb12d6256c6d88dbb1b6a369c4b58dbd123a24b449f8dbb1b4e36cc4b58dbd12da254c4aa8947127624ac6dc891a9b6324c440789329b7b256c4898805122936ee6dd8dbd1b4e24bc6da89211b6224446d689011b5636746d08da51b52366c6cc8c7718ea22426cccd99113d366e6cd88ac9b5336a445b4da59b4a23126d0cda111a936766ce88e49b5736ac4794dbd9b4e36d46d98dad1b5e250c4a28931126624b448e891f1226243447d88ed1b7a368c6cf88cd119e232445e8d0f117536f646e80ad11ad36ee6d38db51b66255c4ac89471b6e24fc496891f1b73242c48187ff120936de4a38931101624ca686cd0d117235f445d4d0d9b3e22f26d3c9231b0e24926dacdb31b62243a6d9cdb31b6a369c6d18d9f11be238446c88cd119e232445e8d0d117536d66d788ee9b6736b447e4db19b6236bc6d588f09b6336b447f4daf91ce36144744dad91ea35fc47b4dab9b3a369c4714d9d9b4236744694da19b4a36844614da59b52369445a4da99b5236ac63a8c73111d36ae6cc889c9b53366c4554da79b3a368c4684d9d9b4236744604da19b4a36844594da59b4a369c6398c711119369e6cc889a9b4b366c4544da39b3a367c45f4d9d9b4236744584da19b42368c6388c6f1115368e6cc88989b43366c4534d9f9b3a22bc6cf8da118da31ac4434da19b3222526cfcd9b114536766ce8d9f18de31b44444d9f9b32225a6cec8a51b371f1c4504d998f86224a6cbc0091086002a6cac0091082002a6c9c009107e002a6c8c009107a002a6c7c0091072002a6c6c009104a002a6c5c0050fe2001a6c4c0050fde001a6c3c0050fda001a6c2c0050fd6001a6c1c0010fd2000a6c0c0010fce000a6bfc0010fca000a6bec0010fc6000a6bdc7c90f8a1f726bcc7c70f861f6a6bbc7c50f921f626bac7c30f8e1f5a6b9c00b0f8200226b8c00b0f7e00226b7c00b0f7a00226b6c00b0f7600226b5c00b0f7200226b4c5c3000d359e2e080069acb16fc0034d638b7a001a6b0c5bb000d357e2c880029abb163c0014d5b8b1a000a6acc58b0005355e2c480029aab161c0014d538b0a002a6a8c4ad000d353e25580069a9b12a40034d4b894e001a6a4c4a5000d351e25180069a8b12840034d43893e001a6a0c475000534fe20d80069a7b10640034d3b882e001a69cc415000d34de20980069a6b10440034d33881e001a698c40d000d34be1ef80029a5b0f740014d2b87b6000a694c3d90005349e1eb80029a4b0f540014d2387a6001a690c3d1000d347e1e780069a3b0f340034d1b8796001a68cc3c9000d345e1e380069a2b0e740014d138736000a688c3990005343e1cb80029a1b0e540014d0b800e0e4c0024d09800e0e440024d07800e0e3c0024d05800e0e340024d03800e0e2c0024d01800e0e240024cff80060e1c0004cfd80060e140004cfb80060e0c0004cf980060e040004cf780060dfc0004cf580060df40004cf380120dec0054cf180120de40054cef80120ddc0054ced80120dd40054ceb86e20022674c36f0011339e1b5800899cb0da40044ce386aa0022670c3530011337e188800899bb0aec0044cdb8572002266cc2b70011335e15a800899ab073c0024cd3839a0012668c1cb0009333e0e48004999b071c0024ccb83420002664c19f0001331e0ce8000998b066c0004cc3832e0022660c0fd000932fe07d8004997b03e40024cbb81ee001265cc0f5000932de0728000996b038c0004cb381c20002658c0df000132be06e8000995b01fc0024cab80fa0012654c07b0009329e03c8004994b01dc0024ca380ea0012650c0730009327e0388004993b01540004c9b80a6000264cc04f0009325e0268004992b012c0024c93804a0002648c0230001323e0028021000d3236002801f000d322e002801d000d3226002801b000d321e0028019000d32160028017000d320e0008015000532060008013000531fe0008011000531f6000800f000531ee000800d0005) (q (ReplayFast.packedGroup 6 0x360423b4f9f9b1a06627cec2050f9d3e6e36d87d29f331b743e94f978dbe1f4a7cacd950f693e4e10687ce9f23080c3e74f8f8eda1f527c6c7710fa93e2e6cb87b69f131da43ea4f878ab61f327c2c6d50fa53e0e3b987d49f031dbc3ea4f7f8ed61f527bec32b0fa93dee6bf83e09b6315743e64dad8aae1f3279ac5530f993d966cb83729be737cc7b289791b7225bc4b8897b08c6256c4af894b1e6a24c46d589329ecb3d946d6895b1b623d947bd8f35129a24d46f28f191b3237846d18f311bbe231c3fa88c89b63251c4a58db11e693dee498808712653ade5ad8eb716b93de63e6855510b615627bbc7d50f3a142477c4f75811e02346ba4f738ace0fcc2234f71853209ea73bc3ab1ced3dbe4f984eb13e93db6713823a9c7b38f43e94c978f9e080c10381b3192e35e27b5c74f1ed31cac43987229e633cc446d4dad9b5a258a775ceeb18793d9e7758c3a9ecb36b44b24d999b32241a78ccf19122d3d8e3a2872a9ec31f442cf86930cb93d7e3e882990b3e198a7aecc170ea230627adcb0b04322c32788cd7f1e213d66521853d14893d5e5ad867916b93d561d685ec9ea713bc0aa8d7b1b1635e27a8ca7f1e6e29f27a7cb0b0c3e2c327a6c27710120a027a5c7371e0d3d2609887ca9e8f3cdc2bb87cb060e01146e04f4581e615dc3e54f438efa1de43f04f4184fa20c413b4ef18f9e074c1538ef09e7f1d5477087229e7b0a1414e82809c5710147154f3b860a04141774f39896e12f46bb4f378f9a06542bf87ca9cf339e43ea4d0d8f96126c7624ded81da062c0884db79a3e348c2f24da784da19e43e84db584121f3a6d9c4cb099a35da6ddcd7d073d37a62e487350bdd37ae65b8ccb1ae936a624a85370a59369605e88030185367612a82510fbd3686585822716193cce7998da11b3a36946fa89a11b5237ac6f48dbb1b6636d46d3898112de260c4988db71bda24cc4b8842f120937b6485891f1bda24c44b780a7122537b6496891b125625044a98dbd12cd37a66f4893b1bda36e44a74deb9bda36e46f5895312d236ec4c14da19e46272a799c9dd13b63ccc6d089cc9e6737d44ce8dfd1c0a36be79189c89beb37d46d78dad12d23ccc6f589549b5f25fc6d6896312b625f44b8881312dd36b67998951129e36dc79acde7126d3cce6f38de91279379e6f38f331e6a36b46d78f311a193cd66cc89089e673c6448c4f3191ae3b0c46c4f2f951636345464f2d958a362c5634f2b95a63cac56981e715a93cae3e785cd15a93ca65cb82b317293c9e606873d181d3bae3e98c391dd630da6f1cc591b2a316a792cc611b2e318a6f5cde9128237ac78c8db5123937a66f48f251b32378a792cf1912353c8e4df87cd099e2702790c49b0aee14c278fc0f1026e04c278ec7cb027600e47124f1b9486061c5224f19922601bc48a4f1792de25c423784691af53c565828b1916362c2c5868aff106e2bd2789c49b0aee38e2788c05f00ad32ee3e58129197604b2787c7d50f0213e43b84f0d837207840d14f0b8d1e1a243f04f098a7214dc70f4f078e5621d43924f058c7a0fa41f04f03883a107c6bb4f018b923bfe39a87289dfb1f4c36d88690db93bee32d87d09df31f543b488790ee13bde392885d0e593bd677587d29de70cbc3ea4ef18f9e38446bc803b1c6d3bbe3ea879b0d721da26e9c74d1b7e374c3e74eed8d621acc6bb4eeb8f060cfc3ea4ee988ba35ea773c1051dcb03ac09b81169dc703ac0ba4ee18baa175c6bb4ec39d86011c3e54edf858e0b146ba4edd85e20bcc3ef4edb8c5218cc6bd4ed98fa2197c43486609daf19743e84ed58dae1f4a769c46b08da1f82768c7090e0a1c0c3838d7b08ca119c3f04ecf97d61c2c5f64ecd8d0a1a1c6bd4ecb8fa235ec1f28e1b0cc13b2639a85cf0e493b1e0b787fd02e53b1626f87ca9d8701241de87ce9d8311c423987e09d7f0fa42214ebd8f961f3c74083051cc2080c0948ccf197635e2752c2ff1d493aee3e685790a12156275cc56b0aa93ade340867d1af53ad62e786c50e493ace2a487e09d6339243b44eaf8d7a1aec6bb4ead8b9e179a755ce1f0bd13aa610387ce9d4f27e45074ea58386083a751c7cd09621572750c6630fa135566aa8d5b0bcd3a7e2d78d769ca71e4c7294e9d8f96391c40c8e249d371be443686fc9d33390c2f44e97896a3a5623f84769d271e6c71086f89d2330846c88c229d1f2d6c12c8b5c9d1b2cb45a14e8b9746363c5d24e898eaa1cba73fcc431cfd3a1e2cf87d29d0b1a9c3e94e83857a0ca2740c7cf060a081a72dce5b189939fe72d8c4a9cfb1c1438187e09cf71c343f04e798662208c1944e778ad610842224e758a6e14ca739c5ff0bee17a2738c7950b021eda737c5a10fa539b625d872a9cd70a8c3e74e69883a0f82733c4fb08ed399619e832e9cab1e9c72a4e6389ce138a730c7cb060a389272fc6131096184272ec5e710e2179272dcc471b26312272cc5130a2235da72bc79d1cab126c2944e498c823922729c7990fc13946287850d1aed393e25d872a9c9b34b46bb4e4b89661cba724c63f1aed391e09987ca9c8b137c42b84e09c87186430d87e09c831a6413c4e3f8f9e182c43886089c7b167c3bf86d69c771f3425d855a9c7314243ce85289c6f1f3c71a882b040d38d610587ce9c6714243ea4e319b260d5a717c2a70f9d) (ReplayFast.packedGroup 6 0x3f1a84cc4c1097e35da84bc2a5010a0a0a84ac4b9096a35da849c0e901e63eda848c0e902023eda847c4b51d2942361f7845b088d39d624a8e74a11735ec70f85a71f7542263e98f971f32166c2428d7aa10f1aac3568d76a10b165c7e850838a662154297508182820514713507f8e0e1c246bd507d827600c47ed507b89761cdc3975079834e3f0283bc02b0116040c6be5075837e3f02839c7d5067a05647795071826e04ec713506f820e3cd2836c2c3058235d2835c11920d304dc09d8d78a0cf063c75d4f4b89763d2a832c1e903d635d2831c6b50d6e35da830ce430a7e387a82fc6b520bb16ac7e84d579aae357437a505b9abe356437a505996d22dac7478b4f16622cea82bc7cd096215947c3505589aa13447c3505397de377a828cbc717c13fd65e38bda9b332edc5c58d989ffb2d845ba4e09966e2d42703cb371695380e5888b249e573cac57d4ffb95ca2bea796cae516013cbe7978f2ca003292452e4ff39fe628ca801ca1f1465401650f8a389bdf37bc5074f239e4627aa803c9d113d5402679189e4a01727444f2500d9ffe2fc48068bd89fff3ca48068bdc9e533ca47ff900b17713ca67948bc89fff3ffc6cc900917193ffe7ff900716ed3ffe7ff900516c53ffe7ff900316993ffe7ff900116713ffe7a88fff164d3d466e58f511625372e7958dcb15f93cae7958ffb1c06381c5574f2b9e562b9a7fdcffb1c123ff453a4ffb9ff23fec52f4ff99fee3fe45254ff79fe63fdc51a4ff39fe63fd45104ff39bde3fcc5084def9bee37bc4fd4df79e4637dc4f34f239bfe3c8c4e94f5389da05347a94e67897e1ab46c084970902399a734c64107ce35fc28184011cd13a5e6c086b70a223a5a827c75d078941363d686489dd71eb42dc4de38f6616da793c7b10915379e1b382d69beb37d46f34f199bea257c78c8f2712ed37fe6fa8dff1bc62582748ce911dd5405e7489016a027404c80b504b97d22ff2824cbe717f9411e5f48bfaa08b2f9c5fd5043977e2f52820cbbf17a540fe5c08da2a07b2d645b7503b96ae2dba81ccb5916d940de5ab8b6ca06b2cb45a25033965e2d0a818cb07163940be5848b1ca05b2c1c58f502b96122c7a814cdf115e1371e5348dc6a04f29ac6e35025947e2952811ca4114ad408650b8a2aa03f28645164f339e66281a80ecf331409379e4af8dfe9beb37d46f389389beb24d44a64e0f98a2383a6f9cc4f1c1d37f66288c549c0b313c62a501ba03627ba6d7d01b13d93cce80d8f3313e1380670089d4a037406c6d78e051bfa37cc6fa899ea03738044ec50199c02275a707cc531c1d396e6228e5a9dd730d4775501798663baa7b3cc311ecd40566178f669d23302c748501398123a42798cc071e6140466028f309bbf300c6ef500f9802377a806cbc51e53402c5da4da39726368a6f0cb911bc13a2e5c78e8b1e522e72745ce8b1755402e804900b17123ca45cc500b9d162e9a804cb73200f2d7c802cb4920072cd4800cb231fff2c3c7a8caf91b973cac5714df1956a37c26fccab31bf137ee5588dfa9e5b2ab47014f2b9c0e3cac7968aab1b962aea796cf2d15913cae7958ad69b8f29ec6e34e0d94f23832705ca771c153cbe5398e089c0f3ff47038f2f14e23d445404f2f9e5e2a3a7feca5b1ff7291c7fcca311fef28747faca0d1fe727dc6f7c9e31bef3c8c4e74dff92ea3c62791cf271e4637fc6fb899712e637ba791cf2313853c9e4ae8de3926a25226f2c8c91bc93c964638de49c1f383c7928de318bd3c967928c669c1f383c7938de318b93c9e7928c649d233a4460f8f2718293a467488c289e633cc460e8f2718253cc67488c269bbf377c60d8f271821377e7488c249b47368c7948ba09b473a2c5d74de19bc23ca45cf4de19d162eb26cccd991e522e6a6ccce8b175137c66f88d991b962b0a6cccf2d15a137c67958ade9bf337e46f88dcb158137c67968ace9bf33cac56e4dfb9bf637e46e58abe9bf33cb45664dfb9e562b6a701ce031bf6372c55e4dfb9e5a2b2a701cf2b15b1371e6e38e031ea22a22701cf2f152d38367068e031ea22a1a701cf2f1529382e7058e031ea22a12701cf2f152538267048e031ea22a0a701cf2f152138067008e031be6266c6fd4e019e46271a78ccf191c0237e46f889989e333c8c4e24de59bca3c646cc8de11b46377c7984ff18d6e12042808fa09fdf174c2e48e2f04ed3fb63ea834d06513d7e1478f5e9fd70a947a04fe98a42147c37a4d959b2a1ed27f3cd7f00ba015a7f2c2ab04f93b46783872b06121f3a786cd831e193c166bf8f049d2b360474a4ed38e061c147698ed09b2f365c3db4fe39b2e1eda75fc4251d7d3f866bf8e689ce3365c7384d9f837e06e40e08d9f0f9d38666c08e189fbf0924416824a9fbb093440182469fb7044c40a81149cbf397c3e74fd986521f527ebc3310fa93f5627187ca9fa708c43e84fd19b06164a6c8cd910ebd3f3e36c87d29b27364c3d74fcd9b1617127e5c6090f9d3f266ca836c9f8f15643e64fc58aaa1f327e1c6610fa13f066c181a29f7f01bc3e484069f7b363c3524e239c461f3a7ddc6130f9d3ee630687ce9f6f36040734fb584661f427d9c2350fa13ec611c87d09f5f08dc3e84fad9b1212ba7d5cd7f00ad35f66be80269f5304bc3e54fa79b1203fa7d2c12b0f953e8e6c280509f43))) (q (q (ReplayFast.packedGroup 6 0x3eaa8f5c081010635d28f4cb7d17c637848f3d185179d47960d9824ca3c70c146e051e18ad21d047ca51df904e3eca8eec3ef1af5476e05c88070175476628491d78f3e1dd28eacdc91fb9474e1248829048d47463e690951d71471667c8cf5238a1f328e7c5790a51473615787cea397011474051b58f9646d48e4c7cf0f9600f41828ea9193239828e3c56707e6110a8e2c565212a3f128e1c4ff0f0a1dd28e0c5090f3a1dd28dfcd8504c635e28dec06f1e2546ee2d78fd0a3731f2c7d487f91e9146de074818b02d946d60228ebca367088c3ef51b18e761cba899c7d31aee418c8995057a0ae1f328d7c6a90f361dd28d4c6a9235146b67bc8fc71e6e391a82bc57720ad46ae05e8c9f0171393668a8d5b1c9946a63cd8e490ee9469e3e78f4f1629359e2f790b91ace35ea8d2c79d1f11468e34c8280a34327cc4fa814d02aa35e2774c45b1dd132fe0b68cbf02e1467e06480cb0fbd46760df9078a0e7108c223519b8faa466c8398edea3371f5419e8fd6a3330cf47e951978f9603c409b8fa8a32b36246bd51939b5636c28c8d151106a45928c7c68d0d2e1f82868c7d31eba2f94825915d21a1445e7ae913f22822c6c5958b15222d380679289e10f9627348828e0113d227f286bcf5d227e450486b518d9eba43427ffd13f228237946a28f251ffd40fe89f903e9b33450489f8d98a0a73d74829500f9eba403a794cf25228244fc6f28d451e522f82745d13f1d15406679290189e5f35147974dfb9a8a37ea7fccf251bca3fe45314df99a8a37e2814cd45205136be7928daea3173c947004f239bca3c94791501b9e4a406a6e5cf251a8a37946e54f2b9bca3c946a28f2a9fe73c946f28ff29fef3c946f28ff69ea337947928d451ea22c92804cde51e4a40228c4cde51e4a3fe452e4def9e4a37946f74df79e4a37946fb4dff9e4a37946ff4df59e4a37946fa5021a03a408280fd01d203d404e7ae90129d233d7474850179eba405a798cf5d1e6140467ae9010a08745048215041a28241026f0d13f1bc1368e89f8b831b45461e8a08bbaa30b45045de5183884a109c6bb51818d2e3e528bfc425084e343a8bec41f098e42728bdc7310e661f828bccd7b20fe169c37d4d578a0a141c3e585770936355c6bb90991a2634328bbc6951f2943c62d690f0a2eb18ec31e8d76a2e70c040798dc0a2271dfc88951719f4a2074723516f8e3e3f128b6ca43030a29128b5c25d04ca1f7a8b4c1d703ba35d28b3c7d50a121e7c7c45165851e09f28b1c79d093614c28b0c97108c625ba78cc7d116663a3c78c515fa0fe1aa474d4ebb8f9a14243e68ebb0af221642a94f998d5241fc7cc515d9d9e2fda8adc213042a1f7a8acce11036a3e4a8abcaf70f9e2c6458d91559eb62bfc8a9cae115d14546147827ea29f2c5458b8f5b15c23fea8a6ce5b202a39fc89e514b8a56217c29451498af2141c6dc51479b661c8a8a2c5c70b9635da8a1c1db052609e2799c7350e594076792901d1e6644144ef4f339b5e3cca8a0cbb10d7e2eca792c99301da26526f2cde5075a3c9289fcb870d322e1289ecc571c1d335e66c8cd7049144ee3ce86b90ee944e618583010e5944de0db913584a63f726b1cd630df944ce2cb8ed4a263070c151824ca1b343643e54e299aee3abc24c8e28a25f0104895512d8f3e1eac7eb512b805635f2894cd9b07e63eba690c45d1a421122893c84d0889449622f84610fc1448e18082ee9fc30ffc7f050f38fa643cc39a90bd2229392e39d8e4aa24316c43804d958e72365288fc1bb1f81447639a87d29c8b39143e54d639ac61bd288dc1e322330a8c7a651179652435e5a08b5321ad445670f8d7b0b3617ba889c6a91f1d444610e8d789fc71e5c7f1510f9b0235da886cbdf17e5442e52185471489442688289fc9e332cec5a78b649b730ffc2944df59bea36e478c510795d22bfa882c9f3027e27d27eacb5b04d22d726a7c7cb09261bf46a78fd4a2072f2c5ef51018a9635ea876d0ed0f9543fe7028df29a371f2c686849b1a3543f650d8a229a9b1f2c24885311a9a3f5287dcd331af543e636290f0a1ef290c2a58a449d9b2d6c7668b5c9fc71d4c7f150f58e761c92750cea11a763b5a879c7d30d5e167c39a90bea1e316547e850ef83ca077c6ba4fb98f9e3ee44358e129a8b2a9c7378aa89c571e7c2028e2b1a8a14ba876c49b0e9e343468dcd1b1fa9435e81e9059207e2df48208de121ad439629a90e4a1d712143848f84a14f14dc85350e98b3e37a2873cfa11aed439629d87e0a1c72d4c5b450e180b23eaa86fcb6916f943760219076a1b706f47e050d98e9e343286bd045177a434486acbcf21a72f8c5fb4da79b4e35e2868d0132022396c80a8e051cfe37ca867c5391af5433613e883304f1432e5118a36a19317a443285eaa18f0fac7bd50c59c3e35ec2cd8de8a18714e41fe852ea1830f9c7bd50bf9daa352c7cb4d479aa2351c29850bd8e6a42ee2cf90b98bce34842f750b78752117422450898fa61cd43539088a16b0cf47be50b38fa2167c3c88ed6a1630eac3a185e6a15f10047bd50ad893610143d38528a157127437a50898fa641fc8444f618fa21e447b050a98112022c6ba50a7892a14c2852c7531f15418670f854520c1428e2628f34a14305640ab9064a13f1f2c3ac8d0ca13b0e9c6dd509b831e) (ReplayFast.packedGroup 6 0x2ea974cbdf16ca4ba26ffd317266e251c6ff533785264c8299ac1b91ae94cce8f38be2a663389c7da532f89863daa996c7d30e0e3e5a995d0011e5d4ca67038ffca64f169c709532584fe20d413e5323854e021413d5321854e4c7e042827ea63b1f3c18281e31f214c6e34c8280a63337fc98bc9311b5624ca98ad18716054c463e8869126214c4e3e882810d264c461f98efaa61f0a3c986c08504f94c2e2e785d11aed4c263e987351f2d4c1e115824ca60b13ec27e8d76a607126c3a78d62a60338440bd915aa2c30d949464dff9bfe37d48b0895aa5ff1d3c3538728a5fb176c2ee8442a5f7132c7d052f98df621bc37e52f781da3b52856c58321594bd60c78110a4f70a1c93d519584c61a148ca52f384ae01ac7ef52f18f9a159c7bc52ef8f9a13fc7bc52ed9c16293453052eb8a7e3eb2974d23117954b9e78c9230a5cb389c89b824900d635e2971c49b0e0132a67e98ca91f61382e80d8e0a9e5f406c7974e0da0363832813d01b204d371e80d8dc69b97406c6e54f2ba0363caa7a8d01b1ea146568ca8d78a5c306bc7e052df8d721d3439650d197ae37c45f190d120962f2c8c68bc31d9e2fda96ec08f007e35f296dc33506724a4a8ffd01b1452408c51d8dc721fa47fa651c24d1946091286ac34d06a23e327c7c7d50f0a18dc7c7503395d22c1478a902b165640cc59f903716a640fc5b49045249243548c64f15960a3c5296cc4210ace157a96bc15900da3f9a96acb6920b24b4e7ab8b46a1fb29448fb8f5921f94b460228da49a7734ec32b86551acd4b3e77a878102d94b36585862316194b2e19d8fc8a5931bd443e86f6a58f2fcc5fa8ecf17863fd2962cb0b161a368488851af8efe46ba961cb0b1db62c32960c7cf060e4afe0228f90a57b12647d052bb89f244ea95ccebd05b21caa95bc3070f9d406e537818f14d9410e821901b256a27a280dd01b14014ad64f989f513c220844ef4ebd9d7a4ace3a687cea563109c84e52afa0c6439a956c7d3090e167c7c2cf8510fa3b52955c5770f994aa677a877f1f654a9e3e781b3049a335471a52a58c3e08743e752a386820a341798fc8a5431f3494fc4c3241d4a7601a818b02314a6e6698fd2a53306c47e05297885610b46bb52958f9e01141538f90a52704f409c87dea5231abc72c8774a51f0fa47bd528d854649e2945c9cd200e27f44ff910513be402a944c2a721de09da93cc1d324f14a1e3d18f8aa50b1ea41a686f4a4ef1f2c1dd9276a5072d945b38f57168e381a940c49b0e9e1bd293fcdbf1b8149f6032816ca4f70a443ef527985160a02858c597216149de3e585831a1949d65f98f30a4e7050c0a38e26a4e3290c0c08a44a4df1f447d788011f6149b677a816c9f071dfc7c1526b8af23cd2934c7891b25408e8118a2f147534de2228d37088537ee0dc82a304893e0e3ea8f7f10c63e0a8c2cb0b0c622c326d1cda3230941066d190409c17382c6fd4daf9b5e2802821d01b140546168c290429be346145e84e8b9d162d845bd4df99bf235146f88af2a4cf37e457751879bf22bb2745ce8b230d37865bf8de09d7b1d3c18787caa117422c3e751c9a3923af27e7cd031f9d491e6409246a44333f49104e4b8e9e1ae47254f999f321f4a921ccfd248544be041912ea1e3171c87852658546074c13f5173821645ca931ccc50452093287cc5cf21f144760d381a9223a17ba82fc63f20bd424e0809092a4c31f543bf86a90ed5497e35387d2a4970784925517d8ba245f2714ccff1c5144ae01f912aa3f30b048fc519d83b20afc8ce5171a2e21f2a7f1c69d1fc5497627d847d096a3e82803d019200d496e2cf87350bcd49663c28f80a4af1e7c7c0525589fe3dfa929c7d51dbe3df2928c3a90bd9493e76f8fc0a49b1dfc3ea51138faa18dc3cd9112a4970afc88f524996fa37827e7cfcf0fa5491e836911ea3af18dc8eb4fcfa0fe12147e7524589023e828bec3b522f9490e67c86350b5e4882920c78f1f2948fe2d490ed1af5475e68791d6a47b346c6a78d7aa3af1e1427c91d69b770e846dd523b854e0a0a714ccfb19ee13d471452398b3e42c291bc0bf0ff2030281fd03f208144ae0418103225537de6fb8def1d4e44144ef52358d4e1d3483d523396ca48c68c38b791d1548be9148f34a45b32a46568170a457111c4228448a453141c2828d76a2bb25c4068896ea27b1f4c5e08bcb17ca412c8098e5b227a39fc80a915d2021489e3c58f94a44b1f340c792239b5a21847e250dfa1be3782910ceed0b323f4290fcb0d1616088490ecf4f0f9d486e58588371619366611082250fbd3ff67fe8d98a433176458652178f9a141c3e68fc71ef23cdc2bc87cb008a02ea884d01913c227a488487caa42b1f342b885631f8d484e26586bd0e45484608c87f7022d483e3e68f35109e3e1a906c52f10a614b2905c4f7080643026eac74d1ba948260f385cd0f9d481e66a8d78a40b05b46538172a40728bc7ac9201946e29328ffd02914ca40c47068e8d1bf240dc576903f1606410458c90451656404c59f8e5b16a644f45b48e7f16fa40546f091fda02243568c290d4a3f72fdc8084f159e2a455a78fcf1f0f953d1e19e83329e8b3d147a351f9834e074488f51f794a628bc51b51f58f9e36d44148ea8a3e7442c87b8d7aa3e303a408d51ef829e054c3ef51ed80da)) (q (ReplayFast.packedGroup 6 0x1a6414590bca0b73af43e986a705c60b8473c82cd060a1f3c1728dab247a1c843e692430f5233849d08db3251e0fdc9ce8d051e2e0fa45178b47097627340428715220a2f5c6168ecf17820b641738f7d216a3bd45988fb72066426c6a293a4a7174bdc9c587de9a8b3b9c8df50338a9a15ec8bb8ed326914e9604289471b562dc46dd4fb79dfa1bf437f80ed093a37247db93a4a487132c26692431c2a36cc201928ea4574e746c39068a4f71a6475e87d30d4e0b8c1708e79059a0c143e787a919c21f541a28ceb05b20b941738ef506764c0c774927b21d2167c70f92f707de48aa93dc2fb24f640cc09c81671f3d36ee57a8a591f8e29842b38e0b1436499c8c48b031e5e40ac5758e8d1e2a2bfc81b9391234e40fc59f9397208a2d4c59d9059169e49245b291e724622f8c5e5927597ee2f7c93a914ca37f2d6c5ae8fd5237e3b32670cd031a0e4e727f0c3e91fc148f691e87cc9bc7167c76b4f998fa6340c68384851f314c0e3e9859d26594e862cc85ad1fa148f6284923c9bbf166476b539b89da13bc6bd523da67a0b84171923d1dea3df2660c18f0ad6330291ec7cd247a1f2c26187d305c60b849cd86a7267a3f646ef87a910c24a049d0909e9bbf48f43e587d305c60b846ef939b0d4e4cf47ec8d2f0f524a049818dc90cda35646ee8de30c8e190a9d0c5ad274148f63e687d305c60b846ef939b247a4cf417082e30faa3df419d83050f9e1a9c7ec8ce11a5e0b9475e864d07de1ea4282939d1dc242f46dd8ec307660ebc9148d4520b604e40c893a6a47b296417182e1267a42d418287d305ca377c9cd923d168e1a4469787cf0a0a3b8499e8fd90f5228bc2798a1b216a2cc488287d30d4e2f5c6168ebd21fe34bc3e785051dc236ac6918dbb1a2e021422450ffa73a341c68490f71e2e3b3487f8d091a0e3af4774808520e6153c39a872ea1ff256c042894721fe049c94090911b924e929d3c49d22e14e967e08f74a1ff37d48108af50fa63b3c5e089e11b5e4e5451390231476371c5288a651c1a37e4884935f272628948029003149a40045308f2f1c162bac9338f15160a2bfc9c8902b234e40d459f9397206e2d4c59d9059169e41045b290451bc2479c5f18bf7202e396c87f8e7f202a3cc45f98bdf17962dc49184dbb8a0a34bc99e8dab1b76360c82d849d274742447ba523d85ca0b8c43b93770d32167c77d539ba67a3f641a687d4a71b290c9a28a449bbf1f34171933d05c23f643e98ddf07de4e349cd86a70f963af426187cb0f522184981923ca7374cf417082e327354e861dc9228a71b0b8c1708ddf07de349c6d587d305b20b941738ebd22460c143e787cd0d4e4cf47ec85050f523b849ce938d19f24e7a9c6d38d2451348e3e78ee11a4634646dd85ad1c254e7e1d78dbb9b6636ec6bb539da0fe1bfc74d85a7092a35ea792cb53272e2da459d8f24a7371f541a68fd8a73303a47db4ddfa67a1f4c17082e30d22167c85a8ed6a01b1e9c6ea4de5892a3a6a85ad0b50fa948ae9158449075a044289dc63b2275351617d8303271d35f60148d7ca27f3cac7015383a70635da7ddc7cf1c2621247dd51419d1e2cc26cfcdc90df621546cf4fff9cb639fc87f4f51a04240946e39029263240648219395144e28ec5288a651c1a461c57a8b03205640d48d3939716822d4c81e90592492368c7a88b3d169e2d9491890451be23ffa963cbd717be4b1a792cb4f24922d948f392311fff2f8c5e58bf717be405c5f98e5b1e6243fc6fbd0151cfd4c5e0c78fc4a0670c0c9c5938ea69b2c849a69032a3ff2c849a691fea1a34d34868533fa67e4c5c6fb513da69a44f288bcb21269a445a86bd34d21ad46369a6918ca0374cfc98b8b2120363ffa7aecb21267e4c5c80d8f5d1e4a450489f8d451bca40346ef4f2996424cfc98b901b1e51380e5908e029ff34c5c99f8ff8a06b2c8481a4e8d96423a32791d3171e45372e98b933f1b953cae98b933f1e553fce98b933f1fe53fde98b933f1fed3d4698b8b21267e3d42804d3172011462698b933f231137be98b933f1bdd37d698b8df49d4f4cfc7535021a67e408280ed33f203a285c5164e5ba69a396a73fd34d1cfd4e5e5908b28a72b4cfc50a5393a67e284a9c8cb2116554e3e93d87df05360a029c6c5ad24414e2e0c48139022d3a2626187350d5e172474453898a22144c77093879b661cba9c2c69121654e0e757938189321bd29bfc7cf0d3e0edc7e5537d8f4e1a9c9bdc5b10dfd35f601b8d7ca6f30a9c13b537784f22034140537589261c2497c50cf8a6e433a9b9c7a725014dc66d58fc6a6df00b496e536d9eea09da9b5c2a504ed4da699f8b21262e372c701934f1ea145369a69017229933060759211198205ca9b3ca4f1436400a9b2c4410bcd4d8e39b84bb0e494d8639e8112a6bf4cfc98b9009220a3a9a9aec17d0fbd4d6e1a3834f25254d6635c8f76a4ab1f543c09254a6af1cd43578724a6ab0ab47b253538d5e3cca9a8c34d0a121f529a7caf524362bda9a6cc3f0f52310280fd33f142a407a8fbca3d23ed472e8e587cea6973cdc7e352738faa1ae47c65081a10249cc6ce5349888e211c22553479b560a9c13b4db79b6e348c43985eca68b06140c08d78a68748246d582a504ed4d0626481070f954cfe5048a0b267b142c3e6533b961618a4586533981ae) (ReplayFast.packedGroup 6 0x4f160b7881502e14a3e7538a24a7d71f349f587d50d723dda930c7d50d723da42669261275a173c72c53f5a0d2391a9f5d3ef0f9a2dc475e93eaa29f1f3c8a78b1527ea3cba9f5ca59128e4c649459393139a462c8219395145228bc51d90fd14ca383488293eb13c2402c7538a2526ce29847059267203e408c6e38df90d222f5c5ff87d317823b3c3538735275a3d7c39592090b92173c2e88c2d2682132c3e78af71b6648a48c18b031fc24a3c815915712b601bc9c89035278a4e5c8a78f2f27ea2c5457f8ae915c24f549d783171bf54f561f48d7f24121a4488289cd0bc24dbc22193d51aea063c09d803127e54fd66d0921927a94fce0748118a7e33a9c80153efa7de1f3279fc5770986483c28285071d5e3cfa9f7d3eb0f954fb65858b0d230a18b43f053eb89863dac35387d2a32b2d6c5ae8fd523294d669ac87d4a7d307fc0fe8112a7cf3d9c73f53e595d62bfa8cac68723294f8e801932aa7c32c549cb8b3aa7bf2c2c10e8b0ca7bb453c9cb4de38efe378a9edc59f26114f6617c87dea7af1f3c0d982111c694f561f489472632402c7538ebf0892159c50d9189200625bc800846f27a74e346c591f2a7a32d1c51d90fd14ca38348c38a37149a40bc5818a611632382c9c88ae9206a2bfc88b53cf944a4d9a9e6d33d27971f3494fc577253d4f266c58f16a773479c61693b8a78f382c5128a6126cf28bc9018a3726cd4f165a38b4127754f0e5308e0aa78332840bb51ff8fa62f045988ecf23fd4efe02d8faaa77b06e412253bb96a640f482c903f249241148f393b997c62fdc9dbd011229943465a99231207a41649248da321a14ed606d87dea767055c9d8c15906424ebc6ba4c95827632547ed53af83723f029d6c6a71e654eae1a283371de54b2e0c692caa7531a9c3e95073811a01b405c50d3a08a479c869918c9a470ea42f450ff8d4e1d347994ea18b3e1dfc750514197d61c2c5f65143810a450a83dc6af20f54a0e59e8b4f250645045b253a7893249127afc6a71ebd46c635c84bb236135162cf87351a894e969d287d29edb11e424792faa74b1e448444d3b8f0a4aea7afc77f23813d8614987350f223d847af83eb261634ea82dc7d31c07167c39a87911da93cae79593691c0645de7ad8ae0a3871ae43cd91c29a4334843e94d45890a1b829c5cffb1c054a8e2ca91baa47f1e9c3e5923f25014dfe770937ea0671f3425d84ff1f8936ee3ce9382a12f0a4c84b51b18b9246c26cfc59f1df53ede2838f50a743361c83f524390aa490a915cd1f088d348685e9088a74716c49b9505d9dc241727a8c403251d3c966d99108a47b0b8c91e82e526d53fa60f98fda9bab063c6d84ed99c360fbc76c505d8b321ac482e4f158b32417298bcf3122994e161f99384a4f71a442cf85e6a47b1f3491e927b0aee4a8293dd23d24f61f4c3bf86a71d7a1f2c18287cf262e1e7493d53178eea18f431d8db322114b1e9638f3120a63ffe7488f671ffd33ae7ea8d7926bf2d6c1318b5ca2131cd42e4872ea1f7055c9cc51af8c6e46ba93dc7cd24f61f2c17182e11cf20b343e986a7247a3af426187a909364aac68d8d4d1e42358c87d8528a29f2bdc3e78aeb15fe453a7c5c6a11f1549ee91e8dab24f64aac3e684c31e6949ee93d8a59220a27846d7901f272a256c6fa9109272628a48118dc705c60b845178a3b21fa29947068df9010a251c75e87d30d4e39e416683050f9e1ea467092431e2e4d7c5128a370f9a023c0468ceb15ea2f5c61687d51d9e48f46d58bc105b20b9498b920f1f8a159c2b58a1b139a3b9c8019189237e293c7978a611c16499c5758b031e2a2bfc8159391234e40d49cb8b41207237540ab8d751f82372411f8fe9168e29145a98b69208241145b893771e4a3d44598828b15c137565758f1527222bd457f91a7272e2d043e986a70f9e39e43d48ce1237e2f5c6168ecf178242d45988b3b16aa2da4820904516e23c945a38dd5047e12747e093a2a4f71f346758579247a483a921cd051a124e72792caf515d63c5457f9391234e2cfc7924ceba20a27846d79395203e0c143e782fb05c60b8473c82cd17ae33ac61687d50fa63b3c353923d1b562f0416c82e505ce3af4390871524861c5439083050f9e0b8c1708e79059a1f543e986a7247a36ac17282e71d7a1ea4042880d0f9a02d405980ab097615e484d82810d3249ec7be81571eea360c7e081af1b6637241f491491f761274690922b1c8d490e4ad8085101a1f346fa8a59128e12ec88489cd2726402c5148ea7204628946e391f714ca38346fc9243168e0d1451787a919c228dc9d08b7105023edc0ab8f751b063f046d98d9f047a0fa43838b5b1e2e3fcc5278dbb0a9a15ec81993490f163b4a6ddc9cd220a426c6dd8b310ca61944951828527153ede3e987cf1cf21ea46708dab242a28bc3ea8345139a02144a387cd220a2f5c6168ecf17823df485a8fb71dea0cec59887071e2e3fcc5278d450a9a15ec81991771cfa193c6c7938a9a8b2734882909b1a8a36ea9d0cebd0fa61a9c17182e11cf20b3418287cf05ca36ac91e87d50e421f3492187a919c228bc5a384bb139a02144a3910517ae30b47678bc105b24e846d9928f07ee4e746828d851e2e3fcc527905b1046055c7ba8fc1035e372411e86f516b6148c84d93a51dce2cc46bc80631eda)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4a185447851e4332a1fc7cd27aa50fc21284271d5e50ac75e84cb1ed151167ba80b8a39f10148e754438c563ef2a20ced320fe0fbc9a4543f8f9a4f5475e943f0ba251047db8eaea883173c7b48fb71b6550fe9d687d2a87b06b47e0543b9c2e02f29b7c1dd26dd50e624c900ca18f100c86353bf811a01a49df52278d2a489a797c103020235d28c4d1891e5d4cde0e99336a6df040c9b754378ada158c73e54359e6e483a9dbcbf7185a4edaa11c7a70aee508aa19c57709e6157a7f4c1f11fd1382e14a827ea1bf2d5486f4fcd9c3641fc7e68d7a9ff33fe470554318fa61cd42cf8ed49aa31e9c24a92f91aa214b2a17c49909ea14b29bfc7cf0b624dfa91fcd111aed353e6a7923ea85b49245eb87d317823b3c869542ba6164a8c6bb52418d221ce492054298cee3f0a802cea7200949062b792409fff40448078ffea84f479c5e58be317be2fdc5f990111ecd509635387d29f9b16a42ce8fcca847126c8a55421a7fa407aa0fc1170fe60452700ce0127254a2e9459392a72f2c5c9cb53fd8e6a132c266930b27f9507621085791941506e79b8f8699c715dc9074ce599ca338c3ef54198f9627848829368a82f0a2c13f54158e7215bc8c04f039dd23c0c2245413854a02dc1224e7f92e2035c4b74f679d22403c72d8f671bfa39fc7075411855e4e3aa07c5731f8d49ae2b391831f894a5e94b926aa81b04ec7d14d218fa61e4469053b592de03649da540ba19e148428f8d62a8133abc7b44e6b8b92482473554079b124b12827d04f081540068008f2ea80b1cd497f5403823203b476a54019e2e3caa9ffc7070b4e1bfa98fc2a5263d45e66858d051a1245e2986c2a5261935766f88be2a34f36ac1528f40a0034fc480053a789ea4e9a915d22b088538b61a28e2ca7df27343e589e1220a4fba90dd3972436469a68acaff27514ade2e4920922321f3a799cebd0d5e3da479984c30b924ada9ead3d50f9a3af43e98d150f960c1c87f87ce9a2b130c9fd8f69203e34546ae8e3ca7fb3bb439653fb898615dc7b4901f1e6a35749fcc5d12451379e5ad8b5d04be099c3ef50f98faa0d3473c50d79b3a0932897d319225e251a8a7cd891af14d9e0178118a7d33dd49b54f6194ca3832735ce6b04ed474e5f5870b17d9328627985671f8d45ae1ad829125953d7e6d99015a45215e49074e3d8aee48a490752b7a56e1f2a9d9c2a504fd481e6d98eed0e55326664c9206a78327f49c9501f8e4e21fc3914f838faa1abc7c14f539ea627d29d4cb15272d4f569ea87d50d723ddc3e653d5a7aa43fc3e953efa0163a9a9eacebd27aa3af49f79209275a1f4a83bd20922314f569a08f690d4e1f4a742c15702b235d29f7c7cf27de446475e8e85275a1f4a742cebd1d0a173c43987cf27de1f349ea87fb20ee29641518b7127522b8457b8bd7168e27348c59043272a407c5ff84c30e3a36cc7008d7f272628a48118dc720524f049d980ed01d603a471e8efd0fa62f046ba8c2d1d9e167c38481b91daa46fc6518791258a286c8188a2323ee2994706918716062c649c89035206e40fc82290131cb637f47078e7f202a40445fb8be323ce49245b48b53167e2cc40429150a7671f3c15193ef0f9a4f543fd90770b9e36cc6bf835b2752062c9d987cf05fa1fec674818b023a04dc09c813b1ebe4a9c6bc8061194645ac0dc82491aea32840ab9091062605da9d9c11927de1f343e787fb20ee173c6d993c1098638049c98d7f09964ecc5708a59139a462c82193ef005e1f3c15187fb254e2dc483b818b17ae474c7b08313275e47fc6ba4f618fa636241518085264245447b0809d197d3a167428f68a3ff03bc84851d3945e2bdc3e78b47272a407c5ff8ceb1af2018465182011616474c0ba81771a760cf461691fea3a7328465691d2a78335fc1ad82fd19d20d147af849d024a1ea48a4808527813d7e18c8317275e42446ba53c1a33e4b429eac7cb265e1a9c3e953a999d21f3c0c58ebd00664ea49978f690f96132c3fd82fd0fa64eb49858d7f20ee0a8c1ad93d527ae055c0749211023a04e4834909122d601841898317278209229d8c15727614f569eb87cf1aea4ebc0dc83171c6a328c8348e1124c303ac08c53eb806a00cc2f351ef96b62d74675826704be47ba9f7c7cd27de4fac930538f80da09127f0c5071fc1498675e87d324c24e3c57089cd2316410c80f9395128e4c6494593931452408c5178a3b21fa409c81487d321fe2bdc8828ebd27aa38348c38b03205629643e98f5f185a4fa44ad8a2f0fa643fc57b86a71d9e2f043488b71128e4c645eb8b4717fe4eb49978f690b9e4d0c4f08db320163a9c512936714c2382c574915715fe4e448a79035272e435a9f4c6a7275a3da42e785d11b6648a47f0538f8fa643fc3e7830d05fa1fec15186a70d223af494681d327ae0a0414881f5050e07fc0fe8e351b9206e49c793e91bc643e47b483e91b654fa63e986a727d239e43e986a7026e4a4c8348337275609940c181571c620b2438582cb1bce0b529f4cfdb26823da29c7d0ff0f9e0a8c3fd81d3050207d471a81b9050e0a447a0830d05fa0d149c7929303124fa40808f74a1ff172487f53f7854a3dd47a053f38a12483a7d6c4950e12121429b8fac9bf73dd48f653d5a6324a2c9c989cd2316410c9ca8a29145e28ec87e8a5914c9) (ReplayFast.packedGroup 6 0x4fbc7fd935d27c54fee4e689472632401c9e0918b208628a451d90fd14b23d848c385c9203a408c81387d3268648245ff93fb15ee2c0c81587d30b3e273498c900727822dc476786a717822f5c4f093ef279e4f0c574911722ae2bfc59893910ca63cf4981930926ba1c2478b8dca99b33364a3f8cd6a98f48f4a6a873d1d7a1cb435387d2a9a71f3c2e494d2a9a3288c5128a1b27de15dca294d498fa61c246a48efca9a748f475e94d50e7a1cb435387d2a9ab3af43e694bb29aa18d491e86391b661f4ca50866f0cda1a9ca698307270633dc77f54d3a47a1f4c75e86a7299a1f3aa6ad4d5185a534c57b87d3294253441838ecf17ae1fec91e9105139a531c4a39319200e4f04517918b208628a451d90fd203a408c5ff8ebd0f9a1a449d6934316e24bd4570902914b2535c50d8f59238e514c90c857727de28945e093d0a9af28bca508ebd0f9a48f45ff94c729a20c1c3fd94d329aa1f4c9d692f515c244144e689472632401c9e0918b208628a451d90fd168e1a9c7678af714b23d848c3901d204640a45b88c2d17ae535c51794a1220a2734a6389472632401c9e08a23146e3af43e6923d17fe52eca6883070ff60bf418694d329aa1f4c9d692f515c2462c8218a29147643f43538af70b3e1cd490493431ab617449148a591ec2461c80e902320522c0c8158b7105460a0461686531e7a0a3497b935d20ee29349f793c320062ba48ab932b27223feca2a942ca9af2cc45e0911727864f3c99793eea22f2c0c8158e8d15d22bfc88b94d7269a2c2c5868d890c663b32a6bcb0320563a34574934d15fe3f549629116a5eb0a8c90482810d2217840fa81ff1c6a06e4a5693f71d7e040407492f4a9ab48f4a6094bb1d7a52f43e654d38fa648f43538ebd2999534691e87d30d4e3af4a6687cea99f123423d92aea19f340c24290cea99b1cd42e4872ca4871a9c92154cb875211742225077824604842bb84c31baa045aa3ac42728e9531e91e8ebd0fa6531c83b93aca9931084a2954c7a47a1f4c87f87cea97b18f431d8db3297952765a78aeb29395316202852ea9874a4c7ed54c18f9a1f54a5d8879297f1f54284879d24e550b65e08b4716a640f4a1654bd8eca3da2988c8772621434658c9390a72f4cac7ac91889b974da46e5939721a152ee91e943ea97346247f98f59265534be09b9210a96b178c39654a18fa61f2c3ad94a1296a34bc91e87cd0a0a130c3538efea96f167c2f354b58f964a7c3e65485a90a1f3aa59c7cb0936346c6b1c5291ac614c2a58c1df275d458e3e78af51e9e4e2a72bc79d0f96126c72b91631a36358e6998d629ea743dc8b68f52a95f076c84b54ada6163fbc6c08f74a957460ca2954a985120a7c13e54a78d220e9c72e54a585264992a51d0731ae9528691e943ea93f1f3c57b8f5b1a293bfe9858efe9a8f0a948c8511f83be447a6b1c6fd1ac6351c6bd549d95fe4f82a4dd1f31b0a4e32a4cc06d1fbd37f66fe8e0ea92f01ac06050df9676437aa42ce1f290952563ce8ea127394ed69da8970a9270ee49584dfb83d237ec832508b8f9e387c84583b11c4552465b28de0a91f1cfc3818f96a91b4a0c6f0548ba2163c5aa44c0852475521e9338b02a80f501c96154858766384a8f6d1ed1dbd439e84c90e6a90704249cc542987de50a2760c9711d8225ba942c3ef0cee1992a3fc7a928fe4a12a40caf70f9e2bac7fd8aff15c23d6c9d4547f9b9214a4037824aa8fb35dc84384811da951ee77a877f1ef94346a2a928321a151e62cc91ba9dc73b8c6bc50cf89e6433c28d54779cf21ea424d92c89be73bd43bf8f7ca6f71e6c9bd4e059c0a37ca8bcc49b28b9490e9219178a85b40fc82c942c9b631f3427985771b613b5e1f48ed6a407480c9e154758d220e9c8e354499dea5122a39d0b510763992a38c83b1ef951be0e9923aa8db1ac478a546b9bea402aa34cb0328cf2c649ca546585164dda96cc4f325b1518e1a68fd8a8c30b8ca1f500f979a2f7c5fc90111d2237f470793e7201e2fd45e08ff4a8bf2b847fd4d9d9b3a0922a2ec7a70b624b229ddd4552775516e5aa8b68a1933ee468b90c8a8b327cc0a889f49ff73cb49d493971e9e2bdc7fd4f6797e63d9a8c4ca1b145e4622a2bc4f3253d42963d290a4a6034c040bc915aa0bb132c82e8db29f6f10947db535d9486291478d935c9ea73d4c4f952e9a5d22fca9cdc9f3273627d26fcc2a304ed4e7e2138cf5273d3db635e84fb1ed9409e8138df89b8f371c6fc5029a04e40a281acdc7205137f672d8dfc9c0b396c7025391a72240d2a2ad39116814e569c88b3e9b5f36bc9ca5043a0864e52706ca671c194e4e4ff9392a52f4a5c3e64e3d9c7a1f3280ad0150f994de66d59378a89f1334a274ca199421f326f1cde30fa14eae9d587d4a8a732843e64f518c723d426dbc4ff0f9946c63a691b09d433a843e84f158c6a3c52743c2f50e7a3a1c72e4fcf9a0e3f3a910ccf92441491e63f9246a83b50743e653a78d5a4e9a8b5c2f922d54e169c287d0a69736ac9a54d1f9a3e36da96bc08125ad4ae639e92b8a2e745cc3e5508f8a0a1ab424c908e9bb33b0c6ec54519d861f241df4ddb81da376a6eecdc91bb94a0e9418f18a8573abca15544f8f960ee4a26c57721b1395628384030aee3952a25c499239d51260ac805d02d9353e3d38d4ea863)) (q (ReplayFast.packedGroup 6 0x32666548c991f61495e92b888122cd493e9278d74aa2b0abc05d55139b9217f47c855119c22476c03193c4a1eb12ec87a550f96aa40f481f9045202637f46fb90112a1b2fdc5f191e72492542e7478b68aa133bd419e8f8caa0f3cdc3e68509241d3bde39a8ef6aa0b19ec33f87e0a377165c8dd548ba972522c99555038d521f4aa80c7cf05fe06ec7c854ff8eb24b2270cc5111c31414e7fa9052a79f4f3c9e154fda2da4682a7dd045284d53e65b39230994f018c65393c4a9ef1f2c0828301226e3c74a7a527d831649f2a7ac7cb20d235e407891b8a1c301a48705497818a525a851c10521461f2a95fc7cf055e4afaa79c7cd0ac215c47e354f1a0d246e2a77c7cf1d7a36fc7c894ed905e3e726e2c8830e4935866b08d690df1439687286251b89327e1628f0c995732ac64f8248a3bf1f448ef8fb4994f1f4465691df194d530680c87cb13c227a4a6054eb944628f487e54e9991632140358e27049145e63ac9178994f32b46538fb4a9cf482413b54e59b5609daa71cd751eea01048d554e18f9e070c15192c100da43ba651c1c319454f6e9ed87d299c748249ab53cfa63240644f493c1279d426684c8ce2a9bf2fdca6ed0112299536e6d992229c5715e471552858d224a127f9c9711fe5536630e9250a69b35d483292dc9d7f1a4475f542d8a82418283bcae122c54bde1fc8f7aa10b16b484254d780be3eaa97ac06f08aa02e28d2c7d50a12469266bc5091f11364e284941a9b2b15b43bd8d949e873d0c6c94ff983c64d1a753d319203227a49e0900b1d4e4f3c50d8a2f1ff1372e98592211aed445e0f19116a55b4ab43e950e5a1ca189c6e253e38faa1dfc9f15117a22e1f5435c8f76a6074d7410d8f1aa7c7418c7bf4cd98d324dda88bc365097615ac9bc9222a223089c888542b9c2a50aa90cd2192395506e022941b01794f467549219999e3e4274cc5c91d314b4679b92d0a1530a4c8549264a38f39647bf53df84224f7a9fdce8d206d52261499488a3b7084410b91daa9a3064c7b24da1836a084410751b3820a41a409a4f1b9486291478d938d02fa087c8d95301a15209e28edd1db26014f7e0d98f92a9034ea4a4093df1b424e3499554798d5651e291cc6912471339e6e485b125294ab63c892ac9f4f03bc7d352ad8fa61d0c95653898e9a4e2288cc69107563972a69c56b29a5531e7ba91aaa4af1f542849256a9a7460c7e252fd807a3aa2930cf7504fd49663ea84ff24b14a9ea0d80b8a33f35e4708803d041d364e6c987e09a5b043469652d1893a13646e052fb89324bea8edc18302fe35e2849c1572125530688293c09ee7181c3018cde9dc714ac430852c9fcf05647f35157a4524a5a9d8c34b0fbd4d561a59354a8fb1e44a3e5305a60a3f12897c2f51e753e8e71091baa87732eca1d53bb999a33447ce4dff998a35d2a13cb47250641649188de1284d4ae601e821723e94db6153936c9a5b042c6ba4ce9808a0a9c94a861f041d4f5635791d8a97717249c3c7350d4e4e1a966c6c121e13e067c088851efd357e6af8d5b0e5952863ea86a91eed51863e6946129421f5443c94bea05b2bd43e79031205a2c2c58692cd160618848c391f329ab29347064d298ba25022a50d4a11a520c1c5eb82fd29aa0d945ff8a5906b65184a5d8b71139a462c821901d27aa286c5139023145e28ec9048d5b19d21f3488282a31a5a041c26184cb099a1c743898db313c248a48ba8e151a5627a46168b472782288c87e8a371ec2409c3e98bc11d9e4ae44e6918b2086289c51d910513c227a49e090fd203a408c7b0902705460c1c5eb82fd0ff62dc49048dff1eb64fbc80193cf2786499c81785c915ee4f5c5818b1927224eeca40932b148645b478d935d271a4c04834803101aa3e8a95ccae10b92461c57b8b0320564ae49f78df5263244bc4ad8947276215e40c580852642420c8a88289013e3524598935d1d1a29349e18ae922ae2bfc9dd93a927be368496193451b0e3b8a95ccaf720064f3c9e18ae922ae2bfc9c893bb25723fea696d4d506ca3af43e986a71ed134a6a5d85c90f9d4f56a5094d527aa0d94a3094bb1d7a1f3427992091ab633a42e485d10f9e1fec17e940919f618e46958d291a5a3dcc1ad84f324d61f3c15184f3020e53040c58f370af2476c042806b26424b448cf8095068a4a9c9308e169ee71a449208567194249ac7b992fd0af61c743e987911da64c22930d06924c150266d99408a7ab1f34a3087d510f252fa9b2c69126c953067e3851521054ae699593a9243f487c9ae54bb9d7a535417193ad0fa550fe6fa941d12b538b619b8e2c99bf1bfc42a86faa8c35184a6ac7cd29aa337ca1f94bb0c7218d46d985d11d5e4ae2a25c7a7289550fe66f923d29aa1cf475e87cd0e5a50fc35d86391b661c9aa34d18728d1337e91e94d50e7a337c5ff94c11d7a1f34a509105145e27348c59043203a2d1c9ea94d3060e0c345eb94c72412356c3e98bc10d4e3b3c5b89343223237e4151894705024c646738699200e4f045148a3b204643f452c94d11ec228dc81381fd15c252f42e485d1230e30b457b922927f63d648e3921927a14fee50d93fb12b615e4058911727864f3c52693ef26ba126c66c51178b922bdc581902b2412251c98c8b710fa63b3c3538bc117fe2ba488b915716624e4499793bb1e7a) (ReplayFast.packedGroup 6 0x4f3e3ea8e491ddd448e0829122a69b34fc69a852a9b5f36bc4f990432316273440f89f4995332a43e8548983a6522279fcf3f0f9934b6696934c9983159c6604def9bde4f3a84cd0990f99536ea6d87cca7131ae49c45481a9021f3aa69d4d30f9952aea5587cca90b340ca4250cf9a16433a7d1ccfd1f4535163c88d44a73f33e49cf537f99ea4dfa958ccf5256132b665687d09adb35b4a1654d782b2535a842c6ab2109338e0f18ce2a3771aac8dd54ef8e9a53ba6cac6971b294f7e9ef87ce9c5b38b43ea54938982524a897c1d5225d4ae695c87cea18f18e48634e659cca1f52a39d4730fa9523ea4787d2a1d743ac3e95429a8521f42a31d4630fa94b662bc92d8a8af515c3e652a38c6a4a8a8e1c63723853dfe3ea8f8d10f63dfaa97c7730fa9544e90495129c3312fc70c50e18102438297acf3725e9488e91187cca1bb079486e52cd8c764b32a0ac77d2829447e160911e9f6f18e47db4fe58d323f926d3cda716b554b603191deaa570d940ed94649d6333e467f87d50f363ac2a56cc89190a46827a2cc8f19164682739c7d10356094c9374fb18e9a4422a5dc74d297532d63578ef69927332c6498cb4a5ef0f8c97b5527aa4e1f4266bccd70fa93ade6c48eb69cf71e1c3c587e0a99f3af439554c39c223e4a8e3d1c70fa93e4e3e78e350ff63e4a7c0cf810fa93eae3ea8e8521694c5e5f98c2b262d48fe3e880651fa61f4c3579508a4eb1f4c5e092749a83350491f529b851a0a149495529856602149924da796ba3f546d35275979649d284ec4ff0f023e3293acbd71d9e49d2a93c1a71fa5531e3e781e3298d359601e8e24a53f1f3494f8db3241e3cdc78e55218cda54829f9d3f30f99531e1829294aa4354843e94d61854e01148d5552197fe54843e68d610a12190431f8db3241e1f2c08294c706023cdc78f8f1d1aca18dc3e8887b0d5e549c34c909d0d321abc5ff87cd0a1236cc90787cb020a531c79b83011e3a15c42bd920903d207ac88495290e8e3dd46ba918f0eee3e3494d80691d0a3eaa94dd29b29e942769bb83651f1a389c95455278d5e549c5ff8d610f9604143e685090c8218fc6d9920f1e6e54841808f1d1aca15c42bd86370fa221ec39a8d95221217243a3909d0516076ca32836306ba0d947c68ef50eee4aa47e98e430fc24a6c73781fb1b1e53d42f8826f0756530a84ecbff0c7e1904a9087cd1b663584284920f1e6e1724a9486af22121cd4a9387cb020a0c0478e85710af618dc3e8887b213a533c8628d8729ea39ec7d88253054a01b40db834d049d531e3e781e3298d4276213909d074e39caa93cbff1ac21f2c08287cd0a12190431f8db3241e3cdca9083011e3a18dc3e882df05ba1cf416d82f526ee1f4c34c86af2a4e02341528276aa4f531c88485c92a52486494c94f51b0e4314a938bff249617e488e5527aa4e533e320863f299e3922a63d4c70f9d35963e685090c8218fc6d9920f1e6e2ffca908d610f960c0431b87d110f6041478e8d6529ea3d1416f82dd05b64a64a56952900be4862a94cd8122e635dc8c18ec3213948663e581051aea4d3401f810f1d39359603187d09e8b017c7a286af0fa53d165ff87cb060204143e685091b66483c79b8f1d29ea15c42bd87d31cf636048b98f451aee460c76187cf0bae427273dc73517fe41940828e7b0d320a2c6ca8d6505161a645ff906506020d9417482711f1a4a643bb8d75269a00fc1d68e992431359689182bd057e3e349a6936d0eee0eb46b24e7b97fe4194082937706ca0ba47c692990ef61ddc6ba934d24c200b41d687cf1cf63a626b2ce990f9d39ee8848747231d3f261ae8fc8a5371f443e986af2a124a6c7d94d618f9a1424320863f213147269a280eb02d5431670f85c91a46431294cc1a52531352e42385eaaa4f0e9c3e785d11b664ac43e986af0e6a39cc39752b18ba236cc958537f8f9e1d349bf55218d724dcc3e586370fa2190443d863f17fe5484a938cf70f9a36cc28492971a960d9441a82e305da49cc77a920f2562109ca838ec31f8a4b440c78567201a1f3c94a82a7239246ac13a8ca89a9718fc3e695270c8236cca9086370fa221ec3e685090d724dcc3e58bff241e4ac421383a72a0e15c42bd8ec31f8a04142b68d4b26e61f2c5ff81e3060a0a9c96892792636403437a86f92396472438887451b0e35842f495230c5a39ea6a5c7cf0e9a44243e955278d7218dc3e8864110f618fc5ff8e511c9236eca1c84990e361f3c7d086f92a4e1ae443d8e4909321be45ff863f0c8236ec38d8e511f42352ca1c87112a424dcc6b2836524e61b3c3e94d658f9e078c3e5920f1e6e041402282a726363592a93c28b17fe078c728937717fe0d9493986cf0fa53596a928d619ac235942f755258f963a048e48d872a4735ec76d8d22aa432ffc2e887191b755326a6487ccaa3f06440668f9ea4c30a9c9304dc59b8a1c9aa8ed2d12a37206c7d255198ace111422383a907da41fa657cdab04fd32b603182571f6532a60318ca91f663314656922d1eea32bc0b55517851e4c82a63c7cb1e6e15e47a282a7008a4724a8094c69f631f543e68d950d5e14243cf92571f1a18fc32086670cd61ddc6d9920f221215c42bd87470fc23a6472183a7075237a47de8e490b36119ca678d7aa4af495c3ea54ed8f9e0c1c02294ed2581))) (q (q (ReplayFast.packedGroup 6 0x4a8caab4c7d9f6e50aa63dc045060a3e4265bccb70f9e31ec70093c727de4c644a38c7d02b2332487f87d2999302141b2906526d532de63d8e01278e4fbc98c89470f9a15e42108c7d0f9632dc99e8085054e43747428a591902360c0ef9321284e4f0c66480a301421f4418c943f1e6a36cc7db906f14364b84511916d240131ee99e8c7b0b06483a63dc4c30f994ef69de8d74a4ef1d6493b52e1835e4b846698fdca0174c648054deb880a1a7c22c50cf8ace0fcc3c890ce9a47026c6d25061a67a4f2a759d33d1f8d35b630d86191ada3acc8304c7d98fa320c7424f098a6e3c24691510ba21643dc88a4cc9a1de09da900ca2f2401445670f8d239a46445265bccb7064233246f587cb1c024f1c3e693ef2632251c63d8df52632251c895920912b610841908083054a45943e8933d0fa61cd42cf93652af931ee63f8c7b22d13d563e9859b0e0e3e5a807d00f1ea937ae6f587d2a9b3536430e83a9201d37ae3e68cc9064232dc6f582eb18fe4fa26f5cdeb098650126f5cc7f1eea3fba664ccc9063a0c9c19081591c761f346f587d31c5e4adc7004e2f8f9a0c849e38e2f27de130ca024e2fa632251c7178f4ca56f130ca024cc9863a0c8499e920919920c8495b4cc9928e4c6494593c71d0a4fbc6c18cc90fa64f4c4ad90ad054a55ec9b553d3928e4c6494593c727de1f344e6933f12e225bc73f846f27a6399c8c18567098636c29e9ca1b144629645178a3727864f4c526506b9b92337a8b6ca4322da056c8354ccd999a334c126514fa2ba39fc8a78f16a60327a49e04e2fa1fe38ba8b4d16905264c02ac1ca591ec13e5e7cb87d2a78f29649e35427a1de545aab6c7cf191a323cab652b383664aca6f0cb4716662cec5aa950b20823c646f091e7208e509aac0c6b9265d3e167c287d2aaff1be444186f6aafb1f342bc8fc6aaf702c4122557994762942abbce7f27a534563e78af51e9e3452ab2c7cf1c6a3e7475e9564aaeb51847c855739fb2126c3d486a70e9e1bf2648c1e3192155c66d9930b26ad55be15193deaadb0a8ca61556b81de391aab4c3f3089946062b69180a9df078c95751258e9244927c6c5091f1947363a691cd29dd4b8e3a792e2aacf41fc66f4e4f8e6e393aab2d20903aa407a9a8d35121a94b3e1a68f469d073a0c3ea4dcd8fa61aa42cd8dcd265a03b49674e6d9d7a0c1473651498f5212748a4556381d2484283cc1b920f1422e3e785c92115388e1d88e22aaa7159caa955618f9e06ec9605559aab21f2a913c56d244d4ffe35493fea11334246829088aabf125438486a70df155763e580452ab71f2c0799559860e3702a1ec1a5287945661d3927aa5fb1f3c708830725fa4562aabc7a71f6e4e0aa18c17102ea3bd4a184c91a4124eb27b1c73d0e6e41f28bdd17b1ec53e5e7cb88511f354e9e26593a699334b6c64c4f8b8f4216043a58f8aaa87550c3ea527f9d7a49faa82d50516b94dd63a79374aa733b84a9c54c38f9e074ca614ccb999632446ba555589861d3c391555387da4d2299cc039267146ce1f38442a15f19048574d658f9604ec6b255258a12473a957c2a32345443e151828099ab0e9c92d5501898644bc3e555519d7a1d348fa530786ca078c153937704ee1a64046808f1dbe4c1c082912f0fa655449238f7501e643ea983d3070f95491e0228305054e078c0dd92472a0233a47378de89d731f3425d8eb8a60f4f34aa8836503c64ddc34c8df9011a023c76f82af0ece0d340e18333260e335417f8edf03c644bc79d92950e7a1f4c2e48ce91bd217a47378597074e443c9274cd5a7961f2aaa8d55106ca078c9bb86991bf202340478edf0f9a0abc0828305225e011479d82f105e61f4c66a83651bf202340478edf03c61f4c79d873d225e011408293770d320abc3b287631b9206e47ba92af21f6127437c92c90e121c1c38d87190e9a541ca924cd5a52a083c6748cd51d12336c874834506964ec43e8929b0322389266ac08d011e3b7c0f183650fa644bc02283050eca4a541078ce91f6243a46f484cd09961f4473785971aee3924a74924f260e3f74122833319aa02bc8d95551a55e1f2a8d9ccb123654abe3b393caa60f190431e93070fa1403e43385e8a097412c807525da87e4fbaa6fcbe3208e537a93acbe324e9472612991c91c4d55363e590712a9948be2bb922e9d070d347414e3b9d0a0b1473c554f8a6234cc2944f398f9a3ce4aa786af26c6159427f8e3b2066147c2928523285e393279cd54f0d5e4d8c27f863b0c7a3ce4243925d255e39348e2554f8f9a445c8d887cea36b46d43e752a38d764a8aaa6c7cb1e921fec72355438d5e550aaa5c74d27fd55261529416aa8f07a4a725255a0c64952aa2ce4923b14cc68618e1e997f32fc99853e38faa18ec9f14d7d83d635f2aa1c7811efd550601c8da4aa7f07ac895553d9b560a9413b5325853e0a149924e238c3a388a6fcc1e31bf154ee3e782af03864b028c6c6e717ad45668ac8d78aa1b2cec5aa903d207e4114a86918caa731ae43a68722a28f1ae43a69146aa6f48c4a9ace8f16c93c3e3ea86af1e1d51b62ea946ca8e31f54a388ef2aa671ea41a692c89f2b1a443c587410ada3e52738c7571ce143e63ea82bd06ca43e2a98c3e7269139c63518e709a97352c2f7542d9b560a949924caf854a32ba9d8c3452761) (ReplayFast.packedGroup 6 0x4ac2842c5c7210951e631a9478a927172ca4950c789ee431aa57c365295d471621391c4a87f10844ad502594b227846d78a2f204a50fc6e394c121f952164f08daf1c02521452c8dc71ec24974677520b8c82482a664d0231991564e7b08dc6999333246e350fda1fa3d82780c7551e0133ce6fa901899df28a451291f699db0af48915591945e3d64abc5485a03a28a481155959c92459aa71c6b9234943f65148a3b21f94afe70b80a4a97b1f34a64c579299141d66d78a1b203a289c8115025945e407481290231eb2286c51351efa3de05240a58de69e0b3c143e693070f9e18f431d94bb0fa53c163e68f050c7618f42e49146a9470a9478e80390202040ca514f059e0a1f32ab1c18f0202558a782cf0520ea1d9431e863b1b6652f475e8dbf1ed64afc6c095710fa532ae0358cab01754afe3e582a520e61f3c87792bf0372538c7ba959501793c163b3863d0c763cdc3e68db31aa23cd283ac7cd0c7618f46d98d510ece15e479a506da0da41d29cbc74d275947466d591d09fef3fdc9cb50338aca40ca991c1e3264550bea178517257949fe6df8ebd0f963e9440d927eaa3b1f2c79b849d2a3956362bb93f29b27074ca0b4c7b98f61f3a66ec065067a46da89dc6cb224146de0ab91b6a3db4c2c87a541f8e9643928b4d2090b92545c3e7527da4fa062c0758d791c2e45a294ed29d1d0e507a6a8cdab1aa247b489d8421084a213c8c18cdd0d7214246c08db30f9e0abc0228d932a0e4a9c6b09073237a1f3c8778045055e565475e8f6899bb33743e555958f9e3e4464b81b91976040c6ba4f6583260d2c1b08f64a27747b43e782af0a1236ac3e9913b0fa2565428487d322761f44ac684bb26823c14a42870f0e2e15443a5874f1d7a47b43e7804519f233f467f82af0d721e746d5959119da33bc679813d23721274294954f0a62114cac985971b2a3e8c6a590e51f7e36642048f9d1e4e37240e18fd12abe1d846ed9132ab2314243e9913b0fa256349a08f05290a1c3c38b85510e9e3af48f687cf008a33e4157879d1b561084ac985971f46352cac892b3043a3e72acac35b051a09f2ac9c1d32a91564602282af2b2201bc035852920d212748dc5591817206440c98d9d06364ec4142827cab1f06449d8558d9aa21ae476487d29e0b1f2c2bb84c327e5521667e8cff261633f46a886b90e464ff43e951ed9aa243fc3e9501b8d3209f26a8cdab06ca35443e8936b20363604832806d29ad406e8c183651b564dac6a887d11ff2406c3e78105214216b40f58425084e38843ce91ed020a0d947fc87cf0b5a07ac21284271c421e7402f90651dbe52128f6cdfb23da521684990fb0e9a42aa80dcd510fa20d946d5936b24123fe43e78425084e3884284879d0f9646f42bb849b0eb2406c8c185ad0e02553ca42907f0fa5406e6c094d720c93ca6794901b17e945961529164a75f0c0c1588f64a1e30c0c7b24d51884a354496690f09aa30d946d58df90f9d43c6a5d87d2a0a7414c9f35277a4ee1f2a6cfc7911b3d3e8e67f8e491f45356e5a38f18aa6b2ccc3e88e092a693c563558f151ab643c269bc3ab1a6d486e88287caa93f527c90d93a8a1931f3c30e90c8a50b38549424cc580d632ac91b54b18f964a4c08291b8a9ff126ca7f558b867a4ef61b282bd066555867488e04a48f491c192920926ee0a9c7f7808f29ca558432093bcaac30c949049247054e3fbc04794e526ee4ef49048325054e539499e92471fde023c2e493cb0f9601149bb869910e60c9c97b84031ea23dec3e88e8524f2558435c958b087a52c47378cc50bca3e447c98ebd1aa23b6aac5d3cb0f96172443992091f8a1c5c6a894b11cde33147c987d31db617941d4958b1af54ef66bf831f064e4cf40ab8e85277a4ebc03792631e0a1f42ac5c5a92acd491e9049247064a055c9b655898f9a4d1c2b38fc4a48f1f349238d831b6631fcac487cb241206e498586c70b923da475e9294a48f0c9490492470f960a9c13b808f2b11491e1828719064a0c9c9049377054e011434c82772a26023c8978e850fa6360c2e892471b75562699e8e851b064262ac3cf070e4a48246e755858faa190492b557b9f663ed434c8e6f0bd93f261a0818d051a3f22856c1db06ca0bbaa21c0451cc133960828c8f1916321c18094f4a7330b1c9cc5127a24e112266ec509098615dc907517b8ac645ec6d34fd39fa63ebc66e8ce49ae7389c6bc92b3049935ae904827e9adf35c46b78d6b1ae6463ca2152598faa18dc92c4dc18c6e3df2a8dd51b1b814f4e16382c51ee94ade877936ca2ef2bdc3e7902b206245dc8c34e2f858e0bac9f45405a7ba2ceaa6fd1e729bd49d65eb904524e9373e3e782a31b9d45a601780a4a98b1e7ca6253658d5e3c1a895c7cf054e5582667c7cf298e078c1538045199e3a02900c24b1fba01bc3d48528a2db1f2c4ef8f6f26013326a758f609d5b1cd42cb8eaca377173c8dd53ef8d3243328f1c10523c54f1e77a833d297d54b6713952d1af140be1d5856b24723afc9855355861a4d5289dc77f2275369e2b1856d0fc1532e261874f0e5d4cb63e9859b265942363e986910b3e4234a6590bf1af53fb63ea82c11fd93ade75b8da6aa0b54145ad50938586424a815d02b205e4d3c581528b869a4b9265bccb712b637d494593c720c24fbaaabc5c90b62)) (q (ReplayFast.packedGroup 6 0x401c3e78af72bbe2f5c5e0932d1f323c5c804928f23ee40a4ac485511a2212ec26591a914b227347b09187262a3a34767878115c2251c4ad87d11d1e2ccc5b89203145e2ba48aa85710af652fc3ce939f297240e4983945f17fe37849c58b0d27da4b0cae4870524d234f4aa9558999c65622803c7d30d5e1e04882873525162b8426d89e112b633cc4f4959d2b0e576c3e882a5261e251c7478b3316e23b0c2e48f4f1782401c2e486af0e6a3cdcaec91392a3603c4ae88107020a3b42ae8c7810d5e4d4415287d11e6e3c74ae892e4a00f2f5c87f8ecf246a3ec47aa8f99139a34442658f1723522964a4290071bde2d1c8fb8ae91ec243f4ae9918721a22d4c81c8b69207e492482291e717c62fdc51794bf273e52e4983945f22c6356c70392311ffa2f2c7fa92c6abc73c5ca5c55e183c634e2aefcec31e6e136caac55dda9ca3f12aacc2a520e655646418f2ea7eb35e49fa9338a517576c3e8946503b64a343e790ff0fa53a7674e813b251557462b3878124164f5431f94daabb715e479b85671d861a44aed8d170fa61a9c3c8859f0af657449849241288134ee7828d3aabb736ac2a893591cd61f4c39a8fb11b8a37e43e755d99e6e0a948398427084a15447768ed122e64194a7255d780d6034405d55d59b563faaae9d0fd2b455746691930caad704dcab553f580de01ac9fa8ee2ab9f0d949b54e319eea5522710ce211eed54363e88b332a1955a61a694f6aab31f3ca60d4c12ab1484e3a692129a2f346468b9568a1e31f543e8828521e24a6c96d8e3102d23ed2ae6c4692aa53a0e3ea8e83104657329adc13702764d6c9724d238122348aae6c7d5069a0af47eb509d8faa1aa484e53af867204e409e95cb25b64ec41af93aeab9701ac06782a1017552d62f094b4ab9315ec87254ed8f9e070c15794ecab8f32c46ba4e61820a3982ae2c2cf05a6546aae1d2f528a53fce4a38ff2a72b30b46a88c2aa7eb12749fa505f8b8e417a8e0c6a92382528277ccef91e0a1dd2ad0d5a10f994556a3391552729537e81f924929bd570650d92a4ab7f0d241a187deab7b527ca2f55bb9eae2d1c5a7519980ca4662adccae11e5a3fec9ca950ca4ab49543ea55b789961c92a98c5672a61535eac88a1b29d53aae3e781e3236955a62b395689bb73b0c6ed52bd9aee36cc95e4df986ca37e2842d0850fa534de69b8eaaab6b01b478850858f9e1d348428f050fa216b4ada94d6ab6356c470954d7a10a3c143e883651b063dd49f4906500da535aadac365058e055c7a39399093a54caad9c57b194156c668b85eaa2bf553c8af5085a10a1f3a825cffd1be22f8c825521d8f3a53fa6d0c307008a0a9c6d0505f8b2e417a6f1c6911bc53a8e75187cca41b14bc906951d0a5941f608282f520f942b617a90aca5072d1c9414ca3869a328a962d2c5243956be3e781e32a75459e3ea863f22cd56b6868934f2721428e21081050f9615f4851540f8842158ca0755ab8fa24a4c94d95a984d63eca8b6d31922da273290dc9df2435568ea339395269f4d3c57f4db59b6a20cc7ce52b58a5e4b44771512b99f633f428994d299071f3c6418c8121de44aaaa0c0c72a81349630085f90bdd325e75e874f1976325a69cd20921e950d6a1a90729a6334c469c8ee29a4f349c6929384a6334c649e09393256a402aa8dd51b0f95415e2799056ab4f0d9472755a19aa24bbaad2c2a72b49392e75a87cd23621f3c15182ed106a392c3e595a11e6e569c13a85792b45569e3e6856b097650b491155a58f9e1f2cad1cd61236956863e684bb27e5392e3e684bb1c96173c2e88e59241e15dc3e64eb59d6a12ec3e6559fa65646849f852a5a00a33bc9e1556faade4a942f7559da20a4f02acdcdf12279566615181d3282d543e88293f0a80b5014a874eb58e761ae439285d11d6a1f3472894d3211e1f4aab7c7cf03a655baacbcebd060a1caa8e0c77f1e0a4702899d06904b6098494950818f9642048dc4ddb808a3b12751c56b1d4550461a681c32821562e1a68e852b153c9e1f88d350d22367a7e9d3bb1fa536667b091769f47402c9f8538f81e60b4c9c78d749e931f2c7a48e2501e200e47134cef945e4fc29c2c5770a514bae38484f125d537d66fa93c127264ad4a35521b99e627a49c9916d139a51aa988d3110fa13dbe803928f139a3dbc90d53118b3e1e449889384a4bb53244ad4cc9a0423322ac9d0032af6408cac895929bc337843e84f098a723c22ab9d4632ae53c8e6798f22a72b2c6c9ca5455963651529c8cb1b272140ae58c9454a4cf499c81550fda4ce2c128c3d187205538365278e0ca787293c9e14daf9b5e289aac3cdaf145140766d7901ca087410c513557ba08628a2801d04320394cfe99f9002a00f4cfc5125319a632401a80cd319203137d66fa9006997f32fc3e854a3a9461f2a8efd1df2af53b467689586aa5b54b43e855638ad6558aa60c8190f9e373c07990eea0db32048364e2f85d238ba917d22f0f9938ee71d87d4a38b47143e6527f8e9e49faac6c4c32b193d961588f649b3f367c3e851e3a3c61f2aa21d4430f954e660849398a13b42743ea539f8d7247028f0c78d23c14f8e67e93e29f631a9c7d84cf799ee4e7aa71d4e30fa940ce81987cc9adf11b46b74ce599ca1f2a6bec08f1af94a8e2e792a2a6ff33dc9bf52b199f2) (ReplayFast.packedGroup 6 0x14e495a50ad820a42b292fc4f31eb2497c3e9953d1aa24d0c39a93a72306165c7cb90f90dce4eb2a9ed5db0ace3f1a7accf592a7a109c2128e2128fa0d9487a90ff0fa5388671087d4a1eb54f4a3e8a591d8610846d58f59084e0d9421285672bb65464a15895b19e63abc997930b21ea3804abd95911ec2521488289e1139a51ac947920324ce28bc8c184f3168e16545ff8b71272a1a445eb8af71f7e521c7e78d1d274a1f4c5e08d091d9e496c81e8f17086e55027e7c7cf03a649940fa81f928c247d2a3ecf5928fa54f421284271b563d64aed8d511f9e49027c7c7d50f363e3aa3ec7d50f0a52fa7e7c7d321fe1e442cf90871f9e1a4439a85c928fa360c7f5936b218a3c242798ff31e4e420a920c7cf084a109c3e990870f22167c6d5869124821cd4984947d0b9e37e4aea93ad283e13cc37186e50a61507e396941f0bdd54f6aed84f30ace3f1a6aac1db28c9439615190e49eb33d643ea879d1e1e1f4a82ac3ab20aa355484a50e583c609da7accf5921ca0d9487f87d2a1cb43943e88f59054a3544a9e87d321fe551c7f9c1eb05d63eaaaa7d54f1af54396aed94529eb313cc3e78f5921ca36ac6fc50e5abb6159c7e34f5995ee1f3c3e88e8f16662f5caed856717fe2964a8c8fc71f0e460c2109395220a135c25d85cf12b62dc44f08e01139a5214679946b145e55ec9478f592af2480c7b09267290e455474690390fa63b3c9d6874b21ca3fcc9958bc1280943962e787d10f9e36acacc87350b2e352c5178b710842256c9ca8b3323c23ab487284370862420c4a3897129724f7459d8b552a1649246d1959b2462356c33891ba9fe710e42198ff29f7f340c7df904f1bb13bbe3ea8eef0b9219047584e4183d654fc96e808f075a3904221559d93d2567273ac6cb0da2352a928c7a7214d451e87f8fb1210a36ca758c7d50d723ac48a34d1d9a3a49427dfcd071f7e39d2a8cc4fb09963e1aaedc4f32bb53f5e21384251dd94f3e26593cea5b70c043ea91ab027a04e415e8ced26ee0bcc14295bf25b63f5a64dc2a721de023464d4d539aa65462826c5c926ad51469d494549937326c05c4d118e9a3abc397547d8fa6167ca3e4d539aa63eba74fcda92abe100c74f55e3ab8a4b0299dd3a927ba4cecaf155a58f9e078cad2556f9b563f129ddc7351dda1c92959c51f1f41343e68795949b270a9c6c951f9a3f249828d5c3490552534273ec7a71cfa16bc37f9129aafe127493f5541928e52e268bd48722a9574e57495d2a4d74a3c80255db8af2576a64cc1ef04263262aedc7d32bb61f543c094beabb70a943e995db09b63cdc761836506c249ac26581071a2e43fc3e7954107ce36cc9fe930b0b2e3af46b28cbb1c4a44a434c827523564aca894c7d11c4e366c7d9912925b64eecab755419d863cdc26d87d324d6041c68b95db06ca43fcaa0857b0ae23444a2883c3209a3bacaac86a70aa2159c9a48d192bae04dc65d8e471d7a12749fe8cfd1f5e4be437e879d0a4e385aaebcf37054a15442b3810721fe55049a495d70af65564353940b0d3209d413991e11b4a4bd476980d7192e337c6bc93fd1b1633f4860866d1bb9502e79b82a50aa2159c08390ff2a824d24aeb87cf0fa2502c09d907120d233449378c911d7a4eeaa05cf37054a15442b3810721fe55049a495d72ab21f3c7128ebd27fa3244a058cfd19a2322499c93f500de1e743d38e16aadf572c6bc4faf8e061c14769918f23c1385e32290c099a31f3c3e88d791c4e06cc9378cd11f2555063e787d1054a41cc69180852a824544a138da5192255ac0498e171d7a389c9dd8fae9a2f49ac25d81070aa2576c1b0835b1d861f4c2b387910d4e15ec68b87d32bb60d9487f4d178f9e49043488d172ade167c39a91c10d4e1e4479b82a520e6348c04293211b4a324487780990196025c93f8cb3196238b4a01556fa8824f6a959c7350f9e4eb475e8d65197635e4959956f1f3941762658fb71c2a4172935d5db06ca1f4c2b38fc5084e109477693a71d9249aa81ecaf715d64f74ad68aff28aa2d4c81e92d529bd38b67169292a5171ceca6985cf1b89561e6a88fc49a7734ec9ac55db8af2576c3e88b3316e2136c4f08f371d86256c1528cf3261e27a44a3959d2b0e4a2c57087d3220a401c61695350f9e2bdcaac8bd71d9e4c745ff93af0aa212ec52c89cd290a28bcac8946b1ec24a3c8c3931524063a34574915515fe2f04adc950d29724ea44b7915d2b9a501a9d7cec31e6e136caed87d10fa6401ca9a931d0e6a159c6e29343244539868ae92c4a63b1f3c3ea82a520e60414755931d1cc237e48f193af0372023cae39252aa6b401c61687d50fa6441439a928b15c2136c4f0895b19e627a4ace95872bb61f44152930f128e3b0c79b8e8f16662dc42e48f4f178254d425d8a59139a5214a35928f23ee3d848c38e8d21fe1a9c767874d1eaa3a0c5eb920315d2574c81c903f208a45342fd86051cc2078c8f18d4b19be41c49bb849d1cde1c2ca9990f0aa6b3ec43e9514d96662b84ac395911ec22bd498a9467145e2f5c76787d128d64a3c9018ae915fe4ea459d8b552a1649248f38be317ee45347988bf317be2f2c9188d5b2a6a1e9c83b8ce12bc5401e3e991050e6a4a2c57084db13c240744ad8cf313d25674ac390232bb61f44152930f128e2ccc3c086af282a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x562c1528085232234ec3e8558ba0ae562c95691650fa14ab69568e02ab171f541b295dc9a2b2ba468a5165810a459276ec1911db9534615894d09bdb28bc8004e03abba1f5482b82a506ca380c98787d09c071f4caee90570d4e1cd404283651fde0a9408286911c06167c9f58ded05be3d3293acf370af6390cad251e1a31e47847215057a0ae1f441f992750fa6562c79c8de2a9931a6414585c72161415eac5905724ea13fc8e282a529924bcc3e987812bba40cc6d58425285a418c34c828b21aa551ca7b92551e6e4154a83558b8fa649d4ac5927529923de46d58425084e1f4c83195dd285a1a64145828d054a0a149ad9136ab1747043e85547854a0d94ae7954703d6562a89bc7d30f0213fc86a9137054a4bccaee81052b5e0c0474491b929ea03cc94f8d7d1b063ab42cb8d75075a01b49b081611e213de615294c925e6577493a87d309fe159c7bc8fc71e6e55a4a7b87a91e1d5326a64909d0fa55326a6495dd0ace1f4c08292750f021aa46a895b306ca1e74ac6941528a64aec9118eab260e1c6c8a38d7f07ce54c47208ed31dbe4c2474d86ff1cde12746e490fb1c4149d6aee90f909e649d48e282a52bba1f541b28ccd1b561094a728df9241234443e74ccd9d7249d2688c4bb0e76344293ac2a52bba1f541b28567020a49d47a091a72a56076c17a936f26964dc404687d12b224ddc76f83f30d320a1c856844708860bec91e8451075a33347ed5275854a57743ea836524ea36aca7295471bf21f3c9048dab0faa0a941b2901b084a109c3a68eaf0fa64e1ca6c8fb10e6a16b42a88f092ace420c7f98f270fa149d63e98ecf0faa50742b38f791f8e15ec7558f4f14b2251c80c9003139a4c64abd902315c240d488289e120164a3c8fb8f61230e3cdc4ad95dd020a30b45b88b4722de1d349218a2f24062ba487e95ad28aa2f0481f92750ace0fcc7ca86912456510293ac7d116663a3ca338b5316d249248f3927524623c649d4945f15fe52e457a8f172686510a666c139023e4ec46558ccc9d573cdcaee8105054a0d943e794c71d560c1402294ef1b92547465587d31aa61ea4abf5327a64e1f3a975c49525d551063e9879128824f6aab4d2f32ad15776aee8e2909e612ec9455059968e4162ac8c29106b60a02ac9c6b11d915776a6495dca0b341649a78b52a8ab2d1c81d903716a63a3c59895d2a69f40ac9a79454a6ab0d849aa513d92e211bc4b755ddabba44f4a7687d31d9e2f045eb89cd2316256c6fa8a592b2655ecac88f6122ee433c5998e8d168e1f4474790372a822bdc69c84f3220a30b45ff93cb13c251ac9479203290e45545a98b6920824114a6e8bf717c6479c5b89248a27b2b844e6918b12b637d452c95932af656447b095dd22ee433c5998e8d168e1f4474790372a821f5457b8d39055e13cc8828c2d17fe4f2c4f0946b251e480c57495d315fe2d4c5b487d317823b3c8208b712492479c89e90472462537478c8bf728fa2f8c4a38bd7261e4374651835b271d51f651793dd27524ceca5c8d0728f9433e4e6918b12b637d452c95932af656447b095dd22ee2bdc2798a2f220a34e4aa08c2d17fe2d1c9e589e128d64a3c901948716e2433ca76933717ae251c3e98bc11d9e40f4a5c897112de11a423793a4aad70404ab550cf96e213ccaee8af7139a462c4ad8df52af6564452c8f61220a4f2c4f0946b251e480ca43959322ee34e41578045145e55046168bff168e1a443e98bc10d4e3b3c86787910e6a380c7aa93db1e2e463481e94b9128e02149d98519275a496c75e86e3086e570c90653b3810a159c157804509e648242e793b30136348ca0d8f37099652aa8c6cbd7231a3244a9d538f855e0c1c1a694112262320c7b2938f22665212aeec74d0b924eb43e9501f89861d5480f53279c3e4c9c6bd55b5811a56d269cc7cf21fe1f4aa42cf2f23713efe57a87cf290e3efaab6c1b32ad94ece04293b2aa835504a4282af09fe1ae425d85651a72392caee515185464542a42d541054634ec3e88e8f09fe1e745998567139a462c8828a2f17fe2d1c52c9457283a52144f08e0112b655ec022946b2b224a3c7b0920324ce3a3481b8b71286a1f4c5e087811d9e427481f8d5129e63f1c79b857b1e3e2f5c8d6831b251a4c3c5708947282a43fc39a90892ba62ba457b8f9916a62bfc78b933b297253ec9c58b0b161a46149f692c32b9218b438295531a7a3d0a8d6d5411a761f441519457008a50d43e9909d0ace13fc6a88fc71e6e3c7c2bd8fc529e61ae43ce94e9235a12746b98ebd19221bf4a8b8fae9e3f01141838f1f1d3950d6a0e879d0d72159c27f8fcf0206041c08094351f8a35446ba8dab297e360c97a942f23053ebe9fe8faf2a6146b67e38f37235a55348f290689ae73cdca7480451c4a359465d951d20e235cc8ea86f4aa831f3c87f87d2a6c34d84a01549f95d62bfca4f513f9e9e44fa68ec2a525c9333666690689f9f041c9074d0b948a151c5214c8d991e32349624d019a02340c9614d099a12342c9614c85990a321c9624fbf9e9e519aaa1c7d509fe550a84ec7d50f3a42729cacae128be3cb4a2a4da9a4a24bd46d450f5a0ee381a941d28324614ca63e88b331d1e4ca2a3ed15d280d434e9248c2d21a53886832924ea68704fc7d6553d86020af4856537d8e9a4df295ac4f307fa) (ReplayFast.packedGroup 6 0x483a730c95b14362b845748aff272a4d3c8c48e61275225c44b78d8908d24b0a7e0cffb275239847e09188a6d3256c9b44f6b9d5e3daa730cae115d22bfc7304e0388064e4a7dace6f1b3619647da52ad850a0a0aa00c2a71eea09da730ce6128bd4da66829368a62f414498b4ff7979641448ac93169cc34ea47308ff6a6d3286c4a3938b26d234246c4927128013f066c48d091e2d553ea038d071e2d4da650d938b191a3214962938d26d13536a339155191a32149c692eca6d345749b44f019d1e3c043e8559f94363f549af8f012b3d454e86895ad1eb6454a682ca1b128e402c9f88d049e03342c93891be9a773df43e64ed99db235eaa1dcbd728753df67be87d50f9e1f2c3e98d3b06ca172480f4d3b8f9e34ec3e98f011efa1a4487490ff21f21f2c3aa84c321fe15dc3ea90d90be638bca3b4d1ba03e175c71e4f018f96130c7808f7d0faa0d947808f7d21f21f3c3e98f7d0faa3c0468d82c5058e4fdaa59d34f21a5346e3e58577213e0ee43ac8d1b093651dca5985a70b5a1bac9148d4d2a9d52ce3e58577213e0ee43ac94b328ed3c063e987cb09861f3c3538f00a96739e42d687a9245252caa27c7cb2746513c7574f3fa89e3cfa706ccef1c19527ea4f8b3a9efb56343e54e458f961d6424d8e44aaef39fc7fb4d05a9163414abb50f38b9243ca88cc59f0e86446269dc7d31a7643fc3e74d3b8fa234ec3e687d30f9e1f2c2bb87d5067a43e41b282a522f21d6424d8f7d267a055c85093e926ee0b14a3b8dc9240208a47e04f7d8faa0d947178f7c9d6f3adc8754d3bab1a1f2a98bcbf7262d469635491a4a323438c9248da31c0e3ff45a7923323214cc628492570c7e4cc28c8cbcd22b23b3c9e05331ab0a4262a94cecf17ed4f066f893c09fcb1cdc259872aa27f2bd489f87ce9a8b3b3c8f353279e2e4cfa90fc4b10aee483aaded3a92b7a487c99550c9a54a4bb4804945d9cfe4e32abbca1b265655dc7fb509d9d1e42727a9ca2f146e4bb47a992a4a2db40648b65317a3ce4c5a823d039275240fc8228b3b2026516c8235113aada35e2a4fd49f1a29411e6fe9249208d4c3e6fb8dfc9ecf4ccc5fb9011207248cc81f8bcb1be22f7c7b34f5d990a46548694f299e523d72ab0cf3120a65582974cbff202147ee82291faa1d73cc48754eb7a2823adc9744d9f9782440a875d3e721d550ee9998ecf287547f6a438ae928aa2bfc81f93a9208a41648fe502b9e9e40aaac5ce0f2466562a9dbd2491aba368c82493b6a3f7383c9198dfd1aba47eaa1dd0452875562e6ae958aa14b15ec85252599e6e3e1a6e5c307232d42ce7478d21a072516c8208d20a783404c9e0509da072516c84e4fcda20a4c0276dd2311bf943ae9188e04a77340ec5a7903f1cb64ee27e9cb4f1a024f82791d1051e454ee682292492771434e81b90e3207e434aa1dce0f2b172fdcac58e04a08f4ccc82351fd9c1e49248fe8e04a3f747ec918558ba02248c28fed1fd2461570e57a87cf1e9e40c2690d0452492404c99993c19bfa411e5fb9046a13b40fc92490452666404c5fb8e05208f40446fb4e8b96ca3a2a7facff517e937c66f89046a2b337c45f251e7a3ce411a72dcb5516d540ee5a9903aa0472d4c5b55003a006408a80ed01d204540868109022a02730ac80950179856405a6fbcc2b1bed383e6169012a7cf30b480b5231985a37da9c9cd9b1ef53d767ae8daf231627a48059393144647dc7b0931528ce2d4c5b4924923ce2f8c51b92ed15d22bfc9d48b3b169e2d949188bcb17be2fe479893e7203a408c81491871d1a40dc81f90491d22383c72d8c569cfb1ac473e517b8d4e45ea95eceaf25795466a8c87cca7c756543ea525da4ba1f32711ce230f9d46ae1b091aaa50f15ec9435199a3321f426f1cde30fa144ae89587cc9b43074c6d04e2f858a38baab6d56d0f9d4bae24192eaa81f503c3e6558dab1a1f327e4c2f31f914e660ab9398a0f3074483c4cf999f24f8a67bc5d719ed345e68b8fbea4cb49943e94da98f4e36a2932d26520ae4e9c7db9159213a0214a5290ff0f9d456639a930b22b231f2932d26524124f04a8b87d0a4cb02149e087d1288e415c84e954306c2499435387352b6e34843928107275a3af487f955527821f4414787a7054e0114a0e8ca12b863cdcac580bd287604e409e80931fa5348621b84391d5a460a932c08527821f441479264a783427487f87ce9e473c8c9e04f718e9e130c39554898d4e1cc43a2872ca56b3a3481c525da4ba51aa991d3d50996497e2668e489a2b2b8468a509da0ae42741b29542a13b427492f859f020a0c140f190570f220214153804526461e9c67392b529123dc469085c923961cd47c290eb09023b6c7e685e50746385485983eb1b95497e82b909d24be1f543cf9258a4bf427482b925f0b921f3a92fd25f0cee0fc48b286911b3d497e82b909d24be4c3c88987350f9e1d343e7945d21921254993530f8f9e16c404286a72a7a172439a874d1f960a948648e13261e351433b83f11fca367a6a2d07f1a8a387a84ec7d1213a4c8e1479322a13b415c3e8828f213a497c3e785b12a521d3471f5113a0ae13cca579112a4a31e9c92893309d2b3a54a8e8f86ab173ea4712849d1e6e452a7f1c57b1fc5505e0e99416abbb10cc2188eaca8d32b843e78af51e9e51a282bd0572bba)) (q (ReplayFast.packedGroup 6 0x2ffc022910512b64eac7478ef32a8e0d2c5e08a2f257628dc8648ae922a64ed49048c91192643bc75e8cb32372546c94d90cd015225bc804950f226e4d3c81c903f28764924a2d8b3b167a2ccc91c9368a76b2bdc57f8a2f178239941a58e8f27560cf45b88ae114b2406450d90431f9a53ac7b09315008a256c1538f911e7a4ddc17e828d276a4ec4804950f03224d74ade9515272a330c81c93c5207e08bca1d8b3321bd4de686c956126ea1f4a9e9d0b527a609da9bac30503c64abc71790b51fb21f4411f859f298e33a46f450d9854e55843e987351d9e2f5c3e68ae1128e406450d903320861f2c4ef916d0e9e130c2bb849b144653ac5b88c9121b243b46ed902926ea4abc13b937917822964046808f1ec2461c9298bff21fe4bfc57b85cf0ba24c549148dd91d460f0c4e68eeb20163d4c8a991fd1eba34247328ddd2a65494e3a78e2f24a642d4ab994771dea1f4483f86e90b3e51629bac7cb0aee130c876874f19221a9c997937327464dd46a78dc91f220b8485a87d10b3e1a4470d83ef28523bec77a8dc09f832b845748aff1436251c7e055618f9a1f4c8e087d11d1e5584ac087cb14b243fc57b8b3315c2251c80c8a1b208627847e694eb1ec24c548828a230a12354475c89cd201640146a690332052461c74695c115d22bfc85193ed168e438c5b8924917fe28bc9f8913716762d3c5e08ffea7db56043e593f3099a132c6a890670a12485452c91c10fa23a3c151910521fe2bdc5ff833d166636547678bd715c2286c7c58405235239245b8877723764fb4ab893a91afe4e4c59d816d28b62f0407492491ece43bc9448e0905024fa405a938b051a06e49aa92951f260bf49818deca1471f4c3e68d510a125584ac087cb16e2256c87f8af715c2286c4a3901913c23f34511910514b23ae44e6900b2b822ba457f91c1166640cc82194eb20523d848c38e8d0fa23a3c98a90051a9a2ffc7678bd7145e51f49b48b3b1c12516ca488bc11ecd412e4ad8af715c22ba457f87d11d1e2ccc4a38a2f28fa4da49738e07209555863e987cd2b1a1f2c18285092ac2428c6a890670af253bc8e087d1067a1e743538735008a4fcc390871b216e40049ce8df907f602d471c8e8b893a478a800c7cb199e531c6e492c92ace53c624e8d8729e155863e687d323821f4474794ef166614243ce8d510d4e1cd47678bd715c2251c80c8a1b2066410c4ad958d0f9627848828fcd145e2f0452c8eb9144653ac51b90351ec2273486491871a0a2ba4ae98e8d28be40e459d945b20824114ab085c91f62552c6f2910b0996133478b911528323824a48933317ee40045a38e071d162f2c8868f311d2238148298b711ff955863e98ecf17ae1f34ac687cb1782470459989472032286c8198ae114b240d482189e11f9a53ac7b091871d1a1f447479105144628bc51b90c92ba640e44ad85091aa23ae44e68d0515d2517c59d945b2082411457b94c726d23824a48933317ee558419e823f1c5e0ccaab0cb712ac140063a685b120be392497b8dbaa6bb4eac7328f3d069628bc9ae4de7820a47bc6f3819128854c262cf87870e0a4c22a2cc3ef269a3bea880c54722013ffe7678bd726662fdc81c9233207e37c47ff4de58e1237929aeca1b0fbe4d74a2c90009f533ea43e555258f9614242bc9525298a12740c39306a86f50dc9a44dfb83c61f3c90485090af237eca41849d1c72457c22b8e229bc71f447828de2a92b1f443548f0529294c1e182804523c6064ca584eab858e0b149f48dfba0ca017c6fd52bb811a3c429e4c57709361d646b1556195ee1f3c5a387d31d9e2f5c57093692a9e4a0c7038bcb1ffa4434ab050c992b6286c4a390c9254a4f249764f5da3fa340459887d1168e47f4ae98f5ca3bb1f44348859f0e6a42f42f78e1b1ad2477477d4cd58d221ac43598d772616335291cd23913993ea609d803d1f5132fe90485c9255e1f3a85bc7d31b0a42dc85d90b91b3639bc65f4fff9ffe56ce5e5910cab17492481c8da3208a562a886cbd71d9e4432728ce511c924bda99fc7cd084241527c4c5130c823e227efd2a31b6637128b9d4d1054a0c047ba934b01e645cc84080ad1fbd53461808363069e5342791c51109963f128efc25323bd4a1e3a686a3250d4f269e49008a55b0a7c95652758ae249d2a2ec95b128e406450d904329d655e4a2e8f232793342c9e454b395d2454c89b94b29e1f4a8c7878c7ca2bb39bc6a5554f95ee2b849938ae915fe256c50d89472902553c8ae933ea423424ca088d74aa9f286c4a39319144628dc57087cf226e4ea499f8d092a9d4fce2bc93f29b9f1f3c183804303ca373a837c7cf1906078c9b64ebb8f9a3aec83385090af241bc9084d9d85fa3672740c7cf007a32547404f0fa452512aab4c5090af23cd49b0c4cd279d35f65a38ae115ee1f3c8698b5b16ba3f547808687280e4bb48fe513795ee4f0c8839480a6b72d3c64293e09ef31a4434c8caca8bb406450d904329d655e4a2e8f22a0ab15ac25d9222a64f286c4ad8df5144628dc4a3932725da4f0c6c5938d1cfe4cfaa7bd30b1b89383650d90051c193bce1218ef2a64f37d45118947146e4bb49e18d0b264d551e11f8ef2a1ab2d3c7b35417854e505a79fc7cd1e7e1f2a72bc5090f9615dc72b5033a086400a79cc18f0ad6045a6c4c5090aee) (ReplayFast.packedGroup 6 0x477490854638fa61f3481692cf1fde518c3e687d3205a4b3c7f787d11f6e3354a3887cd0f96173c2e892292795518ea0894631fda0b0c95b51dda1261f447db8cd528e248249b654718fa2167c39a94711dea42fc8ee93da9fdf47043e852cf8fa64b3c7f790ff0f9d463e26685091b2a1abc39a905f2a8a39248c18db30eee4854201918f1d32390c3f08f7b1bd21a6c21d8fb50cf63ef27f7d2cf0f9a40b4a3987d30d5e1cd4ac687cb21263fbc2e49365299a17e46a58e6f0b2e447c6d98d7f21de4db27f7c7d30f9a40b496794732b1a1f2c8498f330d5e0cf439a8c831eea3fbc9ab95b7242213346418f751fde4fbc02294730a121abc39a879f1c9255848778d7f00be3c446d993c500de165c7e8920d2172168c880556199064db2908cdcf24214b3e81682bd259d40b68168b312ac21f3c7a78af515c2251c80c8a1b2066410c3e987d12232273498c94eb205240c474695b1168e172434887352216288c5178a3729aa51a481d93150f9a1d3485e949517823df48828ecf17ae29649768ae91a2a416482090451d561a9c39a94ca9d57278480593f1265641dca46933317ee43ac8868bcb16e24a0a816c7d32ac21f3c81690b51d5643fa7a3c2a5263540b63e995610f9e1f3487f908529761e745b895b11d1e2d1c8e08b33143646c47448e011446251c80c904329d63df488289cd13c2402c706946921c62b848199029200a40b474690390e9a490c5178ecf17ae0a9452c95c11a2a2cec5a794911b46411471792e71e8e35741a5834517ee522c4ad8dfb22920a049b5929b016a02cc8b8548b9436251c80593f116661f4c7678bd7291641dc7038ffd179a44347988e911c0a2f0482955b1aac21f3c3a687d30e6a1f34ad887cd2ac21f3c3e985b10f4e557c87f86a7201a12749cc8cd927463df473290b51f920bac17082c50f9e43fc08291b91eea04f409c92ad276156c688a87d0a7131f3c2d8874d0b9243fc35387351aa242149c491092976132c266864125ee46a483f8e1f0d9a56c288ac59f2aaf529caab4cd98f9e172487f87351aa2421428494bb1afe190497b906519b2445293fd27f0ba23c3a93fc73524fd494e2e785d10e424052ab0d5610fa63b3c5eb87cd15c2251c80c8a1b2066410c929910514b240d4a3f87d1166240bc4e69319144653ac7b091871d1a4dd46be81e319222ffc87f874f15ee278480595c116e22f047ae4d7da6ea51fc59889472032286c8198ae114b240d482187d30f9a1f4481789cd263253ac7b091871d1a288cab08ecf17ae35f4ab093ab0fa651fc3e8859f24a601143e6937908420a9c3538735020a0c149848fd91eca38bc13b93771e7651ec05a82f3265a4234a4794432526363c66d8da7250e472a6becbff21fe2dc45e08d7d145e28da6becae115ee4c546a68d7ca6eb51fc59889472032286c8198ae124a6296481a90430fa61f343e8902f139a4c64a758f61230e3a3451191052ac21a9c7ab937517fe43fc9978af713c2402cae08ae92ba62bfc81c8b71178240fca1d924928b62ceca408a2f27e151fe4a39019143640cc570925314b240d488293792ac21f4c35387351d9e2f5c3e69043216a2dc4a2e8bff21fe2bdca3f92530fa61a9c3e6956128ba4cbc9bc8f3d19223af485a8e65067a01149d5834b1de64aec64990ef196646e4a8d929b016a4332a3fcb4728fe3a3c4f08a2f17823f3451194eb1ec2461c98a94b32016273473b93ef197e4abc665872ca96728dc50d95c127e252ca93fd27b074e3c3a665c08d016a332c659927e9e7b1f4c3e6956128ba43fc92986a726f2101473280450af20a9c39a8f3d04ee4ddc05580b5051a1ea419e93ab0696551c9498f911d7a0bf439687df0b9e17440c48f9f245205f42974e7788420eac2b58e771d5a55f422792b12451517615381e327a5403e1d6900ea4a71f349bc8579054e55843e986a70e6a1f2c3a784c30936324487692af04ee023404792531ee151fea3f8e64a6f355843e98bd70f9a2b849bc945d0fa240bc4e6928116e2517459889472032286c8198ae121b2296481a90430fa61f343e8902f139a4c64a758f61230e3a349bc8b47008a44144ad95611d9e2f5c0f183051c5e3d945e08a2f1e764c9c17882f315d2574ca2a903f208a3f644f08de71a0a438ca2f95b2a5032ffc87f8af716e22cc44a39019143640cc52c903520864c64a758f61230e3a343e98ecf17823d745179326ab67492459d9333169e2fdc91995b321d53f667178fd90f5237e4047808d0d220a9c353857709364a049299513217951769bc9561168e251c80c8a1b20662b8486c8a59206a44143e98ecf17ae1f3473290b51d1e28bca2e8f61230e2dc47178bc117fe43fc57b931528fe27847e68a23146e43248a990d32a1e574aa3fc7a9067a0a9c35387350e9e130c2bb849b19221cb49a393770b9e1744914947f1baa358c298822d1b0a47229bcc9472032286c8198ae121b2296481a910512b655843e986a71d9e2f5c3e6904326f22ffc87f932f15ee27847e68a2329d63d848c38b71276a1f445988f571d1a40bc4e6900b2b82574c7e08b3b28b6562c51793691c11543e7308b33139a40be847902ea76b558485a8e65067a1f4c3e690d926f22dc457090ff15ee29644a390191436410c353932f13c23f34a758f61262a40cc81a91871446))) (q (q (ReplayFast.packedGroup 6 0x15444b890c329724b0c9c58bd725753286a0e9457008a0a9c2b38bff1942488c79b934120e63b3c5e091e71c1e37f4918901117ee4ccca608bd6a88b13cc9e552bb9c1254a2a70d0932a76538495d51c5a8ae1cd42799055097647142128eed2b2e45f625d8ec91d2954a69198d5d2092383c6fe92312a524042816d02d0fa645f43e7836521fd45f63e6917d12b6251c80c8a1b20662b848168a59206a0d945ff944529221f4434887d30b3e2cc439a90430d4e53349fc8af70f9627848828fcd144653ac7b09187262a3a34a088bd71d9e40bc8e089cd201640149528d4d1f822cec5b893b89ee31a9c7b85411a82254ec84990eea2fb40b41b287d3084245f43e9902d06ca3c3ca4887d10b3e1cd434894450d4e29644a390191436410c7b889e11f9a53ac7b08b3120662b8481a91871d1a288c882842120aa273480594cd15ee4c548028d4d23823b3c5eb8bff145e4fc489b8b3b16e24ee28bec7cb098645f49fc86b1245d4ee65a38bc127713c3ea229491205a424c3e987350fa2167c34883650d4e53341a682a30386538412254458f9a52443e887d30e6a40b43538365288a52443e8902d0fa61cd41b286a71b9e3c3aa22d4450e6a167c34894cd1b9e01147ef54459ee21f2a7efd2a305461cd47db8c7d24523f7c9038db31b02482475e920f1f223cdc0dc82412889533669294cca76f40145a392a5226e2ba482c92e7276d52463e9902d06ca524481687cd06ca1f4c3538735226240b41b287d321fe1f4c816836525ba1a9c89993f9008a0a9439a87cd1b9e29641ad8e8f27a20a94849834d0386538412253d1a7a22bdc4a390191436410c4f08fcd29d63d848828a23145e28dc8648ae1206640d48c38ae921fa56b4a2a8b4709762734aa7936920b252346d187d31d9e2f5c8228a2f09762734aa7910513c22bdc5709369167a2d3c5ff904b2382383c6fe923120222fdc6ae8b712465412e5eb8a2f220a278450d894720323f345118a3721922dc482553d18e4a3b24acb920924523e449e8920f03723cdca5190731e5e32ec7128d79027a04e465595cb276144c67b887caa92343fc3e75133a05a1f4c1b29133205a1f341b287d30d4e1cd4a48902d0f9a1f4c39a86a706ca373c8988ec9202952467b887caa26743fc3e7513195c2286c4a39019205a1f4c96e86a70e6a0d943e691311ee227847e68a2314b2441425d89cd20164a9457490ff15ee410ca758f61262a401451793f1226e41649a79033206a461c8a98ecf17ae2ffc7478b47226647045998b3b169e2dc4a488bc11ecd44ce898902d0f9a1f4c39a836525ba1a9c5708a1b128e40647b889e11f9a288c52c91050976273480592a515d243fc57b904329d63d8498a9005145e4fc489b9059206640d48c3915328aa3b3c5eb836517fe2dc49248da3208a383c6fe923120222fdc5e09332a26340b41b287d30d4e4fe496e834d22620a8c651902d06c20d6c899830706ca1f4c3538eb5038644c439a8f072682504c7a44eb5a5ba0d3415181c3048a424ca704dcf899a174439252dd8fa640b41b292dd21fe1f3a96ec7d30d4e4b72a9bce092a6d4b7657087d3205a0d943e692dd21fe2bdc52c89472032286c82187351ee21f2c4f08fcd29d63d8498a9033206a461c51191051d9e2f5c5ff8a2f146e373c75a91c1139a2ccc8058e8d1a9a4fc45b89137167656d4924933b0f9a14246a892151b2a0cf439a8579080a419c9f98f8b1c5655f4a62944b099a3924aa291bb0eee3d7c85792f7272610fc21e93c51b9a35ec6c28dc3268a17941298fb4a6774da47048e8f17823d9a6e7ca1b205a1f4c39a83650f9a4b747b887cb128e40644f08fcd144628bc51b87a715c243fc57b8a59208653ac7b09315206640d48c3910517ae2ffc6e78a1b205a1f4c39a83650f9a4b747b887cb128e40644f08fcd144628bc51b8ae121fe2bdc52c904329d63d8498a9033206a461c8828ecf17ae2ffc210927f20aa2dc459989cd1d1a35348058ed727e244dc59d95b52492368c8228e0f1bfa48c48088bf717824cca6e7c95b21920a9c0228ae922a62bfc6e785cf0ba22dc4914933b15ee1f4c76789470976132c4e68c7d1cc22ccc76b91faa677565ca898e952abe273499d93691cc22cf476b95b52492368c5e08d449b9f251c80c8a1b20662b8481a90430fa61cd47b887cb13c23f34a758f61230e43fc57b9315144628bc51b90c922a63b3c5eb8bff26c61c94adb89cd099a31f47308b331dae2dc48fdca2f2a9e2cecada8af715c24da470492491b463a3c8fd52dda05a0d943e993f90f96424c3e9902d06ca1f3496e8dcf241254ea6e7d02d06ca1f4c39a872d2126320c6e753f98f9a130c77b93cb1d924fe296ec7350b92533478385f92682352c7378597223e36cc6bf90ef1aea498496e8699201d3a563e6856b09763a54a6952cf85a246e26a2d3331a8a383c6fe92312a52404295dd2bb21dd56d6747945a9b9f373cada8d749daf3a3c81c4dcf8e9a373a6f1c7d10d22167c6f1877f1cb210d421e8fc50fa2132c6d98e151dad40b63e9902d0f9a4b3c7f787cf0d4e1f442cf86911bd2186430d87351cba394c87c90fe9ca71f446ca8de30a121dfc21a8ef9242a394a7f7c7d30f9a40b49678fef0fa21a442cf873528c6349487c86a72999518e3e987cd205a4b3c7f794631906) (ReplayFast.packedGroup 6 0x39c49ac92e69ce3475c5eb8d9eab47475c3ea87cd0a12568c2bb92a0ab47475c3e694a124963b3c5eb8e8f26622d1c5708947212a273498c8a1b144629644f0900b0f964414ae08ae9203255eca758f6121fa2cccad190e3200640a48c39153206e2dc49248da3208a475c738924b0f9a4f1c8eb94bf0e6a1f543e58305212a04140f182a50f3a1aa4210925327e6419c38d94ef05ba3b94a078ccf20023a046bc8f79216d53be3e691d70faa4fcc38d842120ce494c2bc924b278e1cd43e580450f3a1aa428494ef21ca42dc05a8e8b1ac539c64ad8a2f1a0a3fec9738d5d17ee405c6fe8df71e6244345e08bcaa81f4fcc2668509281e15e421087770e6a1e7435491811bca39c4aa58e431dd2352c2cb86cd1ebe337c7b983ff0c0a1162925d1d70faa1f34998924b0f9e381c82b8e890f95381e8eb87d50f9a142470385772541381e92587cd1efa0c04082933123ae33947c1924b212a27344f0933114b22d1c7478bc123a6251c80c93192af6286ca758a230f9a3df4882900b1c1a2ccca3490e30f9e3d3c57a8ae1200640a4818931521a240dc5b892491b46475c3ea91812b8234549738bcb1a16381a7c1c7d50efe14243578f8326a233e431e929f1a39342e3e7874d0b92251c8058a1b145e4fc4682932b12b6291468590f70af239c48458d6d08ae3eec3798e389c0f41dc703524ba3ae1f543e68509249615dc950524ba12a4cc40e182ff03c61f2cad78ce919b61a448744cdb854a0bfc3e5810529a2078c0228ea51f92070c67495af19ca1cd42e48cdb1a9639bc925908101e64db493082dd0d3232542f48e27075a526469650818f9604140e182ff210252c41a38fdca3031dec3a091809b3f49246d18ecf1be235745fb90171bfa37dc7988d9f17e5532e39a94caa2eb3b3c5eb9045168e4a0c6ae8bf7202e37f46fb8f31221a2f3499492cd8faa3ec426584cd0d521dfc9669175238d4f065e591591d9e4f02998c7cd23ae550c50d909523ae1f3499887cb220a27344a389e12016495c3338b5d0faa18dc5999019263255ec8018ae114b240d494791f71ec2461c74695c119e228bc9f88ecf17ae574c802952116e234848eb87cd212a4cc492b866d0cce2d743ea86371666251c80c89cd263255ec8018ae114b240d43e5910513c2402c94791f71ec2461c74695c115d243f467885090d52561431f8a2f1efe1ddc3bd8ecf17ae54845b88f4f2896256c6828f2d1782411a690d13716762f046904cf1a3ae1f3499887cb297656ba981ca1b0f9644144e6894713c2402c51793f10f3e4cac6828a432606256c6789524a6634cc43ea544b8f3e142421085790d3e39c4a2591cf242a3cd472191451a8218548928deaa4bf1f543cf952119ad54be3ea879b0d521dfc31b952ea9771f543cd86a920be3e24a5d4f238faa335c791925ea12b1f348eb87d5212a1f3c2848e4b9c963fe475c50958f9a475c8d887d4a85b01141828425084e50b4a648d77212a3a5a937c5091d7145763e58305008a3a563ea85090d5e459c74a4e97a41e4b4474b4e958d5e3a52a73cdab29cd39467288d7699b7336c3e88251044245749375577a492368c6ae93c0a95b256ca5695769c0f45647038ffd262d3a7e31f91baa08f519c8234f6d9eda13cc74f4fad8f9613cc3d38fad214e04fc79b9442a1771f3c3a692510b62384a92dc7d30e6a1e44348859f24b642ec82d93db1a960e9c6b49284a3af475c6bd902d0f9a159cad051d7a05a35ec8eb94450f9e1f343e58f5920ae16c471f90851aa2482c3a692b11b75475e6bd902d0f9a38fca2287cb20ae475c3e893bd0f960c043e791ab0fa61f2c82b85670f02417c9ea864129b636cc6d59183264a3fc424e8fc9296138fea2287cf0b921f2c6bd87cd205a415c3e993238f024c8c9ab51d7a8ea3edc8eb53bd866a0d0c9de50d5ab6a49245a38e8f21a935eea2287cf1af60d9487f87d2a42717249098c7c99ab159c21384cd2562576c6d652f58d6656da6bdc7cd288a1f3c3e98d7b0f964bd481687d3262233543e694450f9e16c43a68e3f0fa651cc9884e3f9eb238fc15990b505d64f4a66ad4450f9e43fc3e952f5a05a1f3482b94450f9e1f2c3e98d7b89863ec29cbc5c9272d4a162cf8791090212149428d7aa88b511481692f519aa431c3e68567254636cc91152f5a05a515c3e587cd008a0a9ca228cd51f6e40b427994751b561e9c951942b1b664af424c920f25ea14647714cd5a05a515c81687cb20ae1f3268fc59f0f221a441f987351a3e335476a90bf0902386c985866524b60e9c70a4d1f8752347c893520395ee2b844a3920315d2574c57f8ed728fa40fc59d943b2b6a4922a22d445205a5174a2b83650f961f347fc90570ace488c8d487d2a8bb51143e8836528b94b7e2e492dea88b1f34816944520ae1f2c2618567265e1af435d9183286551168169445248a40b4a2291a90fa5491627f85671aa23f128d4c4cd099613fc3c091a8a7771cd42b38fc51f0e109c21293bb1dda4c2c7b49597248a1374a8e54458fa643fc81694450f962dc457b902d09e628bc5ff8b330fa22b844a39019220a50744ad82a7008a515c4f08fcd2af6535c8e289cd24ba4a3c52c90251ec2480c8c3931515d2454cae98aff1dae1a9c747947d167656d49248da3194236aca7093a70f4e36a48c18ec92bba)) (q (ReplayFast.packedGroup 6 0x342ca348d1520ee438c973932924922f346d191591be22fdc80b8e051bee3cc45f98bc120a1534688e90f90f9a1f4c74487cb020a47043e88fc929a13e8e8828fa2a6532d1c9944f478b921cd47a3910aa23b44749e68f76a23b3ddc51789472032286c8198ae114b240d45b887cd20861f4c99e87cb13c23f3451194eb146e560c8c3911d17fe33b45eb90ff0f9e2bdc98a954f0f961f343e9911d21fe1f3c3538735008a373c66f927f1fbd337e3e687d3223a33b487f87cf128e406450d903315c2296481a87cb13c23f347bb8cdf208653acac1918715ee4c5499e955f2b2632dc8a98ae9145e288c51b9105139a402c9f89137269e3b5c1928ecf17ae2ffc5b88b33167656d49248da3208a383c6fe923120222fdc5e09332aa9f1f445988f5724fe40bc7468d4d139a40e4882954f26d22cec704945b2492368c8d79528ab27423cac9555f8f9a1f4c88e90ff0f9e1f2c02286a70e6a373caaf8b3324fe3f7aaafcf770fa61f3466f87cb223a33b40ab815921fe1f3c87793472802557c4a39019143640cc5708a59206a27847e6904329d6560c8c38af7262a415465b915315d228bc5118a37139a402c88293f1226e4d3c76b8bff16e22cecada92491b462f04a1d555fa1fe1f3c92393531d7a06e494a4ced8f963ddc66f8ced0f9e055c0ac90ef2a7533b63e9911d21fd564e25d959329a5447e2e490ef060e447a88ec7cd0fa644743e78ced2abe1f442cf87350e9a555aaafccdf223a1f3c67685b11eee1e9c3e98ecf17ae2b843e58947203227847e68a1b208653acac18af5262a40cc52c9035230e3d3c8688365214228bc5118a3716e21f3439a85c926fa1a9c3a6955f271250e49bb869922164bb468a902b1dae4414a6489cd20164fc49959077167a56d49248da3208a54dc88a8b32aa6f3b3c5eb836516e254dc6ae8bf721d644345e08bcaa9931a641d5856b2992460c69b4ced8f963ddc66f911d0f9e0d9485087cd0fa633b47bb8cdf104644743e790a10f9a1f4c3e5810506ca4ddc34c82bd225a0c0435392db0e9a172439a905f1fc635449c38fb119f633d48c78e510c361c0c6c88d4321894b6e96d92cf1cf133b63e886910b3e33b439a8e8728da529c6f190f89a87350c890511d8f963ddc66f87d30f9a055c850911d1e2a0d94a6381b928013c563d385b11e2a16c43d387cb060a0d94153940126360b14a1e81050e6a1a9c69694f120193c563e886911f6e167c78a8735294e34946bb9087270134b6aaf90c4a23b337c1b28f7721421f2c0ab87d3223a320c9b6511d860a0d94850815902ae33b488e87d10d223a1c87483ad19d206ec696511d8b920c141b2911f854e500498d911f037633a488e4cdf8fa61f3466f94bb0f9d337e3ea958d0faa251c80c8a1b20662b8452c903516e21f3482187d31eee4cf43e589e11f9a288ca758f61230e337c57b931524ae2f5c76786a92a5e497c3e88b331d1a0a9c0228e9f03c6333c8e58fc9213a0d8c5178f1b146e45749768d4d26064f7459d8bc1216542763e59105008a251c80c8a1b20662b8452c9035208627847e694eb1ec2461c3e687d324ae54bc5998e8d0fa21f54354925f1d9e2f5c66f8af7262a288c5b88305145e28dc5e08d4d213a2cec89b93f120163a544e64e9f8faa1aa43cf87351d3e49ccac28dcf2ae236cc95e95b70932565c36795130df1495e3e587d50f9a1f4c92b95850c7e011476887cb19be56ba768c6af0e6a36cc7684cdf8fa652ec3e65129a252337a7bbcf770f9a4b6499891d70faa415cac087caa5b33ddc8eb93310f9a1f5427f92d91dde1f3a96cd1d726621f343ea958123ae1f349988f7722ff1f2c3ea84ff0ace0a9c022917f0faa1f2c96c879f09fe159c7bf8f8922ce36cc92c956f254e3da40378ebd2a361274296914b0a2e576c958851d256656528bfd17f0d8e1b149058d771b664ac4aed855ea5b31f5496c8e69099613346874f77a662475c3ea87cd2b024cc43e98f7721fe1f3a7bbc7d323ae1f5435787cd1eee1f2c02287d326621f349f18b4723ae1f542848ae1128e406450d9033208627847e694eb2052288c5b88bff1d1e441452c8e6d1ec227348c3900b2b822ba487e95ad206e45549f18e8f168e2b844a39019143640cc82187cb13c23f34a75902914b23d848c38a230fa64cc43e68045220a475c3ea85091cda273480595c115d243f4ad69037200a2dc439a86af17fe3ccc7688a2f26824fc46e58f831666574c87192491b4643fc5b8913725ce4f028aacbd7272e3b3ca508af71666455457f90e32aee4b9ca408a2f27e13dde7bb87d0a7832f049e053e3a3ae1f543e685090f964cc43e986af0e6a373c8b3958527c63dfc9038db32b6e3af48268ce3054e0114a8395132a3612747d086cf2a763a4a736c7cb0e6a1abc736917ca34b46943ea54d18f96011415181e3060a070ca688ea519ca35947d4822303220b4486b4ce599ca4bcc3e5830525ca35e41688347043652c2792c6af1e494cc699887d29e47488c3ea879f22de3c8a998d3310fa2475c9ac87cca663475c3ea87cd26621e04a5f5331a3ae1f543e68509266215dc9505331a6622d1c74795a30f9e3d3c57a8ae1128e406484a89cd263255ec8018a1b29d640a481887cd1efa29647b0931521a240dc882924b23ae288c5b889e120164a945748d1520b2) (ReplayFast.packedGroup 6 0x4474ad787cb0f9a159c9778425084e418c92a8e671c9a532aad7d11d0f9a550c82b51a39b923e4a88ed11d279a3dda88ed11d23461f3c57b87d32b5e3b3c5eb87cd16e2251c80c8a1b2066410c7bb8ae10f9627847e68a2329d640a478687d52b0628bc52c9187262a28dc725902f0f963ddc78687d523461f3c0ac815721de4352817cbff205e44144e68cb720162ba48a993f128aa44dc82c92491b4641148088bf717824cca808ce0f20223b6a725ca1b0f96251c80c89e11f9a288c7bb8f0d145e2b848d18af7208653acac19315206640a48c38a590fa656bc7678bd70f9a2dc488e8b47267a1f445998e8f1d1a40dc7258bff2b2644144e6900b27e24eda725d1a30f9e3ddc78687d502b2055c87787cb21ab0d943e794c703724fa2786c7cd0fa647043e68f0d17fe2b844a39019143640cc82187cb13c23f34a759029144644748d187cf15ee1f4cad78ecf17ae2dc47bb933d0fa22ccc5178a37220a560c52c9593230e4c544e68e8d1a9a402c9f8913716762f0486a4f0d8fa61f348e0911d0fa2468c3e78f771e1a1f4cad78ecf17ae44743e88e8f168e2b848d18af7128e406450d90430f9627847e694eb0f9e29647b093151666288c7bb933d1c9644144e6900b200a353487190332052461c746903716e249246d19045145e4fc489b92e71aba2fdc80b8dfd1bee3cc48868bc11795468e7bb933d27961f4cad790ff23461f541b28f77223a428474491190f963b3c5eb89472032286c82189cd263253acac18cb715c22ba487e90e91a2a41648199029230e56b4a2a8b712492368c8228a2f220a278480593f114b23d1c9959077250635745fb90eb221a2f045e550e98f961f4c87f91a30faa0d947bb90a102ae3a24348830527d243a40dc8ce8a3471f4c74491c10f993a263e995af21fe44747bb933d0fa20a9474487d502ae056485083652b9e4fa49bb808f058a468c4f087592556126ca3b8dc92402493a8d1d11d0fa2251c80c8f770f9a1f4c87f8e890faa42841528365234638ec7be8fcd0fa656bc7678bd7223a1f447478b47128e3ddc50d87cd21fe2ccc74487d521420a941b291a31c76406482194eb2b0651a48718f4f20662b8452c903515ea40c4746903716e249246d19045145e288c51b8f4725da34549738d5d17ee43ac8868bc11795480611492009c771f541b290a12b9e023c71d87a902ae4fa49bb82a5267a06e464f8e6f0452092c0378de909364e126f4c7cb060a33a46f44e898f9a1f4c74487cd0fa656bc87f8e0d1eee055c88e87d12142573c0478159063e3dd4152836526ee498c9278dc929d20c9c97091a1234628bc8c090850d5227843ce8de51efa2bd452c8e8f16663d3c5eb8b71168e286c57089470e6a1d348d892431e8e431437a8f25020a273465b8f1720d20f8c24e84991a2a46e497382d917823f6c5e583ad1e523c0c4ad4e0d93c256bc3e9911d0fa23a3c5a38b331e9e460457a8ae1128e406450d903320861f347be8fcd29d640a48188e8d206e288c5eb8b7123622734882900b1c1a2964ae094691a2a438c9738d9ea30356bc3e986a90f9a460488e82a50fa23ddc99e879d1ff6524c8de8759243a126c2bb8dc90b5a17f42fa86031d36365c1258ed31cea096470c90e72792460c6938d6f286d3c360f182a502ae0d9418f83271e193fee88e87d11d1e2d1c59989472032286c8198ae10f9a1f4cad790ff14b240d482187cb13c23f34a758f61230e3a3481b8a231eee28bc354879d1bca078c1528b71267a1cd49e385c90e9a392c9219105139a402cae095d321c649246d18ffb0fa2290c87b910b2936057470f884723bd3fee7fd815706ca0c7c7178f0c9ff72b8450d87cb128e40644f08fcd144629643e9911d0f9a56bc882900b2b822ba49f8932b1ff61aa43ce8de50e9a490c78b8b71281e45d44ad94189e1b4fa49bb92631e19503e2e4874d281e52faad7c7cd223a1f4c7bb95af0f9e52848e087d528224f343e554a1ab5e1f3c7bb94a12b5e1f3c3e8911d145e0a8c9798e8f1666070c57b87d329a21cd45ff89472032286c8198ae114b240d43e68b71168e410c7bb933d1e661abcac68dcf0f962784a9d9411220a01147e6920919c657846da8a2329d64d4c97a9341139a28dc7b091972016461c98a92c522224fc474694671a9644dc81b8597167635dc8c893690f3a1bc42bc8db8a9431f540ab815921de54ec9e687caab5f1f4c87f94d1a1f25344ad7958d0f95534687c87cd0fa63ddca68832529421f4c3e690f91d1246943e68f7d29a243e47bb832513c244145e0911d0fa23a3c5a38b3314b2251c80c8a1b20861f347be8fcd29d63d84a3490e31e9e40cc570903515ea40c4746903716e249246d18a230fa63b3c8c091b1139a402c68595c120ee345499492831fed46963e986a729a21f3487c8f77064a4cf48d2879d243e1d6424d8f131e4236246958d33097e1cd484c91450b2e16b46a587010e12387a90fc7d121f21f343e98f77267a487c3e8911d19b61f4a90fd21f0f9649bc082942ca9a3447487c87cd0fa63ddc15294d102ae42841a693e926ee31fc836926323821f42a68c7d30f9a53447be911d1d9e3d3c4a39019143640cc5708a59206a2bd481890f923022dc45a390431d1246c496689e11c02273488287d11666402c51194eb1d1e3a3470695c1206e)))) (q (q (q (ReplayFast.packedGroup 6 0x4dfca368d7699d74e5c3e752e38fa61a9c997506ba5fa41aca6153a1a7424b8a7eac2a30fa61a9c8308b5b16ba3f548df8ceb0d0e384497e94c31a0600f46e495512acd404e5a38e8f20263d6c81b554383ea4982a2bc73527fa1caa9c8c7d3128e4c647e689cd272227827c3c7cd1f0e515caa187d29f0f41847c394531b56364c3e790ff0fa5514e3e987cd28ae159ca299223099a132c63e93410aee1f2c79b8f8720c20a2c87f8f690f9e3af46df81d324f20a9c65d8e251d520d8464c540d842e00c4a0654f78e6a53da7b4c6a70f9a159c83093ad1ed2177ca5a91b327f93d060468f409f0f1f347c394750fa13e1e3e694571f0e1f4c3e88fb707e641849d394791c2a35dc9048ee11bbe360c3e7868b0d2a0a9c0228e0b1b5602347ba94531e5e3cdc2bb85710af6556c73e4f878f96130c2bb856709e63e1a6efd3a71bbe35daa3cd3a728f235daa2bc7cd20ae515c3e5513d92e225bc234913d0e9a1a9c9219567273a453c6e487a92269404e3e78f4f206d4e463a786a71fc940e681c92d32721519e76787d521fa519c74690e32492368c82290131bfa37dc9748d5d24662d3c9f093e515ee1cd496f51e78fa62f04767933323ce4c3aa4fcaf5293d4c3e80992e9261d443e0e9910eab3b51449f0959d2b6a3b6a701cbf31e61567674792b49db740fc9248edaa3131f2c4f09105231145b65a78e5b2492474c76dd33323ce4f9c9748edaaad31f34ab487d49f9b40647e6916c99e7486c679959ca02f2fe480b4f3197f23cc29f3cbf727cd4ba65fb92e8a0772f345ef50fd95d643f2707cbff1c1d404e5ff9012a1a3434481d5391a72240ea746ce8d207540de8689036a0734e4481c4f2b9e5644faa08d4110f9d4af691492bca0ab41543e64f899f121f529f9d3f30f9955aeab587caab87409cae15279854e49e27d2c3150a123e947019526a0bb133482e4f4ba3b6544407581729faf1f3482a8fd71e95377e3e887911bbd3ade5fb8eb69db33b643e8501f8986407c2ea8d1b0f993e9678286af0efe47628b9ce732a5955d60f69574a33b41840ed87cb233a55246aa835d020a45ca6e5c7cb20d20a9483081c3060e01140e9919f01e2372c7d28f371f9d429634e90a4a0c3418488e8f6b26221f4a7b5cf6b0f9e3bbc87f87d29ddf3dac3e785c90f9a3dac3e790611dde0d949058577223a3ddc99e94230b6249443398e5ea41741849058f6b223a3ddc77787cd0fa61f3c2d887cb267a17243a690bb0f9e4c948b750bb9eb24df485d8e130e061c142b8857b23c14c966d59325084e10943e587d3020a1724776925b0f960c048d582bd214239e478e912306863b728b7c7cb0f9e159c08285c9267a514c8b7925b1e6e3c763e583011e3a46ac15e816502c2057c0b1815702b2428473c8fc922460d0c1789219253253d4ad5951f2b7e0a14ad4520ba23a418477787cd1aa2482c7b590850ace536a777ceef2b1a1f52777cf6b0f9e41843e68f77267a3bbc7b5911d0f9641843e68f77267a04147918dab0842109ca0a4f23a23a41843e685671eee4cf479154158f961f3c3ea879f0b92505493993cf0e9a1de490795db24ea3ee2830d11d0f9a415c3e590611eed448624a87a70e121d3435391209f471f2c4f08fa29ed73dac7bb95af03ca077c74255af9eee56bc3e6911d0ace51d4a5e8f6b1a3e41847db941d06ca539c6d582a70f96011499e92a3242636cca0492a71d7a090494a54e7a67a3f14265942a9a3f1f34a5e911d0fa656bca3a8fb71dda347c15394e724b53daead794bd0faa44748e187cca97b44743e690570f96159c7bb933d098615dc7c355afab5e44747bb87cd297a4cf426192f1084e10947b554bd8f9a56bc88e87cb1eee011499e94bd020e4eec3e954bd9eee56bc88e87cb297a5464aae91050fa61f34ad7911d0f96415c9588f77297a01145eb8b33128e40644f08fcd2af6400c5708a59206a535c7b091871d1a45fc19287d112b62dc45ff91c51d9e43fc4e68cb715ee2ba4ae98aff1dae51f459d95b52492368c822901117ee2f04999555d854e1f2c022955d2b8a326c96090ff0fa5546688e8f371eee1f2c3e690572b5e159ca8c94ab19aa3acc2128eaf0f4e173c3e987352842165c8dd8f970ce21b948a552b1a5621f34a8d84c3223a159c7bb933d0aee464c153827703ca077c74252b18f9a56bca8d95810fa9546e3e987cd2a3656bc87f911d0f963d6495890570f4e3db43538f771ff2491c39a8b33128e40644f08fcd2af6400c5708a59206a535cac191871d1a52f44ad8045220a2dc45ff87d117823d5478b90091ede480c8e289ccaa374474a5e87d11ff23ddca8d8f3728a64d1c0f281df1d09546e3e58307008a546c6588c9b2802320488f8c82a48f491c9914ff9a23a56bc3e687cb22fe415aad7d11d0f9a159cad787d11eee4cf41b28ff91f8e3cdc83187cb193a011465891e2993b1f347bb911d03c60a9c1b28277193a023c76f8f75287a159c99e8ff91f8e3cdc3e58305020a011479d8f1d19761cf46bc8d870f960c1488e87cd0ace3ddc99e8df906ca3fe47e3804525a21f4c15381e304ee327498d916f1e2a0d9488f906e9e2b3c543d38ce71f5a3d548e592c90e32548a831d11d0f9a159c2618db09bf31f342b3933d20ae1f2c2618df90aee464a977cb471d1e438aad7c7d30faa) (ReplayFast.packedGroup 6 0x33bc3ea90331e8a323c6458f870fa6251c80c8a1b208641845a395491d1e51946d58a590f9a563482a93912382142475d89e1139a53ac6648b3312b6402c7b0926b24ce4cbc7ad8dcb17ae519c5178d04a65f1f4c87f87cea8cb56343e54cd799de1f449ac87cc99df41846778cd714b2251c80c8f871436410c3e6939129d63d848198f45282e36ac82a89cd28ca2784805926b265e2bdca438cc924ce3cfc8fc8bd71916323c8348045054e49c43e98ecf20f228bc9f8932b27ca567407781012ad6558c8dc8f37015202bc6d692171d7a4ff2acecf5b16e238c40d381b917824a54ace946116654cbe87f87d2a8cb41847c38cef19ae1f34a0b8dab28ca3cfc8fc932f06c20a9cac8833d0fa61a9c261901f279a4dcc9128dc91e963e4a79fd32f0f4e41846778cd70f9a505c6d5946506c20a9cac88f87067a1f4c35387cb1e7e1d3c24d84c30aee4f34aaa93cb1bb648946ab8f4b1c6d4cbe8308cef19ae29644a390191f0e286c821939129d63d84a0b8dab20aa27346648f5b16e240cc93887d31d9e4cbc8fc8bd720f228bc86592ed24ce3e8c677932f008a418466b87cd282e36aca328361054e56447c3833d20661f4c2618577203e4f346d6922519823d2c8fa4fa39f464cac87e901328a243fc3e9545195ee4f94a2892ef2492368c8228e0f1bfa48c49748bc1266541e6a328325064641e48ff8e30a65f1f343e986a7265e1f2a75dc421191e322c83080eb20d23aea8fac12323e9335e66b87d1257a33bc02294570f994af66778cd7008a1f4c3e690610d4e4af475f95a720aa55440fa8cae9d7f335c8308cef0fa21f3495e87d3211e15ac25d80450d4e443c1d58ebf1dfd4af65a3906114b2251c80c8f871436410c4e6931929d63d8466492bd22ee2cc457b90331e8a3f944f0900b24d6345c74687cd19ae53b45eb8cef0fa61f448e08f5b16e24f549f08b4f1cb649246d18bc122d94f567c38a1b128e4c648198f4513c2402c935927127ca4cac5178fa29fcb1f343e986a7265d4af687f87d299df1f3c87f87d2a4d749ac6775033a0661f5483092bd054e56447f28f870fa61a9c9ea87370f9a12ec7eb856b008a393c82a933f299e4734aa88dab1eca090470891db1ba648dc9538191194a4cf48ad833727893bfe0fa95511dfd3f5e9ea90330faa41843e684bb257a0a9cac88fe5008a1f4c39b86a71fae393c82a933f299e55b4aa88dab257235e41098215198a563c6b04fe5a7aa1f2c3a787d30d4e3f9295ec7d321fe1f3a9ead0330faa2dc47c387d31d9e251c80c8a1b208641844e6916b263253ac9ea92bd0516519419e8a5906c233247b0905d1eb60a9c6c992e3220a47e45eb942b15ee45dca8889e1201649acac39487281a4f5497187cd20ba0114a2b540d96662f04ace93e522e601148308947281a02aca5655119f0e0cf43e986a720c24f349b99511234550ae9cb87d2a3f30a2c84991f8a5c71f3497187caa0bb1f4c9cb87cea57b4f543e692bd20ba01143e894579f6e1f4c35390610e6a373ca2b942b239a55446c081b92a85417683087cd20ba0a9c3e5874f093615dc2618ddb27ae1f343e584c30aee43b43a7849b1d8a1e9c3e986a720c21c8c9e58d131aae38f477885af27414af69ea87cf0f9a41763e987d128da3edc82e913b8e9a1e9c353872b0e46175c770913b25794f564a390191f0e286c82189cd263253ac81987d516e21f4c7679061168e29646648f6127aa3d6c6518d931d1e3f543e589e1008a44146d0900b24d62f5cac3926717824e5c57b956d290e40dc81f90451c1e37f491892e926664924977945127ca28bc9f88d05265636f4a06938c9fab4b8c3e64ca3a0c240cc3ea93d519ae36845eb8b310fa2251c80c8f871436410c4e6931929d629647b08cc9168e2dc43e986a71d9e328c57b91771faa4fec51790cb27f23e8c9e18d1721c649246d190451c1e37f491892e917824cca651d0ff0fa536861528da103860c1c651919e99af1f2c3e986a727f1561e52c8cef99de4f0a9eac7d321fe1f3a819d03320c24f54819958726b21f329eac7d12a9236ac82a55878f9a12ec2b585092b0d40ce3ce87d30d4e418481993d50fa20a2c3e6958d0a124f1c3e58cd720c240cc9ea87d105161f347c387d30d4e1e749bb958d0f964f1c8b58361064a0c8c6a88ca722520114153951125fa4e5c3e952fda5fa3aa47c98ebd1b9241ac964849d0932424493091d91c921cd46e751d99b064764364872b099a3e949c151298fa64e5c3e74cd799ae52fc9b08f892a0e44a428486a726ca54e436992faa2531f3c02282a72bc645cc33692b922521b24a67513b893244ea9eac7d30c6e1dfc9ea87cca067251c80c8f871436410c4e6931929d62dc481987d320c22d1c152939f0fa22ccca32954905163a3c52c8e730f9a56347b08dc70a124f1c3e589e12a5a32b48828c851cfe538cac687cb20c200e43e882a50fa645ac1b0831b06465714675940d20f202a406980a71b3a528aa71d4e31d4e56343e5813b00721f343e99061016a02ac9f995c5281a4d0426687cf1ec6391c3a68d5f2292481a753c95b295a3a9c933946717ae372c67555c5ab1a1f2c09d80390f3a1f4c3539061016a02c405593f3048a50349a08dc92b8a1f3c723874d21554e7e9cf93590f994e7e3e9877f1e0a4e7c3e6537f8f9e)) (q (ReplayFast.packedGroup 6 0x3662a12d4252861383e8228e0f25d237dc6fe507593c21f2c9329074a46327843e59265143636ba6fbcdf7261a48c284bd30d212d32e665c87d4a7cf4c349f355818f3a1f52acfd59f0fa93b6e9868edaa21344243ea4e0fa61a383a96fd2df0fa943e698690f8aa0f541c3ea523fa47e1f5265accb50fa94d4e9a987d4a7574c349d55357a6ae1f52954d2a90fa939e69868e789df31aa43ea52bf8d5e1f5284bc7d506ca076c84b4f818faa144c31e8f80aa5f423ca9787d2a61b4c3495f93970fa54afe95f87cd0a121e7498687d31df21f44ac0833d19de0a3c0328fb319a61f3c0c59447064a48b493e5581a61a1f3493295810f954afe986808519dd47ae8f592be9df31dfc3578ef899a7334c7d9530d9a764c341b2911aa61b34ec98687d106ca4592986cd3b261a1a4c78287cf06ca1f4c3bf8ea106ca450a750d1651d4243ca986c365261948ce9198f5729f1396672c87d4997b1ea473c92d71dbd4b2e17992ca9a770d9469d5151a2a21f3a669ccd3233149b6076926ca46b482491a4f8d8faa1e747c64cb99972499465e950302d549969329548aa07540ca844f01a5da3c048715043a08653acabc94fd2601567e9a09356a9f32d1c91994f92b3e43d26dbc7d1051e4662932d2650f9934ee69d8db72b1a1f2a6dbcdb719de54f48304d3b99de43e46dbc7cd1b6e1f2c3e98d3b0d52130c3a78e569a7736dc69d82a7199e1f2c677906103b61f343e9908f24761f44353874f09864dcc24d85771b92376c7c88e3526ee07b491e523b9b6e34ec677906103b61f2c3e9828b2476023c0468edf23363eac3d481a721b6126c3a792c8999f36dc3e5908f22f21f4a6dbccef20c21f343e9908f1b6e333c80c879b0d521d346eb937b27fe12743849399225e0b149fb512f8fa61dfc782908f0f36333c677906103b644bc84292912a564ddc67b86991db1333e677906103b61f3c66782a7222e44bc08291cb058a0b1c9b78e851eea35d4a3793bf20d23fa280cd08f1b6e1f347db87a72a921f4c3538f5717ae33bc8308a591d9e251c80c8a1b208640842d8874d28da53fca1c937d214a4484aa5938316e254ac4f091831e2e33dc5988fcd2ace47cca7583ef1ec2489c4e6907d220a470c8058af52b864dfc935895b1a2e462495a949f28b649246d19045145e3cac70492331aba2f048a052278fa615ac39b83a5244e3b4c2254db78fa24184a958ceeaa9355243e88db725e236ac677906103b6573aaa4d2f120c233bc0ed8dab2a914bc63e6856725e21f5484784ff26c23f12978d2f10f96159c2618db0a5e34184677953d0fa633bc84792f10fa256643e7946d0e9a1e447ac83650ace41840ed85b126de4c147e582b31e823b7c856923d1cde0acc3349312a60b1c842eb9304a5e333bca959060ab331f34acc92f126d9470e1538cef06ca4184897936f1e823b7a9b6ccef2b320d9483087cb225e0b14163936ca7cf4ccc9f3536da0c233bc0ea936cab331f5484790612b32423c3ea91c30f9956663e895990f9a159c27f93612add4f9e9f391031c06340a977d2ef1fa5340e9188dfc9fa7441c5a38fd2a2131abc8844fd39fa6340c5a38b310fa2438c811935b232945068a08eb69db72cc4ae98fd31d1a3b6a7e9cb312ba6441c59887d121c6408c7e98ecc9cc71f2c2ba8e62a8b7516cadd8e5a9b6f1f5484786b91b6e3e3a847d08f0fa645843ea90610f9a1e742848cef22561f3c83d830503aa4ae415793df23821aa4a84952d18f606e402282f5020a04dc0758f392b3238c49b8934b0aee55aa83dd1610faa56343e5508f8fa21f348b09358a93b2cc4a4e87d0a2571f3489591610faa1f4c847907aa25728bc3e6912b20ae1f4c8b087d50a121e7435489472032286c821906119de076c5b88a59168e273483e82f5020a441498c94eb19923d8474787cd22c24d62747c7d116663a3c1459509195e39cc7708cad22e6426c9c6895b264e41a47738f370aee499ca21818f13c246749fd8fbf1a0a2f5c977949f2492368c5a792331aba40ec89e913f26513b863e68579084244ac3e991610faa14243ce86a92382426e677906105ea41f43e8828b2a12426c7739172a0f71f343a684bb20f544ae8b087d52b1a1f2a83dd07b22563b8281dd03b2092405c6fe8df71e622fcc8d38ff4a93b438c811959f2939469e7678bc2a03b36bc80e516199de45848308365234e41528b0c7cd22c21f4c8308cef06ca076c8b582c5058e4fa28b5d06122d633bc08282f503b60d9485682fb1aaa4ddc3e88287247a47040fb8e791fb604e49d85161a0c233bc1b287cd234e1f2c8b0856b0962488a8b0d16119de0d9483082c5058e4fda8b0d06119de34ec8b087d105460d9488787cb0f9a076ca80874f0fa651dc3e687d320c233bc69d916123821f42a3bd0f928ee37242bb8d0d1d861814aba9564a5e341846778365234e13cc9784cef99de41840e987cf0e9a48249d687d299df33bc3ea879d20663d147c387d30d4e251c80c8a1b208641845b88cd7191e322c3e68a592b1a4d64a5f85091d76459c7c489e116661dec3bb939126c2256c89d94eb1992483ca8387cf15ee3d842b8857b1eb60a9c022941722ee4744ab789cd22f6578c8058d7117ae49aca828ec11a2e462495a93e527c256d49248da323cd322e67787d52b1a1f2a647ccd716e2) (ReplayFast.packedGroup 6 0x486ca3581eb214251a4a4e8edf261a37cc9cd934d1a623bea722c7d30f9e43e491a87cb09361f342bb875922ca1f442588e451cc6374427494af0b3e1d0c2e48691296e17bc26986190be63e1496487a31cf5434687c90d125a61f2c3e787cd1caa513a868c365223634ea969d2351a761f3c1b2911aa2cb1f348b28db2a56b4ad496990d0a57f4d6495f4db3a57e4d646d987cf21fe1f4a6d9c7d31b66173c39a8f710f96360c9328cef01d2055c0c592bf0b2a1aec67e8cff1d7a4f6c77a920520ea4fac66e81b320d245a4a7b4cdd9ee21f2c9328cef1b0633740c580e902ae36cc35d92bf1d7a4f6c77a92a30b9e29649188a1b240a0a8c5a38b3121262f5c76790ff178228bc5b890751c0253ac7b08cc921962bdc9108db30b9e4eb437786ed0b4a356495f92a31ee21f2c9328cef19ba062c07481571dea05cc8db8d9b240a1d2ca4490ff0e6a04042ca93eb1f86444c771806f1a6a0914125834b068a097c131868320d239ec08c91f11b1a4bac9ec8d66a44348843258b5d27f640fc70793332492438c68b8d4d25da4c5493894c2a0eb1a4495f4ebd945e4afc6d986bb0b9e4eb452c8b710e0e1c243858bc10e963af487f8af729123b3c7b887cb1b06424c5eb926519de3374598810102ae062c9518b470b2a33f467f8a1b20ea48c48138691257d409e813873519de3dc43e5818b24da366c030926501d233bc8898ec71dea3bec69f8d6703a655b495c90691f4e35e2936d26d1ee21f2c93292bf284a150c2a58185220206047858d851af255b483f5027948a55e47b0902722ee380486592ed1a2e3a3481f8e0f2666492487192ef237e2b848f68d2e9c03380499b90b0a2274afc88081811b0a444c85e4d8399de3dc43e5926503164afc6d985cf0d76360c86e90a91aea3a1402e8fe70fa649b4a12806f275a52243a594490dca1b8c77185430a963c2c83f54498fa61cd495f8cef27b6512477e4db39b664afc3e9924d14b24e5c2cf87351d9e2f0467a8cfb1ee21f2c9328a1b2462521c8828dc519e64a5c5b8920929d640fc7b0915716e21f3c67790dd15ee35fc93292bf010a0a9c0228c83266e509c9908bd715c22cc43498e0f220e345c999924928b64bbc9f086391a0234247658d07292e501a882d4871b661f4c9cb87cf19de3dc43e590dd24ca441495f924d14b22bdc7678bc11afe286c91889e10976273470094eb1ec248a44ad946b24d6320c5eb87cb1afe499495f8cef16e24cdca13903f15c22cc47078fb723d1320e64190931ae93ede68b8fb725dd48a67b884bb1c023dc43e587d3272e1f3c6d98cef010a10ac95f924d14b248c49328a1b29d63d84664948715ee1cd476786a7178233d467d922907fe15e4abe8c7d08822d1ca088b71266e49ec8a88bd7207e2b845988e0f262a4ccc9248a2f2106432c6a48d4d1e023b6aa13ccdd284d521e6778f710f9649940c591051b664afc3e9924d14b24e5c3e7859f0e6a1a9c67a8a1b24622784a43929709764d044e68e01199249ac914946b287e256cabe8085054e3d447f08441168e4cdc93d8e6b22a235ac1b0835b166202849fd8b5d23de192ca0154879b6633d467d8f710f96499450d923124522964a438f6129d6380425d94d2a90f1f4c9cb87cf19de521c57080852949521e3e9939715ee521c6d992bf26b229647b890751b8e45dc3e587cf1afe499467791072072574c5988cdd21de545a94bcf710f9644146d98a5919ea33ec9328a1b13c233cc9359229252e256c8c14cf399ea2784679901512b549369268f80aa2f1f4c9cb87cf2a2e33ba8c1d46b139a460c75c4db39b663e6c6e287350fa53e6e7b887cb19de17243e790dd1f3634a475e930b1b0217249048f710f9633bc3e7929525ae4cd27cdd359257d49b63e986a7257e1c143c393daa987530c5704f718fa61cd47b887cca0ff4afc3e986a70e6a167c85e907f27b649b47cd4d2f81d634ba65accb50f9a48fc93287cb0986483a65ac7cd24ca15dc3e5543fa87e51aa8b4d3410976046295fd2bf19de45a43e852bfa57e1f4465a87cb24ca36dc677828f19ba1f4c8708cef21fe4eb43e78ebd21ba43bc6ff9294996b1f4c3e687351ee14afe3e987cd257e33bc3e88065051e32d49548f8c996b32d467791690fa132d63e887cd19de0a3c95f818b00ca32d4acf93630f964d4c6438c89005e4d9c07493571b0647aa9abc7cd257e4d8c65a87cb2b3e33bc9a9936701d24d5c39a8dcf1b66396477b8d7f1aea1f44677828f2b024664663931ea6a732d43e593531d7a1f34acf8cef03161f4403295811c66389c8388cb92371454667792090b92454277bc7d3257e33bc3e8828f01163bdc39a8cef21ba4b7c3e74ef78f963bdc90485c904fe0a8c3e753d985ee4f62a24c0ed289151363e584c328994d9e0c5813b26cd43860ac90e10102017c19e8cd324f948d68b2923526d652a43e8536b86ca34ec042936aa95342841b28d3b010a52a4a9f92cb020a4eac96b86911dbe39e483252cb9a760a5c9654fe79fce34ea91acd3b0f9a0d941528f4d246a1f4a7f3c0891fcd459669d836522c9527659887d115c22bd450d926b293a441c92493e127ce2d3c9194e799cf203a41a59293253948fe27987cca333466491f530dab024c3465e52cb86b24b2a6dbcdb71a7552bea578d3b9a7633ba664d4eb1992))) (q (q (ReplayFast.packedGroup 3 0x446e1b2911b1a755136a2687cf212e32d487c923523a639144e68b7117ae1f342bb87d31d9e45e45e08b4709861f3c8b287d115ea3d3c52c8ae11436277c80e903520622cc4517918b20863d8498a9469256a40fc8228d3b24ee427c152895b1d8602146fa946b292e4684a4e544d9a760d9488d5097a12e34ea8e9c3651a76446c3e792350f961f348e983b32899474e3e792350f961f3426187d323a6434465a90f917ae2d1c9af87cf22ca2cc450d923513be40746d78a2f1b1647ccabc8a591ec2570c9fd8bc11c8a2dc481f90451a761f442cf89cd0f96126c3e68577191a0d9493b82a512b63d3496b94af0d22) (ReplayFast.packedGroup 2 0x4184677952f1aaa1f4277cc7cd0fa63be48478e1d1c663e248b390989b6736cc95f4e1d9b663872a97cdb32a5d44266d991089f1336cc7c453599b664d629b0cdb326c1459e6d99166aa0f36cca834e339b6638ca77ccdb31df15136a268db32ad2423aa26c4210f9936ce3e68db3289a1f2c88d92350f9d)) (q (ReplayFast.packedGroup 1 0x5134aa48ef90f961f34a9787d10516076c8478e33278e4d84a8394c70f9a423c71993610fa61d3488454c78f9e531cad282a71b5646d49128ca89aab) (ReplayFast.packedGroup 0 0x3e68db326b21f426d9c7cd1b6633bc0428d4699df33bc6aa82ed20c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088004002000008000002000000000000010088400000460200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088004002000008000002000000000000010088400000460200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088004002000008000002000000000000010088400000460200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 54, 58, 82, 87, 91, 100, 157, 183, 205, 218, 231, 235, 250] 0x400088004002000008000002000000000000010088400000460200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
